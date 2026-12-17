//! Process kills (milestone criteria 5 and 7; `verification.md` §7; `store-sqlite.md` SQ-1): a
//! child process runs a workload on a store file and is killed (`SIGKILL`, by itself)
//!
//! - inside each write transaction, after the transaction function's writes and before the
//!   commit;
//! - after each commit, before the Engine's response reaches the caller;
//! - at each `write` and `sync` call SQLite makes, through this crate's VFS wrapper: inside
//!   SQLite's commit, between its writes and before and after its `fsync`;
//!
//! or by `SIGKILL` from the parent at random times while it runs an unbounded workload.
//!
//! The workload acquires (named and offered, with and without a lease), commits (some empty),
//! heartbeats, releases, revokes, lets a lease expire, and restores. Each transition's intent is
//! written to a file before it runs, and its result once it has returned. The parent then reopens
//! the store: `open` succeeds, `verify` passes (nothing partial: the materialized state is the
//! replay of the journal, every checkpoint agrees), and the store is the state the oracle
//! (`entelia-test-oracle`) reaches by replaying every acknowledged transition, with the last
//! unacknowledged one either applied or not: the full logical snapshot, rights included, and every
//! right's lease are equal. Every commit of that history has its outcome (applied, or rolled back
//! by a later restore; an unapplied pending one has none), and a new Worker continues from the
//! committed state. A transaction killed before its commit never took effect; one killed after it
//! always did.
//!
//! Power loss (the OS losing written pages) is not simulated: it is SQLite's guarantee under
//! `synchronous = FULL` (`store-sqlite.md` §2), not the Engine's.

// The JSON forms the differential suite shares with the oracle (one definition, not a copy).
#[path = "../../entelia-store-sqlite/tests/differential/json.rs"]
#[allow(dead_code)]
mod json;

use std::collections::BTreeMap;
use std::io::Write as _;
use std::os::unix::process::ExitStatusExt as _;
use std::path::Path;
use std::process::{Command, ExitStatus};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use entelia_engine::clock::{Clock as _, ManualClock};
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, HeartbeatRequest, InitialChannel, InitialConfig,
    Outcome, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{Store, StoreFault, TxError};
use entelia_engine::{ChannelName, Endpoint, LocalStep, Payload, Sign};
use entelia_sqlite_faults::{Op, arm_kill, calls, kill_self, register, reset_calls};
use entelia_store_sqlite::{SqliteStore, SqliteTx};
use entelia_test_oracle::Oracle;
use serde_json::{Value, json};

const SIGKILL: i32 = 9;

/// Where the child is killed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kill {
    /// Inside the k-th write transaction (from 0), before its commit.
    Inside(u64),
    /// After the k-th write transaction committed, before its result is returned.
    AfterCommit(u64),
    /// At the k-th `write` or `sync` call (from 1).
    Io(u64),
    /// Never: the workload runs free and reports its counts.
    Never,
    /// Never by itself: an unbounded workload, killed by the parent.
    Forever,
}

impl Kill {
    fn parse(text: &str) -> Kill {
        let (mode, k) = text.split_once(':').unwrap_or((text, "0"));
        let k = k.parse().unwrap();
        match mode {
            "inside" => Kill::Inside(k),
            "after" => Kill::AfterCommit(k),
            "io" => Kill::Io(k),
            "never" => Kill::Never,
            "forever" => Kill::Forever,
            _ => panic!("{text}"),
        }
    }
}

/// A Store that kills the process at one write transaction, and counts them.
struct Killing {
    inner: SqliteStore,
    kill: Kill,
    writes: AtomicU64,
}

impl Store for Killing {
    type Read<'a> = SqliteTx<'a>;
    type Write<'a> = SqliteTx<'a>;

    fn read<T, E: From<StoreFault>>(
        &self,
        f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        self.inner.read(f)
    }

    fn write<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let k = self.writes.fetch_add(1, Ordering::SeqCst);
        if self.kill == Kill::Inside(k) {
            return self.inner.write(|tx| -> Result<T, E> {
                let _ = f(tx);
                kill_self()
            });
        }
        let result = self.inner.write(f);
        if self.kill == Kill::AfterCommit(k) {
            kill_self();
        }
        result
    }
}

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

/// Three executors in a ring of channels.
fn m0() -> InitialConfig {
    InitialConfig {
        executors: (0..3).map(|k| (k, p(&[&format!("e{k}")]))).collect(),
        channels: (0..3)
            .map(|k| InitialChannel {
                k,
                plus: (k, Payload::default()),
                minus: ((k + 1) % 3, Payload::default()),
            })
            .collect(),
        exposure: vec![],
    }
}

const ROUNDS: u64 = 16;
const CONFIG: EngineConfig =
    EngineConfig { checkpoint_interval_records: 4, classifier: entelia_engine::scheduler::Classifier::NONE };
const LEASE_MS: u64 = 60_000;

type ChildEngine<'a> = Engine<Killing, &'a ManualClock, &'a RecordingNotifier, Fifo>;

/// The acknowledgement file: before each transition its intent, one JSON line
/// `{"intent": {"op", …}}` with the arguments in the oracle's forms (`now` is the clock's time),
/// and once it has returned its result, `{"done": {…}}`. A kill leaves at most the last intent
/// without its result. In this workload a transition takes effect in its first write transaction
/// (a commit may then write a checkpoint in a second). That is not true of the Engine in general:
/// a commit or heartbeat on an expired lease writes nothing, then expires the right in a second
/// transaction. The workload never does that.
struct Acks<'a>(std::fs::File, &'a AtomicU64);

impl Acks<'_> {
    /// The intent, with `write`: the number of the transition's first write transaction.
    fn intent(&mut self, mut intent: Value) {
        intent["write"] = self.1.load(Ordering::SeqCst).into();
        self.line(json!({ "intent": intent }));
    }
    fn done(&mut self, done: Value) {
        self.line(json!({ "done": done }));
    }
    /// One `write` call per line: a kill leaves no line half written.
    fn line(&mut self, line: Value) {
        self.0.write_all(format!("{line}\n").as_bytes()).unwrap();
    }
}

/// The child's workload, `rounds` rounds. Every seventh round a restore drops the last two
/// records (not below the horizon); every sixth, from the fifth, a forget below the last record. Otherwise: an acquire, named every third round (of an executable executor) and offered
/// otherwise, with a lease except in revoke rounds; a commit that reads everything incoming and
/// writes a new message on every owned endpoint (empty every fifth round); then by turns a release,
/// a heartbeat with a second (empty) commit and a release, a revoke, or the lease's expiry (the
/// clock advanced to its end, then the reaper).
fn workload(engine: &ChildEngine<'_>, clock: &ManualClock, acks: &Path, rounds: u64) {
    let file = std::fs::OpenOptions::new().create(true).append(true).open(acks).unwrap();
    let mut acks = Acks(file, &engine.store().writes);
    let mut last_record = 0u64;
    let mut horizon = 0u64;
    let worker = "child";
    for round in 0..rounds {
        if round % 6 == 4 && last_record > horizon + 1 {
            let before = last_record - 1;
            // The records move to a segment, the forget releases it, the collection removes it: no
            // transition, so a kill in either leaves the same logical state.
            let store = &engine.store().inner;
            assert!(store.archive(before, before).unwrap().is_some());
            acks.intent(json!({"op": "forget", "before": before}));
            let r = engine.forget(before, engine.position().unwrap().0).unwrap();
            acks.done(json!({"horizon": r.horizon}));
            horizon = r.horizon;
            assert!(store.collect_archive().unwrap() > 0);
            continue;
        }
        if round % 7 == 6 {
            let prefix = last_record.saturating_sub(2).max(horizon);
            acks.intent(json!({"op": "restore", "prefix": prefix}));
            let r = engine.restore(prefix).unwrap();
            acks.done(json!({"generation": r.generation, "journal_length": r.journal_length}));
            last_record = prefix;
            continue;
        }
        let ending = round % 4;
        let lease_ms = (ending != 2).then_some(LEASE_MS);
        let named = if round % 3 == 2 {
            let executable = engine.snapshot().unwrap().executable;
            executable.get(round as usize % executable.len().max(1)).copied()
        } else {
            None
        };
        let now = clock.now_ms();
        acks.intent(json!({
            "op": "acquire", "cre": named.as_ref().map(json::identity), "worker": worker,
            "lease_ms": lease_ms, "now": now
        }));
        let request = AcquireRequest { classes: None, worker: worker.into(), executor: named, lease_ms };
        let Some(a) = engine.acquire(&request).unwrap() else {
            acks.done(json!({"none": true}));
            continue;
        };
        acks.done(json!({"cre": json::identity(&a.executor), "x": a.x}));
        let cre = json::identity(&a.executor);

        let mut steps: Vec<LocalStep> = a
            .view
            .endpoints
            .iter()
            .filter(|(_, incoming)| !incoming.is_empty())
            .map(|(p, incoming)| LocalStep::Read { p: *p, u: Payload::default(), v: incoming.clone() })
            .collect();
        // Keep the data small in long runs: the read messages are dropped by a computation.
        let data = p(&[&format!("d{round}")]);
        steps.push(LocalStep::Comp { data: data.clone() });
        for (k, p) in a.view.endpoints.keys().enumerate() {
            let v = message(p, round, k);
            steps.push(LocalStep::Comp { data: data.checked_add(&v).unwrap() });
            steps.push(LocalStep::Write { p: *p, d0: data.clone(), v });
        }
        if round % 5 == 4 {
            steps.clear(); // an empty commit
        }
        let commit = |n: u64, steps: Vec<LocalStep>, acks: &mut Acks| {
            acks.intent(json!({
                "op": "commit", "cre": cre, "worker": worker, "x": a.x, "n": n,
                "steps": json::local_steps(&steps)
            }));
            let request = CommitRequest {
                executor: a.executor,
                worker: worker.into(),
                x: a.x,
                n,
                steps,
                inputs: vec![],
            };
            let result = engine.commit(&request).unwrap();
            engine.checkpoint_if_due().unwrap();
            acks.done(json!({"record": result.record, "generation": result.generation}));
            result.record
        };
        last_record = commit(0, steps, &mut acks);

        match ending {
            1 => {
                clock.advance(1_000);
                let lease_ms = 2 * LEASE_MS;
                acks.intent(json!({
                    "op": "heartbeat", "cre": cre, "worker": worker, "x": a.x, "lease_ms": lease_ms,
                    "now": clock.now_ms()
                }));
                let request =
                    HeartbeatRequest { worker: worker.into(), rights: vec![(a.executor, a.x)], lease_ms };
                let r = engine.heartbeat(&request).unwrap();
                assert_eq!(r.held.len(), 1, "{r:?}");
                acks.done(json!({"held": true}));
                last_record = commit(1, vec![], &mut acks);
            }
            2 => {
                acks.intent(json!({"op": "revoke", "cre": cre}));
                let ended = engine.revoke(&a.executor).unwrap();
                acks.done(json!({"ended": ended}));
                continue;
            }
            3 => {
                clock.advance(LEASE_MS);
                acks.intent(json!({"op": "expire", "cre": cre, "now": clock.now_ms()}));
                let ended = engine.expire_leases().unwrap();
                assert_eq!(ended, vec![a.executor]);
                acks.done(json!({"ended": true}));
                continue;
            }
            _ => {}
        }
        acks.intent(json!({"op": "release", "cre": cre, "worker": worker, "x": a.x}));
        let request =
            ReleaseRequest { executor: a.executor, worker: worker.into(), x: a.x, retry_after_ms: None };
        engine.release(&request).unwrap();
        acks.done(json!({}));
    }
}

/// A message for round `round` on the `k`-th endpoint.
fn message(p: &Endpoint, round: u64, k: usize) -> Payload {
    let name = match p.chan {
        ChannelName::Init(c) => format!("init{c}"),
        ChannelName::Alloc { x, n, i } => format!("alloc{x}.{n}.{i}"),
    };
    let sign = if p.sign == Sign::Plus { "+" } else { "-" };
    Payload::single(format!("{name}{sign} r{round} k{k}").into_bytes())
}

/// The child: runs the workload on the store at `ENTELIA_CRASH_STATE`, killed as
/// `ENTELIA_CRASH_KILL` says. Without that variable (a normal test run) it does nothing.
#[test]
fn crash_child() {
    let (Ok(state), Ok(kill), Ok(dir)) = (
        std::env::var("ENTELIA_CRASH_STATE"),
        std::env::var("ENTELIA_CRASH_KILL"),
        std::env::var("ENTELIA_CRASH_DIR"),
    ) else {
        return;
    };
    let dir = Path::new(&dir);
    let kill = Kill::parse(&kill);
    register();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store =
        Killing { inner: SqliteStore::open(Path::new(&state)).unwrap(), kill, writes: AtomicU64::new(0) };
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, CONFIG).unwrap();
    reset_calls();
    if let Kill::Io(k) = kill {
        arm_kill(k);
    }
    std::fs::write(dir.join("ready"), b"").unwrap();
    let rounds = if kill == Kill::Forever { u64::MAX } else { ROUNDS };
    workload(&engine, &clock, &dir.join("acks"), rounds);
    let io = calls(Op::Write) + calls(Op::Sync);
    std::fs::write(dir.join("counts"), format!("{} {io}", engine.store().writes.load(Ordering::SeqCst)))
        .unwrap();
}

/// How a run went.
struct Run {
    status: ExitStatus,
    acks: usize,
    /// Whether an unacknowledged last transition took effect; `None` if every one was acknowledged.
    resolved: Option<bool>,
    /// For a free run: its write transactions and its `write` and `sync` calls.
    counts: Option<(u64, u64)>,
    /// The horizon of the resolved history.
    horizon: u64,
}

/// Creates a store, runs the child with `kill` (`SIGKILL` once it has acknowledged `n`
/// transitions and `delay` has passed, if `sigkill` is given), and checks the store it leaves.
fn crash(dir: &Path, kill: &str, sigkill: Option<(usize, Duration)>) -> Run {
    let run = tempfile::tempdir_in(dir).unwrap();
    let state = run.path().join("state.db");
    let acks = run.path().join("acks");
    {
        let store = SqliteStore::create(&state).unwrap();
        Engine::<_, &ManualClock, &RecordingNotifier, Fifo>::init(
            &store,
            &Fifo,
            &&ManualClock::new(0),
            &m0(),
        )
        .unwrap();
    }
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "crash_child", "--nocapture", "--test-threads=1"])
        .env("ENTELIA_CRASH_STATE", &state)
        .env("ENTELIA_CRASH_KILL", kill)
        .env("ENTELIA_CRASH_DIR", run.path())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    if let Some((n, delay)) = sigkill {
        // Waiting for acknowledgements, not for time, keeps the kill inside the workload
        // whatever the speed of the disk.
        let start = Instant::now();
        while std::fs::read_to_string(&acks).map_or(0, |t| t.matches(r#"{"done""#).count()) < n {
            assert!(start.elapsed() < Duration::from_secs(60), "{kill}: fewer than {n} acknowledgements");
            if let Some(status) = child.try_wait().unwrap() {
                panic!("{kill}: the child ended before {n} acknowledgements: {status:?}");
            }
            std::thread::sleep(Duration::from_micros(200));
        }
        std::thread::sleep(delay);
        child.kill().unwrap(); // SIGKILL
    }
    let status = child.wait().unwrap();
    let counts = std::fs::read_to_string(run.path().join("counts")).ok().map(|text| {
        let (w, io) = text.split_once(' ').unwrap();
        (w.parse().unwrap(), io.parse().unwrap())
    });

    // Recovery: open, verify.
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open_with(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo, CONFIG)
        .unwrap_or_else(|e| panic!("{kill}: open after the kill: {e:?}"));
    engine.verify().unwrap_or_else(|e| panic!("{kill}: verify after the kill: {e:?}"));

    // The store is the oracle's state after every acknowledged transition and, for the last
    // intent if unacknowledged, either before it or after it: the full logical snapshot, rights
    // included, and every right's lease.
    let text = std::fs::read_to_string(&acks).unwrap_or_default();
    let transitions = transitions(&text);
    let mut replay =
        Replay { oracle: Oracle::new(&json::m0(&m0())), leases: BTreeMap::new(), commits: vec![] };
    let mut pending = None;
    for t in &transitions {
        match &t.done {
            Some(done) => replay = step(&replay, &t.intent, Some(done)).pop().unwrap(),
            None => pending = Some(&t.intent),
        }
    }
    let snapshot = json::snapshot(&engine.snapshot().unwrap());
    let rights = engine.rights().unwrap();
    let leases: BTreeMap<String, Option<u64>> =
        rights.iter().map(|r| (json::identity(&r.executor), r.lease_expires)).collect();
    let matches = |r: &Replay| r.oracle.snapshot() == snapshot && r.leases == leases;
    let after = pending.map(|intent| step(&replay, intent, None)).unwrap_or_default();
    let resolved = if matches(&replay) {
        pending.map(|_| false)
    } else if let Some(r) = after.into_iter().find(|r| matches(r)) {
        replay = r;
        Some(true)
    } else {
        panic!(
            "{kill}: the store is no state the acknowledged transitions lead to (pending {pending:?})\n  \
             store:  {snapshot} {leases:?}\n  oracle: {} {:?}",
            replay.oracle.snapshot(),
            replay.leases
        );
    };
    // Killed inside the transition's first write transaction, it did not take effect; inside a
    // later one or after any, it did.
    if let Kill::Inside(_) | Kill::AfterCommit(_) = Kill::parse(kill) {
        let intent =
            pending.unwrap_or_else(|| panic!("{kill}: killed in a transaction outside every transition"));
        let first = intent["write"].as_u64().unwrap();
        match Kill::parse(kill) {
            Kill::Inside(k) => assert_eq!(resolved, Some(k > first), "{kill}: {intent}"),
            _ => assert_eq!(resolved, Some(true), "{kill}: {intent}"),
        }
    }
    // Every commit of the resolved history has its outcome: applied, or rolled back by a restore;
    // or beyond the retention once forgotten, but never for a commit applied above the horizon.
    let horizon = replay.oracle.horizon();
    for &(x, n, record, generation) in &replay.commits {
        let applied = replay.oracle.record_generation(record) == Some(generation);
        let expected = if applied {
            Outcome::Applied { record, generation }
        } else {
            Outcome::RolledBack { record, generation }
        };
        let outcome = engine.outcome(x, n).unwrap();
        if outcome == (Outcome::BeyondRetention { horizon }) && horizon > 0 && !(applied && record > horizon)
        {
            continue;
        }
        assert_eq!(outcome, expected, "{kill}: commit ({x}, {n})");
    }
    // An unapplied pending commit has no receipt; it is possible while its right is held.
    if let (Some(intent), Some(false)) = (pending, resolved)
        && intent["op"] == "commit"
    {
        let (x, n) = (intent["x"].as_u64().unwrap(), intent["n"].as_u64().unwrap());
        let held = replay.oracle.right(intent["cre"].as_str().unwrap());
        let possible = held.is_some_and(|(_, hx, hn)| hx == x && hn <= n);
        assert_eq!(engine.outcome(x, n).unwrap(), Outcome::NotApplied { possible }, "{kill}: {intent}");
    }

    // Another Worker continues: the dead child's right is revoked, and an offered acquire and a
    // commit succeed.
    for right in &rights {
        assert!(engine.revoke(&right.executor).unwrap());
    }
    let a = engine
        .acquire(&AcquireRequest { classes: None, worker: "next".into(), executor: None, lease_ms: None })
        .unwrap()
        .expect("an executable executor");
    let steps = vec![LocalStep::Comp { data: a.view.data.checked_add(&p(&["after"])).unwrap() }];
    engine
        .commit(&CommitRequest {
            executor: a.executor,
            worker: "next".into(),
            x: a.x,
            n: 0,
            steps,
            inputs: vec![],
        })
        .unwrap();
    engine.checkpoint_if_due().unwrap();
    engine.verify().unwrap();
    let acks = transitions.iter().filter(|t| t.done.is_some()).count();
    Run { status, acks, counts, resolved, horizon }
}

/// One transition of the acknowledgement file: its intent and, once it returned, its result.
struct Transition {
    intent: Value,
    done: Option<Value>,
}

fn transitions(text: &str) -> Vec<Transition> {
    let mut list: Vec<Transition> = vec![];
    // A parent's kill may cut the last line short (a write can stop at a page boundary): text after
    // the last newline is dropped. A cut intent never started; a cut result leaves it pending.
    let whole = &text[..text.rfind('\n').map_or(0, |i| i + 1)];
    for line in whole.lines() {
        let line: Value = serde_json::from_str(line).unwrap();
        if let Some(done) = line.get("done") {
            let last = list.last_mut().expect("a result after its intent");
            assert!(last.done.is_none(), "one result per intent");
            last.done = Some(done.clone());
        } else {
            assert!(list.last().is_none_or(|t| t.done.is_some()), "an intent after an unfinished one");
            list.push(Transition { intent: line["intent"].clone(), done: None });
        }
    }
    list
}

/// The oracle's state of the history so far, the expected end of every held right's lease, and
/// every commit as `(x, n, record, generation)`.
#[derive(Clone)]
struct Replay {
    oracle: Oracle,
    leases: BTreeMap<String, Option<u64>>,
    commits: Vec<(u64, u64, u64, u64)>,
}

/// The states one transition leads to from `state`. Acknowledged (`done` given): the one state, its
/// result checked against the oracle's. Unacknowledged: every state it may have led to (an offered
/// acquire, any executable executor).
fn step(state: &Replay, intent: &Value, done: Option<&Value>) -> Vec<Replay> {
    let text = |key: &str| intent[key].as_str().unwrap().to_string();
    let number = |key: &str| intent[key].as_u64().unwrap();
    let mut next = state.clone();
    match intent["op"].as_str().unwrap() {
        "acquire" => {
            if done.is_some_and(|d| d.get("none").is_some()) {
                assert!(intent["cre"].is_null() && next.oracle.executable_dem().is_empty(), "{intent}");
                return vec![next];
            }
            let candidates = match (done, intent["cre"].as_str()) {
                (Some(done), _) => vec![done["cre"].as_str().unwrap().to_string()],
                (None, Some(cre)) => vec![cre.to_string()],
                (None, None) => state.oracle.executable_dem(),
            };
            let lease = intent["lease_ms"].as_u64().map(|ms| number("now").saturating_add(ms));
            candidates
                .into_iter()
                .map(|cre| {
                    let mut next = state.clone();
                    let (x, _, _) = next.oracle.acquire(&cre, &text("worker")).unwrap();
                    if let Some(done) = done {
                        assert_eq!(done["x"].as_u64(), Some(x), "{intent}");
                    }
                    next.leases.insert(cre, lease);
                    next
                })
                .collect()
        }
        "commit" => {
            let (x, n) = (number("x"), number("n"));
            if next.oracle.commit(&text("cre"), &text("worker"), x, n, &intent["steps"]).unwrap().is_none() {
                next.leases.remove(&text("cre")); // ended with `term`
            }
            let (record, generation) = (next.oracle.journal_len(), next.oracle.generation());
            if let Some(done) = done {
                assert_eq!(done["record"].as_u64(), Some(record), "{intent}");
                assert_eq!(done["generation"].as_u64(), Some(generation), "{intent}");
            }
            next.commits.push((x, n, record, generation));
            vec![next]
        }
        "heartbeat" => {
            assert!(next.oracle.right(&text("cre")).is_some(), "{intent}");
            let lease = next.leases.get_mut(&text("cre")).expect("a held right");
            if lease.is_some() {
                *lease = Some(number("now").saturating_add(number("lease_ms")));
            }
            vec![next]
        }
        "release" => {
            next.oracle.release(&text("cre"), &text("worker"), number("x")).unwrap();
            next.leases.remove(&text("cre"));
            vec![next]
        }
        op @ ("revoke" | "expire") => {
            let held = next.oracle.right(&text("cre")).is_some();
            if op == "expire" {
                let end = next.leases[&text("cre")].expect("a leased right");
                assert!(end <= number("now"), "{intent}: the lease ends at {end}");
            }
            if let Some(done) = done {
                assert_eq!(done["ended"].as_bool(), Some(held), "{intent}");
            }
            next.oracle.revoke(&text("cre"));
            next.leases.remove(&text("cre"));
            vec![next]
        }
        "forget" => {
            next.oracle.forget_before(number("before")).unwrap();
            if let Some(done) = done {
                assert_eq!(done["horizon"].as_u64(), Some(next.oracle.horizon()), "{intent}");
            }
            vec![next]
        }
        "restore" => {
            next.oracle.restore(number("prefix")).unwrap();
            next.leases.clear();
            if let Some(done) = done {
                assert_eq!(done["generation"].as_u64(), Some(next.oracle.generation()), "{intent}");
                assert_eq!(done["journal_length"].as_u64(), Some(next.oracle.journal_len()), "{intent}");
            }
            vec![next]
        }
        op => panic!("unknown transition {op}"),
    }
}

/// The free run's counts: write transactions, and `write` and `sync` calls.
fn free_run(dir: &Path) -> (u64, u64) {
    let run = crash(dir, "never", None);
    assert!(run.status.success(), "{:?}", run.status);
    run.counts.expect("the free run reports its counts")
}

fn assert_killed(run: &Run, kill: &str) {
    assert_eq!(run.status.signal(), Some(SIGKILL), "{kill}: {:?}", run.status);
}

#[test]
fn the_workload_runs_free() {
    let dir = tempfile::tempdir().unwrap();
    let run = crash(dir.path(), "never", None);
    assert!(run.status.success());
    let (writes, io) = run.counts.unwrap();
    eprintln!("{writes} write transactions, {io} write and sync calls, {} acknowledgements", run.acks);
    // Each round: acquire, commit, release (and sometimes a checkpoint), or a restore.
    assert!(writes >= 2 * ROUNDS && io > writes, "{writes} transactions, {io} calls");
    assert!(run.acks >= 2 * ROUNDS as usize, "{} acknowledgements", run.acks);
    assert!(run.horizon > 0, "the workload forgets");
}

#[test]
fn every_write_transaction_killed_before_its_commit() {
    let dir = tempfile::tempdir().unwrap();
    let (writes, _) = free_run(dir.path());
    let mut seen = BTreeMap::new();
    for k in 0..writes {
        let kill = format!("inside:{k}");
        let run = crash(dir.path(), &kill, None);
        assert_killed(&run, &kill);
        *seen.entry(run.resolved).or_insert(0) += 1;
    }
    eprintln!("unacknowledged last transition (none / not applied / applied): {seen:?}");
    assert!(seen.contains_key(&Some(false)) && seen.contains_key(&Some(true)), "{seen:?}");
}

#[test]
fn every_write_transaction_killed_after_its_commit() {
    let dir = tempfile::tempdir().unwrap();
    let (writes, _) = free_run(dir.path());
    for k in 0..writes {
        let kill = format!("after:{k}");
        let run = crash(dir.path(), &kill, None);
        assert_killed(&run, &kill);
        assert_eq!(run.resolved, Some(true), "{kill}: a committed transaction lost");
    }
}

#[test]
fn killed_at_every_write_and_sync() {
    let dir = tempfile::tempdir().unwrap();
    let (_, io) = free_run(dir.path());
    let mut seen = BTreeMap::new();
    for k in 1..=io {
        let kill = format!("io:{k}");
        let run = crash(dir.path(), &kill, None);
        assert_killed(&run, &kill);
        *seen.entry(run.resolved).or_insert(0) += 1;
    }
    eprintln!("unacknowledged last transition (none / not applied / applied): {seen:?}");
}

#[test]
fn killed_at_random_times() {
    let dir = tempfile::tempdir().unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut seen = BTreeMap::new();
    for _ in 0..20 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        // After 1 to 60 acknowledgements, then up to 3 ms more: anywhere in a transition.
        let n = 1 + (seed % 60) as usize;
        let run = crash(dir.path(), "forever", Some((n, Duration::from_micros((seed >> 8) % 3_000))));
        assert_eq!(run.status.signal(), Some(SIGKILL), "{:?}", run.status);
        assert!(run.acks >= n, "{} acknowledgements, killed after {n}", run.acks);
        *seen.entry(run.resolved).or_insert(0) += 1;
    }
    eprintln!("unacknowledged last transition (none / not applied / applied): {seen:?}");
}
