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
//! The workload acquires with leases, commits (some empty), releases, and restores. Each
//! transition is acknowledged in a file once it has returned. The parent then reopens the store:
//! `open` succeeds, `verify` passes (nothing partial: the materialized state is the replay of the
//! journal, every checkpoint agrees), every acknowledged commit has the outcome it was told (or
//! rolled back by an acknowledged restore, or by the one restore that may have committed unseen),
//! every acknowledged release left no right, the right of an unreleased acquire is there with its
//! lease, and a new Worker continues from the committed state.
//!
//! Power loss (the OS losing written pages) is not simulated: it is SQLite's guarantee under
//! `synchronous = FULL` (`store-sqlite.md` §2), not the Engine's.

use std::io::Write as _;
use std::os::unix::process::ExitStatusExt as _;
use std::path::Path;
use std::process::{Command, ExitStatus};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, Outcome,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{Store, StoreFault, TxError};
use entelia_engine::{ChannelName, Endpoint, LocalStep, Payload, Sign};
use entelia_sqlite_faults::{Op, arm_kill, calls, kill_self, register, reset_calls};
use entelia_store_sqlite::{SqliteStore, SqliteTx};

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

const ROUNDS: u64 = 12;
const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 4 };
const LEASE_MS: u64 = 60_000;

type ChildEngine<'a> = Engine<Killing, &'a ManualClock, &'a RecordingNotifier, Fifo>;

/// The child's workload, `rounds` rounds: offered acquires with a lease; commits that read
/// everything incoming, write a new message on every owned endpoint, or are empty; releases; every
/// seventh round a restore that drops the last two records. Each transition, once returned, is
/// acknowledged as a line of the acknowledgement file:
/// `acquire x` / `commit x n record generation` / `release x` / `restore prefix generation`.
fn workload(engine: &ChildEngine<'_>, acks: &Path, rounds: u64) {
    let mut file = std::fs::OpenOptions::new().create(true).append(true).open(acks).unwrap();
    let mut ack = |line: String| writeln!(file, "{line}").unwrap();
    let mut last_record = 0u64;
    for round in 0..rounds {
        if round % 7 == 6 {
            let prefix = last_record.saturating_sub(2);
            let r = engine.restore(prefix).unwrap();
            ack(format!("restore {prefix} {}", r.generation));
            last_record = prefix;
            continue;
        }
        let request = AcquireRequest { worker: "child".into(), executor: None, lease_ms: Some(LEASE_MS) };
        let Some(a) = engine.acquire(&request).unwrap() else { continue };
        ack(format!("acquire {}", a.x));
        let mut steps: Vec<LocalStep> = a
            .view
            .endpoints
            .iter()
            .filter(|(_, incoming)| !incoming.is_empty())
            .map(|(p, incoming)| LocalStep::Read { p: *p, u: Payload::default(), v: incoming.clone() })
            .collect();
        let mut data = a.view.data.clone();
        for incoming in a.view.endpoints.values() {
            data = data.checked_add(incoming).unwrap();
        }
        // Keep the data small in long runs: the read messages are dropped by a computation.
        data = p(&[&format!("d{round}")]);
        steps.push(LocalStep::Comp { data: data.clone() });
        for (k, p) in a.view.endpoints.keys().enumerate() {
            let v = message(p, round, k);
            steps.push(LocalStep::Comp { data: data.checked_add(&v).unwrap() });
            steps.push(LocalStep::Write { p: *p, d0: data.clone(), v });
        }
        if round % 5 == 4 {
            steps.clear(); // an empty commit
        }
        let request = CommitRequest {
            executor: a.executor,
            worker: "child".into(),
            x: a.x,
            n: 0,
            steps,
            inputs: vec![],
        };
        let result = engine.commit(&request).unwrap();
        ack(format!("commit {} 0 {} {}", a.x, result.record, result.generation));
        last_record = result.record;
        let request =
            ReleaseRequest { executor: a.executor, worker: "child".into(), x: a.x, retry_after_ms: None };
        engine.release(&request).unwrap();
        ack(format!("release {}", a.x));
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
    workload(&engine, &dir.join("acks"), rounds);
    let io = calls(Op::Write) + calls(Op::Sync);
    std::fs::write(dir.join("counts"), format!("{} {io}", engine.store().writes.load(Ordering::SeqCst)))
        .unwrap();
}

/// How a run went.
struct Run {
    status: ExitStatus,
    acks: usize,
    /// For a free run: its write transactions and its `write` and `sync` calls.
    counts: Option<(u64, u64)>,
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
        while std::fs::read_to_string(&acks).map_or(0, |t| t.lines().count()) < n {
            assert!(start.elapsed() < Duration::from_secs(60), "{kill}: fewer than {n} acknowledgements");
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

    // Every acknowledged transition is there.
    let text = std::fs::read_to_string(&acks).unwrap_or_default();
    let lines: Vec<Vec<&str>> = text.lines().map(|l| l.split(' ').collect()).collect();
    let n = |s: &str| -> u64 { s.parse().unwrap() };
    let snapshot = engine.snapshot().unwrap();
    let acked_generation =
        lines.iter().filter(|l| l[0] == "restore").map(|l| n(l[2])).next_back().unwrap_or(0);
    // At most the last transition, unacknowledged, may have committed: a restore among them.
    assert!(
        snapshot.generation == acked_generation || snapshot.generation == acked_generation + 1,
        "{kill}: generation {} after acknowledged {acked_generation}",
        snapshot.generation
    );
    let unseen_restore = snapshot.generation == acked_generation + 1;
    for (i, line) in lines.iter().enumerate() {
        if line[0] != "commit" {
            continue;
        }
        let (x, record, generation) = (n(line[1]), n(line[3]), n(line[4]));
        let restored = lines[i..].iter().any(|l| l[0] == "restore" && n(l[1]) < record);
        let outcome = engine.outcome(x, 0).unwrap();
        let rolled_back = Outcome::RolledBack { record, generation };
        if restored {
            assert_eq!(outcome, rolled_back, "{kill}: acknowledged commit {line:?}, then restored");
        } else if outcome != (Outcome::Applied { record, generation }) {
            assert!(
                unseen_restore && outcome == rolled_back,
                "{kill}: acknowledged commit {line:?}: {outcome:?}"
            );
        }
    }
    let rights = engine.rights().unwrap();
    let acquired: Vec<u64> = lines.iter().filter(|l| l[0] == "acquire").map(|l| n(l[1])).collect();
    let released: Vec<u64> = lines.iter().filter(|l| l[0] == "release").map(|l| n(l[1])).collect();
    let open: Vec<u64> = acquired.iter().copied().filter(|x| !released.contains(x)).collect();
    assert!(open.len() <= 1, "{kill}: {open:?}");
    for right in &rights {
        assert!(!released.contains(&right.x), "{kill}: right {} survives its acknowledged release", right.x);
        assert_eq!(right.lease_expires, Some(LEASE_MS), "{kill}: the lease of right {}", right.x);
    }
    // The open right, unless its release (or a restore) committed unseen, or it was never
    // acknowledged at all: then a later unacknowledged acquire may hold one.
    if let Some(x) = open.first() {
        let last = lines.last().unwrap();
        // Only a release or a restore ends a right; the transition after a commit is the release.
        let unseen = last[0] == "commit";
        assert!(unseen || rights.iter().any(|r| r.x == *x), "{kill}: acquired right {x} lost");
    }
    assert!(rights.len() <= 1, "{kill}: {rights:?}");

    // Another Worker continues: the dead child's right is revoked, and an offered acquire and a
    // commit succeed.
    for right in &rights {
        assert!(engine.revoke(&right.executor).unwrap());
    }
    let a = engine
        .acquire(&AcquireRequest { worker: "next".into(), executor: None, lease_ms: None })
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
    engine.verify().unwrap();
    Run { status, acks: lines.len(), counts }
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
}

#[test]
fn every_write_transaction_killed_before_its_commit() {
    let dir = tempfile::tempdir().unwrap();
    let (writes, _) = free_run(dir.path());
    for k in 0..writes {
        let kill = format!("inside:{k}");
        assert_killed(&crash(dir.path(), &kill, None), &kill);
    }
}

#[test]
fn every_write_transaction_killed_after_its_commit() {
    let dir = tempfile::tempdir().unwrap();
    let (writes, _) = free_run(dir.path());
    for k in 0..writes {
        let kill = format!("after:{k}");
        assert_killed(&crash(dir.path(), &kill, None), &kill);
    }
}

#[test]
fn killed_at_every_write_and_sync() {
    let dir = tempfile::tempdir().unwrap();
    let (_, io) = free_run(dir.path());
    for k in 1..=io {
        let kill = format!("io:{k}");
        assert_killed(&crash(dir.path(), &kill, None), &kill);
    }
}

#[test]
fn killed_at_random_times() {
    let dir = tempfile::tempdir().unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..20 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        // After 1 to 60 acknowledgements, then up to 3 ms more: anywhere in a transition.
        let n = 1 + (seed % 60) as usize;
        let run = crash(dir.path(), "forever", Some((n, Duration::from_micros((seed >> 8) % 3_000))));
        assert_eq!(run.status.signal(), Some(SIGKILL), "{:?}", run.status);
        assert!(run.acks >= n, "{} acknowledgements, killed after {n}", run.acks);
    }
}
