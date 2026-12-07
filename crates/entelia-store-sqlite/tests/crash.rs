//! Process kills (milestone criteria 5 and 7; `verification.md` §7): a child process runs a
//! workload on a store file and is killed
//!
//! - inside each write transaction, after the transaction function's writes and before the
//!   commit (SQLite makes nothing of a transaction durable before its commit, so a kill at any
//!   write of the function is the same failure);
//! - after each commit, before the Engine's response reaches the caller;
//! - at random times, by `SIGKILL` from the parent, which also lands inside SQLite's commit and
//!   its `fsync`.
//!
//! The parent then reopens the store: `open` succeeds, `verify` passes (nothing partial: the
//! materialized state is the replay of the journal, every checkpoint agrees), every commit the
//! child acknowledged is `applied` at the record it was told, and a new Worker continues from the
//! committed state.
//!
//! Power loss (the OS losing written pages) is not simulated: it is SQLite's guarantee under
//! `synchronous = FULL` (`store-sqlite.md` §2), not the Engine's.

use std::io::Write as _;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, Outcome,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{Store, StoreFault, TxError};
use entelia_engine::{ChannelName, Endpoint, LocalStep, Payload, Sign};
use entelia_store_sqlite::{SqliteStore, SqliteTx};

/// Where the child is killed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kill {
    /// Inside the k-th write transaction, before its commit.
    Inside(u64),
    /// After the k-th write transaction committed, before its result is returned.
    AfterCommit(u64),
    /// Never by itself (the parent sends `SIGKILL`).
    Never,
}

impl Kill {
    fn parse(text: &str) -> Kill {
        let (mode, k) = text.split_once(':').unwrap();
        match mode {
            "inside" => Kill::Inside(k.parse().unwrap()),
            "after" => Kill::AfterCommit(k.parse().unwrap()),
            _ => Kill::Never,
        }
    }
}

/// A Store that kills the process at one write transaction.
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
                std::process::abort()
            });
        }
        let result = self.inner.write(f);
        if self.kill == Kill::AfterCommit(k) {
            std::process::abort();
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

/// The child's workload: offered acquires; commits that read everything incoming, write a new
/// message on every owned endpoint, or are empty; releases. Each acknowledged commit is appended to
/// the acknowledgement file as `x n record generation` before the next transition starts.
fn workload<S: Store>(engine: &Engine<S, &ManualClock, &RecordingNotifier, Fifo>, acks: &Path) {
    let mut file = std::fs::OpenOptions::new().create(true).append(true).open(acks).unwrap();
    for round in 0..ROUNDS {
        let Some(a) = engine
            .acquire(&AcquireRequest { worker: "child".into(), executor: None, lease_ms: None })
            .unwrap()
        else {
            continue;
        };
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
        if round % 5 != 4 {
            for (k, p) in a.view.endpoints.keys().enumerate() {
                let v = message(p, round, k);
                steps.push(LocalStep::Comp { data: data.checked_add(&v).unwrap() });
                steps.push(LocalStep::Write { p: *p, d0: data.clone(), v });
            }
        }
        if round % 5 == 4 {
            steps.clear(); // an empty commit
        } else if steps.is_empty() {
            steps.push(LocalStep::Comp { data: data.checked_add(&p(&[&format!("r{round}")])).unwrap() });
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
        writeln!(file, "{} 0 {} {}", a.x, result.record, result.generation).unwrap();
        engine
            .release(&ReleaseRequest {
                executor: a.executor,
                worker: "child".into(),
                x: a.x,
                retry_after_ms: None,
            })
            .unwrap();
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
    let (Ok(state), Ok(kill), Ok(acks)) = (
        std::env::var("ENTELIA_CRASH_STATE"),
        std::env::var("ENTELIA_CRASH_KILL"),
        std::env::var("ENTELIA_CRASH_ACKS"),
    ) else {
        return;
    };
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = Killing {
        inner: SqliteStore::open(Path::new(&state)).unwrap(),
        kill: Kill::parse(&kill),
        writes: AtomicU64::new(0),
    };
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, CONFIG).unwrap();
    workload(&engine, Path::new(&acks));
}

/// Creates a store, runs the child with `kill`, and checks the store it leaves.
fn crash(dir: &Path, kill: &str, sigkill_after_ms: Option<u64>) -> (usize, bool) {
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
        .env("ENTELIA_CRASH_ACKS", &acks)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    if let Some(ms) = sigkill_after_ms {
        std::thread::sleep(std::time::Duration::from_millis(ms));
        let _ = child.kill(); // SIGKILL
    }
    let status = child.wait().unwrap();
    let killed = !status.success();

    // Recovery: open, verify, every acknowledged commit applied where it was told.
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open_with(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo, CONFIG)
        .unwrap_or_else(|e| panic!("{kill}: open after the kill: {e:?}"));
    engine.verify().unwrap_or_else(|e| panic!("{kill}: verify after the kill: {e:?}"));
    let text = std::fs::read_to_string(&acks).unwrap_or_default();
    let acked: Vec<Vec<u64>> =
        text.lines().map(|l| l.split(' ').map(|v| v.parse().unwrap()).collect()).collect();
    for a in &acked {
        let outcome = engine.outcome(a[0], a[1]).unwrap();
        assert_eq!(
            outcome,
            Outcome::Applied { record: a[2], generation: a[3] },
            "{kill}: acknowledged commit {a:?}"
        );
    }
    let length = engine.snapshot().unwrap().journal.len();
    assert!(length >= acked.len(), "{kill}: {length} records, {} acknowledged", acked.len());

    // Another Worker continues from the committed state: the dead child's rights are revoked
    // (it had no lease), and an offered acquire and a commit succeed.
    for right in engine.rights().unwrap() {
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
    (acked.len(), killed)
}

/// Kill points: each round has at most four write transactions (acquire, commit, checkpoint,
/// release); points past the end of the workload let it run free.
const KILL_POINTS: u64 = ROUNDS * 4;

#[test]
fn the_workload_runs_free() {
    let dir = tempfile::tempdir().unwrap();
    let (acked, killed) = crash(dir.path(), "never:0", None);
    assert!(!killed);
    assert!(acked >= ROUNDS as usize / 2, "{acked} commits");
}

#[test]
fn every_write_transaction_killed_before_its_commit() {
    let dir = tempfile::tempdir().unwrap();
    let mut killed = 0;
    for k in 0..KILL_POINTS {
        let (_, was) = crash(dir.path(), &format!("inside:{k}"), None);
        killed += usize::from(was);
    }
    assert!(killed >= ROUNDS as usize * 2, "only {killed} kills happened");
}

#[test]
fn every_write_transaction_killed_after_its_commit() {
    let dir = tempfile::tempdir().unwrap();
    let mut killed = 0;
    for k in 0..KILL_POINTS {
        let (_, was) = crash(dir.path(), &format!("after:{k}"), None);
        killed += usize::from(was);
    }
    assert!(killed >= ROUNDS as usize * 2, "only {killed} kills happened");
}

#[test]
fn killed_at_random_times() {
    let dir = tempfile::tempdir().unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..15 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        crash(dir.path(), "never:0", Some(5 + seed % 60));
    }
}
