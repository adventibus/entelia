//! Indeterminate commits across instances (`store.md` §3, guarantee 2; `store-sqlite.md` §3.2):
//! a commit whose `COMMIT` failed is decided before any later transaction of any instance on the
//! file, a read of another instance included.
//!
//! The hazard: a failed `sync` leaves the commit's WAL frames in the file, beyond what the WAL
//! index counts. Every instance reads it absent; if nothing is written over those frames before
//! the last process stops, recovery counts them and the commit is present. So a reader must not
//! read it absent until a decision has been written.
//!
//! Each case: Engine A commits through the fault and answers `outcome_unknown`; Engine B, another
//! instance on the same file, reads the commit's outcome without writing anything of its own;
//! then a simulated crash (the database and WAL files copied while open, then opened, which runs
//! SQLite's recovery) must agree with what B read. A is in this process, deciding at once or
//! unable to, or in a child process killed before it could decide.
//!
//! The VFS wrapper is registered as the process's default VFS; this file is its own test binary.

use std::os::unix::process::ExitStatusExt as _;
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, Activation, CommitRequest, Engine, EngineError, InitialConfig, Outcome, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_sqlite_faults::{Op, Step, arm_steps, disarm, register};
use entelia_store_sqlite::SqliteStore;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn m0() -> InitialConfig {
    let data = Payload::from_pairs([(b"a".to_vec(), 1)]).unwrap();
    InitialConfig { executors: vec![(0, data)], channels: vec![], exposure: vec![] }
}

fn create(state: &Path) {
    let store = SqliteStore::create(state).unwrap();
    TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0()).unwrap();
}

fn acquire(engine: &TestEngine<'_>) -> Activation {
    let request = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    engine.acquire(&request).unwrap().unwrap()
}

/// Commits a computation of `a`'s executor through the armed `faults`.
fn commit_through(engine: &TestEngine<'_>, a: &Activation, faults: &[Step]) -> Result<(), EngineError> {
    let steps =
        vec![LocalStep::Comp { data: a.view.data.checked_add(&Payload::single(b"c".to_vec())).unwrap() }];
    let commit =
        CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n: a.n, steps, inputs: vec![] };
    arm_steps(faults);
    engine.commit(&commit).map(drop)
}

/// The journal's length in a copy of the files as they are now, opened (SQLite's recovery).
fn after_a_crash(state: &Path) -> u64 {
    let into = tempfile::tempdir().unwrap();
    let copy = into.path().join("copy.db");
    std::fs::copy(state, &copy).unwrap();
    let wal = state.with_extension("db-wal");
    if wal.exists() {
        std::fs::copy(&wal, into.path().join("copy.db-wal")).unwrap();
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open(SqliteStore::open(&copy).unwrap(), &clock, &notifier, Fifo).unwrap();
    engine.verify().unwrap();
    engine.snapshot().unwrap().journal.len() as u64
}

/// B reads the outcome of `(x, 0)`; a crash afterwards agrees with it; no mark is left.
fn b_reads_and_a_crash_agrees(b: &TestEngine<'_>, x: u64, state: &Path) {
    let seen = b.outcome(x, 0).unwrap();
    let present = match seen {
        Outcome::Applied { .. } => 1,
        Outcome::NotApplied { .. } => 0,
        other => panic!("{other:?}"),
    };
    assert_eq!(b.snapshot().unwrap().journal.len() as u64, present, "B's snapshot agrees with its outcome");
    assert_eq!(after_a_crash(state), present, "B read {seen:?}; recovery found the other");
    assert!(!marks(state).exists(), "the decision removed the mark");
    b.verify().unwrap();
}

fn marks(state: &Path) -> std::path::PathBuf {
    state.with_extension("db.undecided")
}

/// The fault plan is global: one case at a time.
static SERIAL: Mutex<()> = Mutex::new(());

/// A in this process; `faults` are armed for its commit.
fn in_process(faults: &[Step], marked: bool) {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let a = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let b = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    assert!(b.snapshot().unwrap().journal.is_empty());
    let right = acquire(&a);
    let (x, result) = (right.x, commit_through(&a, &right, faults));
    assert!(disarm(), "the fault was injected");
    assert!(matches!(result, Err(EngineError::OutcomeUnknown(_))), "{result:?}");
    assert_eq!(marks(&state).exists(), marked, "a mark is left only if A could not decide");
    b_reads_and_a_crash_agrees(&b, x, &state);
    // A goes on: its own next transaction decides (or finds it decided), then commits.
    assert_eq!(a.outcome(x, 0).unwrap(), b.outcome(x, 0).unwrap());
    a.verify().unwrap();
}

/// A's `COMMIT` fails at its `sync`; A decides before it answers.
#[test]
fn the_failing_instance_decides_before_it_answers() {
    in_process(&[Step::Fail(Op::Sync, 1)], false);
}

/// A's `COMMIT` fails at its `sync`, and its decision at its first `write`, before it reaches the
/// file: A answers with the commit undecided and its frames intact. The mark makes B decide
/// before it reads.
#[test]
fn another_instance_decides_before_it_reads_when_the_failing_one_cannot() {
    in_process(&[Step::Fail(Op::Sync, 1), Step::Fail(Op::Write, 1)], true);
}

/// The same, the other reader being a backup: it decides too, so the copy and the store agree.
#[test]
fn a_backup_decides_before_it_copies() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let a = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let right = acquire(&a);
    let result = commit_through(&a, &right, &[Step::Fail(Op::Sync, 1), Step::Fail(Op::Write, 1)]);
    assert!(disarm());
    assert!(matches!(result, Err(EngineError::OutcomeUnknown(_))), "{result:?}");
    let copy = dir.path().join("copy.db");
    SqliteStore::backup(&state, &copy).unwrap();
    assert_eq!(after_a_crash(&copy), after_a_crash(&state), "the copy and a recovery of the store");
    assert!(!marks(&state).exists());
}

/// A in a child process: its `COMMIT` fails at its `sync`, and it is killed at its decision's
/// first `write`, the commit undecided. B, open in this process throughout (so no recovery runs
/// when the child dies), decides before it reads.
#[test]
fn another_process_decides_before_it_reads_when_the_failing_one_dies() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let b = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    assert!(b.snapshot().unwrap().journal.is_empty());
    let status = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "instances_child", "--nocapture", "--test-threads=1"])
        .env("ENTELIA_INSTANCES_STATE", &state)
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(9), "the child is killed at its decision: {status:?}");
    assert!(marks(&state).exists(), "the child marked its commit before it could die");
    let x: u64 = std::fs::read_to_string(dir.path().join("x")).unwrap().parse().unwrap();
    b_reads_and_a_crash_agrees(&b, x, &state);
}

/// The child of the test above; without its variable (a normal test run) it does nothing.
#[test]
fn instances_child() {
    let Ok(state) = std::env::var("ENTELIA_INSTANCES_STATE") else { return };
    let state = Path::new(&state);
    register();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let a = Engine::open(SqliteStore::open(state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let right = acquire(&a);
    std::fs::write(state.with_file_name("x"), right.x.to_string()).unwrap();
    let result = commit_through(&a, &right, &[Step::Fail(Op::Sync, 1), Step::Kill(1)]);
    panic!("the child was not killed: {result:?}");
}

/// Commits `count` records of `gen:0`.
fn history(engine: &TestEngine<'_>, count: u64) {
    for _ in 0..count {
        let a = acquire(engine);
        commit_through(engine, &a, &[]).unwrap();
        let (executor, worker) = (a.executor, "w".into());
        engine.release(&ReleaseRequest { executor, worker, x: a.x, retry_after_ms: None }).unwrap();
    }
}

/// A process is killed inside the `COMMIT` that names a segment file and deletes its rows, at the
/// `sync`: the frames are written, not counted, and nothing marks them. Another instance, open
/// throughout, reads the segment absent and collects. A crash afterwards must not find the row
/// without its file (store-sqlite.md §4.3).
#[test]
fn a_collection_after_an_archive_killed_in_its_commit_loses_no_history() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let b = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    history(&b, 8);
    let journal = b.journal(1, 100).unwrap();
    let status = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "archive_child", "--nocapture", "--test-threads=1"])
        .env("ENTELIA_ARCHIVE_STATE", &state)
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(9), "the child is killed in its archive: {status:?}");
    // A copy of the files as a crash would leave them, the archive with them.
    let crash = || {
        let into = tempfile::tempdir().unwrap();
        for (from, to) in [("state.db", "copy.db"), ("state.db-wal", "copy.db-wal")] {
            std::fs::copy(dir.path().join(from), into.path().join(to)).unwrap();
        }
        std::fs::create_dir(into.path().join("copy.db.archive")).unwrap();
        for file in std::fs::read_dir(dir.path().join("state.db.archive")).unwrap() {
            let file = file.unwrap();
            std::fs::copy(file.path(), into.path().join("copy.db.archive").join(file.file_name())).unwrap();
        }
        into
    };
    let before = crash();
    let recovered = rusqlite::Connection::open(before.path().join("copy.db")).unwrap();
    let segments: i64 = recovered.query_row("SELECT count(*) FROM segment", [], |r| r.get(0)).unwrap();
    assert_eq!(segments, 1, "the hazard: a recovery now finds the archive's commit");

    assert_eq!(b.store().collect_archive().unwrap(), 1);
    let after = crash();
    let copy = SqliteStore::open(&after.path().join("copy.db")).unwrap();
    let copy = Engine::open(copy, &clock, &notifier, Fifo).unwrap();
    copy.verify().unwrap();
    assert_eq!(copy.journal(1, 100).unwrap(), journal);
    assert_eq!(b.journal(1, 100).unwrap(), journal);
}

/// The child of the test above: archives, killed at the first `sync`, its `COMMIT`'s (the segment
/// file itself is not written through SQLite).
#[test]
fn archive_child() {
    let Ok(state) = std::env::var("ENTELIA_ARCHIVE_STATE") else { return };
    register();
    let store = SqliteStore::open(Path::new(&state)).unwrap();
    arm_steps(&[Step::KillAt(Op::Sync, 1)]);
    let archived = store.archive(6, 6);
    panic!("the child was not killed: {archived:?}");
}
