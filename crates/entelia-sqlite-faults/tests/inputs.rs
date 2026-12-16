//! Fenced inputs (`engine.md` §13, E-09) through I/O faults and crashes: a fenced submit is stored
//! whole, with its fence, or not at all; a commit that takes a fenced input and loses its answer is
//! decided, and after a restore the input is either taken by the kept record or fenced, never
//! offered again. Each case is checked by another instance on the same file and by a simulated
//! crash (the files copied while open, then opened: SQLite's recovery).
//!
//! The VFS wrapper is registered as the process's default VFS; this file is its own test binary.

use std::os::unix::process::ExitStatusExt as _;
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, InitialConfig, InputStatus, Outcome,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{InputRow, ReadTx, Store};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_sqlite_faults::{Op, Step, arm_steps, disarm, register};
use entelia_store_sqlite::SqliteStore;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

static SERIAL: Mutex<()> = Mutex::new(());

fn create(state: &Path) {
    let store = SqliteStore::create(state).unwrap();
    let m0 = InitialConfig {
        executors: vec![(0, Payload::single(b"u".to_vec()))],
        channels: vec![],
        exposure: vec![("u".into(), 0)],
    };
    TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0).unwrap();
}

fn rows(engine: &TestEngine<'_>) -> Vec<InputRow> {
    engine.store().read(|tx| (1..=8).filter_map(|id| tx.input(id).transpose()).collect()).unwrap()
}

/// The inputs in a copy of the files as they are now, opened (SQLite's recovery).
fn after_a_crash(state: &Path) -> Vec<InputRow> {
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
    rows(&engine)
}

/// At most one input, and fenced to generation 0 if there is one.
fn whole_or_absent(inputs: &[InputRow]) {
    assert!(inputs.len() <= 1, "{inputs:?}");
    for i in inputs {
        assert_eq!((i.fence, i.taken, i.body.as_slice()), (Some(0), None, b"in".as_slice()));
    }
}

fn submit_through(faults: &[Step]) {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let a = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let b = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    arm_steps(faults);
    let result = a.submit_input("u", b"in", Some(0));
    assert!(disarm(), "the fault was injected");
    assert!(result.is_err(), "{result:?}");
    let seen = rows(&b);
    whole_or_absent(&seen);
    assert_eq!(after_a_crash(&state), seen, "recovery agrees with what B read");
    // A restore fences it, if it is there.
    b.restore(0).unwrap();
    for i in rows(&b) {
        assert_eq!(b.input_status("u", i.id).unwrap(), InputStatus::Fenced { generation: 0 });
    }
    b.verify().unwrap();
}

/// The submit's `COMMIT` fails at its `sync`.
#[test]
fn a_fenced_submit_failing_at_its_sync_is_stored_whole_or_not_at_all() {
    submit_through(&[Step::Fail(Op::Sync, 1)]);
}

/// The submit's first `write` fails.
#[test]
fn a_fenced_submit_failing_at_its_first_write_stores_nothing() {
    submit_through(&[Step::Fail(Op::Write, 1)]);
}

/// A child process is killed at its submit's first `sync`; this process, open throughout, and a
/// recovered copy find the input whole, fenced, or absent.
#[test]
fn a_fenced_submit_killed_in_its_commit_is_stored_whole_or_not_at_all() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let b = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let status = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "submit_child", "--nocapture", "--test-threads=1"])
        .env("ENTELIA_INPUTS_STATE", &state)
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(9), "the child is killed in its submit: {status:?}");
    let seen = rows(&b);
    whole_or_absent(&seen);
    assert_eq!(after_a_crash(&state), seen);
    b.verify().unwrap();
}

/// The child of the test above; without its variable (a normal test run) it does nothing.
#[test]
fn submit_child() {
    let Ok(state) = std::env::var("ENTELIA_INPUTS_STATE") else { return };
    register();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let a = Engine::open(SqliteStore::open(Path::new(&state)).unwrap(), &clock, &notifier, Fifo).unwrap();
    arm_steps(&[Step::Kill(1)]);
    let result = a.submit_input("u", b"in", Some(0));
    panic!("the child was not killed: {result:?}");
}

/// A commit takes a fenced input; its answer is lost (`COMMIT` fails at its `sync`, and, with
/// `undecided`, the decision's first `write` too). Another instance restores to the journal's end
/// (generation 1). Whatever the outcome, the input is never pending again: taken by the kept record
/// if the commit was applied, `fenced` if not; a recovered copy agrees.
fn lost_commit_then_restore(faults: &[Step]) {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    create(&state);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let a = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let b = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
    let id = a.submit_input("u", b"in", Some(0)).unwrap();
    let request = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let r = a.acquire(&request).unwrap().unwrap();
    let steps =
        vec![LocalStep::Comp { data: r.view.data.checked_add(&Payload::single(b"c".to_vec())).unwrap() }];
    let commit =
        CommitRequest { executor: r.executor, worker: "w".into(), x: r.x, n: r.n, steps, inputs: vec![id] };
    arm_steps(faults);
    let result = a.commit(&commit);
    assert!(disarm(), "the fault was injected");
    assert!(matches!(result, Err(EngineError::OutcomeUnknown(_))), "{result:?}");

    let (_, length) = b.position().unwrap();
    assert_eq!(b.restore(length).unwrap().generation, 1);
    let expected = match b.outcome(r.x, 0).unwrap() {
        Outcome::Applied { record, generation } => InputStatus::Committed { record, generation },
        Outcome::NotApplied { .. } => InputStatus::Fenced { generation: 0 },
        other => panic!("{other:?}"),
    };
    assert_eq!(b.input_status("u", id).unwrap(), expected);
    assert_eq!(a.input_status("u", id).unwrap(), expected, "both instances answer alike");
    assert!(b.store().read(|tx| tx.pending_inputs(&Identity::Gen(0), 1)).unwrap().is_empty());
    // The Worker's retry of the same commit: its right ended with the restore; nothing is taken.
    assert_eq!(a.commit(&commit).map(drop), Err(EngineError::StaleRight));
    assert_eq!(b.input_status("u", id).unwrap(), expected);
    let recovered = after_a_crash(&state);
    assert_eq!(recovered.iter().map(|i| (i.id, i.fence, i.taken)).collect::<Vec<_>>(), {
        let live = rows(&b);
        live.iter().map(|i| (i.id, i.fence, i.taken)).collect::<Vec<_>>()
    });
    a.verify().unwrap();
    b.verify().unwrap();
}

#[test]
fn a_lost_commit_of_a_fenced_input_decided_by_its_instance_then_a_restore() {
    lost_commit_then_restore(&[Step::Fail(Op::Sync, 1)]);
}

#[test]
fn a_lost_commit_of_a_fenced_input_left_undecided_then_a_restore() {
    lost_commit_then_restore(&[Step::Fail(Op::Sync, 1), Step::Fail(Op::Write, 1)]);
}
