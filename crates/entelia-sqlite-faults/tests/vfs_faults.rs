//! SQ-2 (`store-sqlite.md` §5): I/O faults injected by a SQLite VFS wrapper (this crate's library)
//! that fails a chosen `write`, `sync` or `truncate` call. For each such call of an Engine commit
//! (every one, or an even sample of them for the large commit):
//!
//! - the commit is applied (`Ok`), rolled back (`store_unavailable`) or indeterminate
//!   (`outcome_unknown`);
//! - a simulated crash at that moment (the database and WAL files copied while the store is open,
//!   then opened, which runs SQLite's recovery) sees a committed state: the commit present if it
//!   was applied, absent if it was rolled back, either if it was indeterminate;
//! - an indeterminate commit is decided before it answers (store-sqlite.md §3); if that decision
//!   fails too, the next transaction decides, and a fault in it makes it `store_unavailable`, and
//!   the one after decides (`a_failed_decision_is_made_by_a_later_transaction`; across instances
//!   and processes, `instances.rs`);
//! - the next transaction sees the commit present if applied, absent otherwise (indeterminate
//!   included: store-sqlite.md §3 allows present only if the WAL index had already counted the
//!   frames, which a failed `write` or `sync` never leaves), and so does a crash copy after it;
//! - the store then continues: `verify` passes, a later commit is applied.
//!
//! Commits of 10 bytes and 20 000 bytes fit in SQLite's page cache and write only at `COMMIT`;
//! one of 6 MB spills pages to the WAL before `COMMIT` (those faults roll back) and, with the
//! earlier ones, passes the WAL's autocheckpoint threshold (faults in the checkpoint that follows
//! the commit leave it applied).
//!
//! The wrapper is registered as the process's default VFS; this file is its own test binary.

use std::path::Path;
use std::sync::Mutex;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::Activation;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, InitialChannel, InitialConfig,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::{ChannelName, Endpoint, Identity, LocalStep, Payload, Sign};
use entelia_sqlite_faults::{Op, arm, calls, disarm, register, reset_calls};
use entelia_store_sqlite::SqliteStore;

// ---- the test -----------------------------------------------------------------------------------

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn m0() -> InitialConfig {
    InitialConfig {
        executors: vec![(0, p(&["a"])), (1, p(&["b"]))],
        channels: vec![InitialChannel {
            k: 0,
            plus: (0, Payload::default()),
            minus: (1, Payload::default()),
        }],
        exposure: vec![],
    }
}

/// A commit by `gen:0` that writes `size` bytes toward `gen:1` (large ones spill pages).
fn commit(engine: &TestEngine<'_>, tag: &str, size: usize) -> Result<(), EngineError> {
    let a = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "w".into(),
            executor: Some(Identity::Gen(0)),
            lease_ms: None,
        })?
        .expect("named");
    commit_with(engine, &a, tag, size)?;
    release(engine, &a);
    Ok(())
}

fn release(engine: &TestEngine<'_>, a: &Activation) {
    let request = entelia_engine::engine::ReleaseRequest {
        executor: a.executor,
        worker: "w".into(),
        x: a.x,
        retry_after_ms: None,
    };
    engine.release(&request).unwrap();
}

fn commit_with(engine: &TestEngine<'_>, a: &Activation, tag: &str, size: usize) -> Result<(), EngineError> {
    let v = Payload::single(format!("{tag}:{}", "x".repeat(size)).into_bytes());
    let d = a.view.data.clone();
    let steps = vec![
        LocalStep::Comp { data: d.checked_add(&v).unwrap() },
        LocalStep::Write { p: Endpoint::new(ChannelName::Init(0), Sign::Plus), d0: d, v },
    ];
    engine.commit(&CommitRequest {
        executor: Identity::Gen(0),
        worker: "w".into(),
        x: a.x,
        n: a.n,
        steps,
        inputs: vec![],
    })?;
    Ok(())
}

/// The journal length of a copy of the files taken now (what a crash would leave), after
/// SQLite's recovery at open. (Copying closes a descriptor of the open database, which drops this
/// process's POSIX locks on it; harmless here, where this process is the only user of the file.)
fn after_a_crash(state: &Path, into: &Path) -> u64 {
    let copy = into.join("copy.db");
    std::fs::copy(state, &copy).unwrap();
    let wal = state.with_extension("db-wal");
    if wal.exists() {
        std::fs::copy(&wal, into.join("copy.db-wal")).unwrap();
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open(SqliteStore::open(&copy).unwrap(), &clock, &notifier, Fifo).unwrap();
    engine.verify().unwrap();
    engine.snapshot().unwrap().journal.len() as u64
}

#[derive(Debug, Default)]
struct Seen {
    applied: u32,
    rolled_back: u32,
    indeterminate: u32,
    /// Crash copies taken at the fault of an indeterminate commit that had it.
    indeterminate_crash_present: u32,
    /// Deciding transactions failed by a second fault.
    deciding_failed: u32,
}

/// The fault plan is global: one injection run at a time.
static SERIAL: Mutex<()> = Mutex::new(());

fn inject(op: Op, size: usize, samples: u64) -> Seen {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let setup = |dir: &Path| {
        let state = dir.join("state.db");
        let store = SqliteStore::create(&state).unwrap();
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0()).unwrap();
        state
    };
    // A free run counts the calls of `op` the commit makes.
    let count = {
        let dir = tempfile::tempdir().unwrap();
        let state = setup(dir.path());
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
        for i in 0..3 {
            commit(&engine, &format!("before{i}"), size).unwrap();
        }
        let a = named(&engine);
        reset_calls();
        commit_with(&engine, &a, "faulted", size).unwrap();
        calls(op)
    };
    let ks: Vec<u64> = if count <= samples {
        (1..=count).collect()
    } else {
        (0..samples).map(|i| 1 + i * (count - 1) / (samples - 1)).collect()
    };
    eprintln!("{op:?}, {size} bytes: {count} calls in the commit, {} injected", ks.len());

    let mut seen = Seen::default();
    for k in ks {
        let dir = tempfile::tempdir().unwrap();
        let state = setup(dir.path());
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
        for i in 0..3 {
            commit(&engine, &format!("before{i}"), size).unwrap();
        }
        let length = engine.snapshot().unwrap().journal.len() as u64;
        let a = named(&engine);

        arm(op, k);
        let result = commit_with(&engine, &a, "faulted", size);
        assert!(disarm(), "{op:?} {k}: the fault was injected");

        // A crash now: a committed state, consistent with what the commit reported.
        let crash = tempfile::tempdir().unwrap();
        let at_crash = after_a_crash(&state, crash.path());
        assert!(at_crash == length || at_crash == length + 1, "{op:?} {k}: crash copy at {at_crash}");
        let crash_present = at_crash == length + 1;
        match &result {
            Ok(()) => {
                assert!(crash_present, "{op:?} {k}: applied, absent after a crash");
                seen.applied += 1;
            }
            Err(EngineError::StoreUnavailable(_)) => {
                assert!(!crash_present, "{op:?} {k}: rolled back, present after a crash");
                seen.rolled_back += 1;
            }
            Err(EngineError::OutcomeUnknown(_)) => {
                seen.indeterminate += 1;
                seen.indeterminate_crash_present += u32::from(crash_present);
                // A fault in the deciding transaction: it fails, and the next one decides.
                arm(Op::Write, 1);
                let deciding = engine.snapshot();
                if disarm() {
                    assert!(
                        matches!(deciding, Err(EngineError::StoreUnavailable(_))),
                        "{op:?} {k}: a failed deciding transaction: {deciding:?}"
                    );
                    seen.deciding_failed += 1;
                }
            }
            Err(other) => panic!("{op:?} {k}: {other:?}"),
        }
        // The next transaction, a read, sees the decision; a crash copy after it sees the same.
        let present = engine.snapshot().unwrap().journal.len() as u64 == length + 1;
        assert_eq!(present, result.is_ok(), "{op:?} {k}: {result:?}, present {present}");
        assert_eq!(
            after_a_crash(&state, crash.path()),
            length + u64::from(present),
            "{op:?} {k}: crash copy"
        );
        // The store continues: the right is released, a new commit is applied.
        engine.verify().unwrap();
        release(&engine, &a);
        commit(&engine, "next", size).unwrap();
        engine.verify().unwrap();
        let expected = length + u64::from(present) + 1;
        assert_eq!(engine.snapshot().unwrap().journal.len() as u64, expected, "{op:?} {k}: continuing");
        assert_eq!(after_a_crash(&state, crash.path()), expected, "{op:?} {k}: crash copy after continuing");
    }
    seen
}

fn named(engine: &TestEngine<'_>) -> Activation {
    engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "w".into(),
            executor: Some(Identity::Gen(0)),
            lease_ms: None,
        })
        .unwrap()
        .unwrap()
}

#[test]
fn failed_writes() {
    for size in [10, 20_000] {
        let seen = inject(Op::Write, size, u64::MAX);
        eprintln!("write, {size} bytes: {seen:?}");
        assert!(seen.indeterminate > 0, "{seen:?}");
    }
}

#[test]
fn failed_writes_of_a_spilling_commit() {
    let seen = inject(Op::Write, 6_000_000, 40);
    eprintln!("write, 6 MB: {seen:?}");
    assert!(seen.rolled_back > 0, "spilled pages written before COMMIT: {seen:?}");
    assert!(seen.indeterminate > 0, "{seen:?}");
    assert!(seen.applied > 0, "faults in the autocheckpoint after the commit: {seen:?}");
}

#[test]
fn failed_syncs() {
    let seen = inject(Op::Sync, 10, u64::MAX);
    eprintln!("sync: {seen:?}");
    assert!(seen.indeterminate > 0, "a failed sync of the commit is indeterminate: {seen:?}");
}

/// A commit never truncates (SQ-2): there is no `truncate` call to fail.
#[test]
fn a_commit_never_truncates() {
    let seen = inject(Op::Truncate, 10, u64::MAX);
    assert_eq!(seen.applied + seen.rolled_back + seen.indeterminate, 0, "{seen:?}");
}

/// Group commit (store-sqlite.md §3.1): a failed `sync` of a `COMMIT` that several concurrent
/// commits share fails every one of them alike, none answers applied, the decision makes them all
/// absent, and a crash copy agrees. Batching depends on timing: runs are repeated until one
/// shows a failed `COMMIT` shared by two commits or more.
#[test]
fn a_failed_sync_of_a_shared_commit_fails_each_member() {
    const N: u64 = 8;
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let m0 = InitialConfig {
        executors: (0..N).map(|k| (k, p(&[&format!("e{k}")]))).collect(),
        channels: vec![],
        exposure: vec![],
    };
    let mut shared = 0;
    for attempt in 0..60 {
        let dir = tempfile::tempdir().unwrap();
        let state = dir.path().join("state.db");
        let store = SqliteStore::create(&state).unwrap();
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0).unwrap();
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = Engine::open(store, &clock, &notifier, Fifo).unwrap();
        let held: Vec<Activation> = (0..N)
            .map(|k| {
                let request = AcquireRequest {
                    classes: None,
                    worker: "w".into(),
                    executor: Some(Identity::Gen(k)),
                    lease_ms: None,
                };
                engine.acquire(&request).unwrap().unwrap()
            })
            .collect();
        let commit_of = |a: &Activation| CommitRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            n: a.n,
            steps: vec![LocalStep::Comp { data: a.view.data.checked_add(&p(&["c"])).unwrap() }],
            inputs: vec![],
        };
        let barrier = std::sync::Barrier::new(N as usize + 1);
        let results: Vec<_> = std::thread::scope(|scope| {
            let threads: Vec<_> = held
                .iter()
                .map(|a| {
                    let (engine, barrier, request) = (&engine, &barrier, commit_of(a));
                    scope.spawn(move || {
                        barrier.wait();
                        engine.commit(&request).map(|_| ())
                    })
                })
                .collect();
            arm(Op::Sync, 1);
            barrier.wait();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        assert!(disarm(), "attempt {attempt}: the fault was injected");
        let failed = results.iter().filter(|r| r.is_err()).count();
        for result in &results {
            assert!(
                matches!(
                    result,
                    Ok(()) | Err(EngineError::OutcomeUnknown(_) | EngineError::StoreUnavailable(_))
                ),
                "attempt {attempt}: {result:?}"
            );
        }
        assert!(failed >= 1, "attempt {attempt}: the failed COMMIT answered every member applied");
        // Decided: exactly the applied commits are present, now and after a crash.
        let applied = (N as usize - failed) as u64;
        assert_eq!(
            engine.snapshot().unwrap().journal.len() as u64,
            applied,
            "attempt {attempt}: {results:?}"
        );
        let crash = tempfile::tempdir().unwrap();
        assert_eq!(after_a_crash(&state, crash.path()), applied, "attempt {attempt}: crash copy");
        engine.verify().unwrap();
        // Every outcome agrees with its answer; the store continues.
        for (a, result) in held.iter().zip(&results) {
            let outcome = engine.outcome(a.x, a.n).unwrap();
            assert_eq!(
                matches!(outcome, entelia_engine::engine::Outcome::Applied { .. }),
                result.is_ok(),
                "attempt {attempt}: {outcome:?} for {result:?}"
            );
            if result.is_err() {
                engine.commit(&commit_of(a)).unwrap();
            }
            release(&engine, a);
        }
        assert_eq!(engine.snapshot().unwrap().journal.len() as u64, N);
        engine.verify().unwrap();
        if failed >= 2 {
            shared += 1;
            if shared >= 3 {
                eprintln!("{attempt} attempts; last: {failed} of {N} commits in the failed COMMIT");
                return;
            }
        }
    }
    panic!("no failed COMMIT was shared by two commits in 60 attempts ({shared} were)");
}

/// A forget's write transaction under each `write` and `sync` fault (engine.md §3.7): it is
/// applied (`Ok`), rolled back (`store_unavailable`) or indeterminate (`outcome_unknown`, decided
/// before any later transaction); nothing is partial: the horizon is the old or the new one, the
/// same now and after a crash, and `verify` passes from the base either way.
#[test]
fn a_forget_under_each_fault() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let prepare = |dir: &Path| {
        let state = dir.join("state.db");
        let store = SqliteStore::create(&state).unwrap();
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0()).unwrap();
        state
    };
    let horizon_after_a_crash = |state: &Path| {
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
        engine.snapshot().unwrap().horizon
    };
    let mut seen = Seen::default();
    for op in [Op::Write, Op::Sync] {
        for k in 1.. {
            let dir = tempfile::tempdir().unwrap();
            let state = prepare(dir.path());
            let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
            let engine = Engine::open(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo).unwrap();
            for i in 0..12 {
                commit(&engine, &format!("r{i}"), 2_000).unwrap();
            }
            arm(op, k);
            let result = engine.forget(8, engine.position().unwrap().0);
            if !disarm() {
                break; // past the forget's last call of `op`
            }
            let horizon = engine.snapshot().unwrap().horizon;
            match &result {
                Ok(r) => {
                    assert_eq!((r.horizon, horizon), (8, 8), "{op:?} {k}");
                    seen.applied += 1;
                }
                Err(EngineError::StoreUnavailable(_)) => {
                    assert_eq!(horizon, 0, "{op:?} {k}: rolled back, yet forgotten");
                    seen.rolled_back += 1;
                }
                Err(EngineError::OutcomeUnknown(_)) => {
                    assert!(horizon == 0 || horizon == 8, "{op:?} {k}: {horizon}");
                    seen.indeterminate += 1;
                }
                other => panic!("{op:?} {k}: {other:?}"),
            }
            assert_eq!(horizon_after_a_crash(&state), horizon, "{op:?} {k}: a crash copy disagrees");
            engine.verify().unwrap();
            // The store goes on: the forget again, then a commit.
            assert_eq!(engine.forget(8, engine.position().unwrap().0).unwrap().horizon, 8);
            commit(&engine, "after", 10).unwrap();
            engine.verify().unwrap();
        }
    }
    eprintln!("forget under faults: {seen:?}");
    assert!(seen.indeterminate > 0, "{seen:?}");
}

/// The commit's `sync` fails, then its own decision's first `write`: it answers `outcome_unknown`
/// undecided. The next transaction decides first; a fault in that decision refuses it
/// `store_unavailable` with nothing run; the one after decides, and a crash agrees with it.
#[test]
fn a_failed_decision_is_made_by_a_later_transaction() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state.db");
    let store = SqliteStore::create(&state).unwrap();
    TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0()).unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open(store, &clock, &notifier, Fifo).unwrap();
    commit(&engine, "before", 10).unwrap();
    let a = named(&engine);
    entelia_sqlite_faults::arm_steps(&[
        entelia_sqlite_faults::Step::Fail(Op::Sync, 1),
        entelia_sqlite_faults::Step::Fail(Op::Write, 1),
    ]);
    let result = commit_with(&engine, &a, "faulted", 10);
    assert!(disarm());
    assert!(matches!(result, Err(EngineError::OutcomeUnknown(_))), "{result:?}");
    arm(Op::Write, 1);
    let deciding = engine.snapshot();
    assert!(disarm(), "the next transaction decides first");
    assert!(matches!(deciding, Err(EngineError::StoreUnavailable(_))), "{deciding:?}");
    let length = engine.snapshot().unwrap().journal.len() as u64;
    assert_eq!(length, 1, "decided absent: the WAL index never counted the frames");
    let crash = tempfile::tempdir().unwrap();
    assert_eq!(after_a_crash(&state, crash.path()), length);
    engine.verify().unwrap();
}
