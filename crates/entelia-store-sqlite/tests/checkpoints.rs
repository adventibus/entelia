//! Checkpoints (engine.md §9): written at the configured interval, used by restore, checked by
//! `verify`; a restore to every position gives the same state with and without them.

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialChannel, InitialConfig,
    ReleaseRequest,
};
use entelia_engine::notify::{Notice, RecordingNotifier};
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{
    CheckpointRow, CheckpointWrite, LogicalWrite, ReadTx, Store, StoreFault, TxError,
};
use entelia_engine::{ChannelName, Endpoint, Identity, LocalStep, Payload, Sign};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use std::sync::{Barrier, Mutex};

use entelia_store_sqlite::{SqliteStore, SqliteTx};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

/// Two executors joined by `init(0)`: `gen:0` owns `+`, `gen:1` owns `−`.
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

fn start<'a>(clock: &'a ManualClock, notifier: &'a RecordingNotifier, interval: u64) -> TestEngine<'a> {
    let store = SqliteStore::memory().unwrap();
    TestEngine::init(&store, &Fifo, &clock, &m0()).unwrap();
    Engine::open_with(
        store,
        clock,
        notifier,
        Fifo,
        EngineConfig { checkpoint_interval_records: interval, ..EngineConfig::default() },
    )
    .unwrap()
}

/// `records` commits alternating between the two executors: `gen:0` writes a message, `gen:1`
/// reads what arrived and spawns a child on every third round, and every fourth commit is empty.
fn history(engine: &TestEngine<'_>, records: u64) {
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    for round in 0..records {
        let cre = Identity::Gen(round % 2);
        let a = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(cre),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        let steps = if round % 4 == 3 {
            vec![]
        } else if round % 2 == 0 {
            let v = p(&[&format!("m{round}")]);
            let d = a.view.data.clone();
            vec![
                LocalStep::Comp { data: d.checked_add(&v).unwrap() },
                LocalStep::Write { p: e(Sign::Plus), d0: d, v },
            ]
        } else {
            let incoming = a.view.endpoints[&e(Sign::Minus)].clone();
            let mut steps = vec![LocalStep::Read { p: e(Sign::Minus), u: Payload::default(), v: incoming }];
            if round % 3 == 0 {
                steps.push(LocalStep::Spawn {
                    v: Payload::default(),
                    e: ChannelName::Init(5),
                    sigma: Sign::Plus,
                });
            }
            steps
        };
        engine
            .commit(&CommitRequest { executor: cre, worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
            .unwrap();
        engine.checkpoint_if_due().unwrap();
        engine
            .release(&ReleaseRequest { executor: cre, worker: "w".into(), x: a.x, retry_after_ms: None })
            .unwrap();
    }
}

fn checkpoint_indices(engine: &TestEngine<'_>) -> Vec<u64> {
    let mut found = Vec::new();
    let mut below = u64::MAX;
    while let Some(c) = engine.store().read(|tx| tx.checkpoint_at_or_before(below)).unwrap() {
        found.push(c.index);
        if c.index == 0 {
            break;
        }
        below = c.index - 1;
    }
    found.reverse();
    found
}

#[test]
fn checkpoints_follow_the_interval() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&clock, &notifier, 3);
    history(&engine, 10);
    assert_eq!(checkpoint_indices(&engine), [3, 6, 9]);
    engine.verify().unwrap();
    // An explicit checkpoint at the current length; a second one there changes nothing.
    engine.checkpoint().unwrap();
    engine.checkpoint().unwrap();
    assert_eq!(checkpoint_indices(&engine), [3, 6, 9, 10]);
    engine.verify().unwrap();
    // No checkpoint without an interval.
    let other = start(&clock, &notifier, 0);
    history(&other, 10);
    assert!(checkpoint_indices(&other).is_empty());
}

/// A restore to every position gives the same logical state with checkpoints every record, every
/// third record, and none; it drops the checkpoints after the prefix and keeps the others.
#[test]
fn restore_to_every_position_with_and_without_checkpoints() {
    const RECORDS: u64 = 12;
    for prefix in 0..=RECORDS {
        let mut snapshots = Vec::new();
        for interval in [0, 1, 3] {
            let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
            let engine = start(&clock, &notifier, interval);
            history(&engine, RECORDS);
            engine.restore(prefix).unwrap();
            engine.verify().unwrap();
            assert!(
                checkpoint_indices(&engine).iter().all(|c| *c <= prefix),
                "interval {interval}, prefix {prefix}"
            );
            if interval == 1 {
                assert_eq!(checkpoint_indices(&engine), (1..=prefix).collect::<Vec<_>>());
            }
            // The journal continues from the restored state.
            history(&engine, 4);
            engine.verify().unwrap();
            snapshots.push(engine.snapshot().unwrap());
        }
        assert_eq!(snapshots[0], snapshots[1], "prefix {prefix}: every record vs none");
        assert_eq!(snapshots[0], snapshots[2], "prefix {prefix}: every third vs none");
    }
}

/// E-02: a checkpoint stored at another index than the one it was written for (here the one at 4
/// copied over the one at 8) is found by `verify`, and refused by every reader: a restore to 8 and
/// the state at 8 answer `Corrupt` and change nothing. Before checkpoints carried their index, a
/// restore installed the state at 4 as the state at 8.
#[test]
fn a_misplaced_checkpoint_is_found_and_refused_by_restore() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&clock, &notifier, 4);
    history(&engine, 9);
    let at4 = engine.store().read(|tx| tx.checkpoint_at_or_before(4)).unwrap().unwrap();
    assert_eq!(at4.index, 4);
    engine
        .store()
        .write(|tx| tx.put_checkpoint(&CheckpointRow { index: 8, state: at4.state.clone() }))
        .unwrap();
    assert!(matches!(engine.verify(), Err(EngineError::VerifyFailed(m)) if m.contains("checkpoint at 8")));
    refused_unchanged(&engine, 8);
}

/// E-02: a checkpoint whose bytes were damaged (one byte of its state flipped) is refused the same
/// way, wherever the byte is.
#[test]
fn a_damaged_checkpoint_is_found_and_refused_by_restore() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&clock, &notifier, 4);
    history(&engine, 9);
    let at8 = engine.store().read(|tx| tx.checkpoint_at_or_before(8)).unwrap().unwrap();
    assert_eq!(at8.index, 8);
    for at in [0, at8.state.len() / 3, at8.state.len() / 2, at8.state.len() - 1] {
        let mut state = at8.state.clone();
        state[at] ^= 0x40;
        engine
            .store()
            .write(|tx| tx.put_checkpoint(&CheckpointRow { index: 8, state: state.clone() }))
            .unwrap();
        assert!(engine.verify().is_err(), "byte {at}");
        refused_unchanged(&engine, 8);
    }
    // Put back, everything reads again.
    engine.store().write(|tx| tx.put_checkpoint(&at8)).unwrap();
    engine.verify().unwrap();
    engine.restore(8).unwrap();
}

/// A restore to `prefix` and the state at `prefix` answer `Corrupt`; the generation, the journal and
/// the materialized state are those before.
fn refused_unchanged(engine: &TestEngine<'_>, prefix: u64) {
    let before = engine.snapshot().unwrap();
    assert!(matches!(engine.restore(prefix), Err(EngineError::Corrupt(_))));
    assert!(matches!(engine.state_at(prefix), Err(EngineError::Corrupt(_))));
    assert_eq!(engine.snapshot().unwrap(), before, "a refused restore changed nothing");
}

/// A checkpoint whose state is right but whose declared contexts are not is found by `verify`.
/// Two histories that differ only in which executor made the last, empty, commit have the same
/// executors and channels and different `decl`s.
#[test]
fn a_checkpoint_with_wrong_declarations_is_found() {
    fn run<'a>(
        clock: &'a ManualClock,
        notifier: &'a RecordingNotifier,
        last: u64,
    ) -> (TestEngine<'a>, Vec<u8>) {
        let engine = start(clock, notifier, 0);
        history(&engine, 3); // records 1–3; the last is not empty
        let cre = Identity::Gen(last);
        let a = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(cre),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        engine
            .commit(&CommitRequest {
                executor: cre,
                worker: "w".into(),
                x: a.x,
                n: 0,
                steps: vec![],
                inputs: vec![],
            })
            .unwrap();
        engine.checkpoint().unwrap();
        let c = engine.store().read(|tx| tx.checkpoint_at_or_before(4)).unwrap().unwrap();
        assert_eq!(c.index, 4);
        (engine, c.state)
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let (engine, _) = run(&clock, &notifier, 0);
    let (other, theirs) = run(&clock, &notifier, 1);
    let (a, b) = (engine.snapshot().unwrap(), other.snapshot().unwrap());
    assert_eq!((&a.executors, &a.channels), (&b.executors, &b.channels), "same state");
    engine.verify().unwrap();
    engine.store().write(|tx| tx.put_checkpoint(&CheckpointRow { index: 4, state: theirs.clone() })).unwrap();
    assert!(matches!(engine.verify(), Err(EngineError::VerifyFailed(m)) if m.contains("checkpoint at 4")));
}

/// A checkpoint beyond the journal is found by `verify`.
#[test]
fn a_checkpoint_beyond_the_journal_is_found() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&clock, &notifier, 0);
    history(&engine, 3);
    engine.store().write(|tx| tx.put_checkpoint(&CheckpointRow { index: 7, state: vec![0x80] })).unwrap();
    assert!(matches!(engine.verify(), Err(EngineError::VerifyFailed(m)) if m.contains("checkpoint at 7")));
}

/// The state at every prefix (`Engine::state_at`) is the one a restore to that prefix produces,
/// with checkpoints every record, every third record, and none; prefix 0 is `M0`; a prefix beyond
/// the journal is `BadPrefix`. Nothing is written: the snapshot and the checkpoints are unchanged.
#[test]
fn the_state_at_every_prefix_is_what_restore_produces() {
    const RECORDS: u64 = 12;
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let fresh = start(&clock, &notifier, 0).snapshot().unwrap();
    for interval in [0, 1, 3] {
        let engine = start(&clock, &notifier, interval);
        history(&engine, RECORDS);
        let (before, checkpoints) = (engine.snapshot().unwrap(), checkpoint_indices(&engine));
        for prefix in 0..=RECORDS {
            let state = engine.state_at(prefix).unwrap();
            assert_eq!((state.generation, state.journal_length, state.prefix), (0, RECORDS, prefix));
            let restored = start(&clock, &notifier, interval);
            history(&restored, RECORDS);
            restored.restore(prefix).unwrap();
            let expected = restored.snapshot().unwrap();
            assert_eq!(
                (&state.executors, &state.channels),
                (&expected.executors, &expected.channels),
                "interval {interval}, prefix {prefix}"
            );
            if prefix == 0 {
                assert_eq!((&state.executors, &state.channels), (&fresh.executors, &fresh.channels));
            }
            if prefix == RECORDS {
                assert_eq!((&state.executors, &state.channels), (&before.executors, &before.channels));
            }
        }
        assert_eq!(engine.state_at(RECORDS + 1), Err(EngineError::BadPrefix));
        assert_eq!(engine.state_at(u64::MAX), Err(EngineError::BadPrefix));
        assert_eq!(engine.snapshot().unwrap(), before, "interval {interval}: nothing written");
        assert_eq!(checkpoint_indices(&engine), checkpoints);
        engine.verify().unwrap();
    }
}

/// A Store that fails one chosen write transaction (by its index among all writes) with a chosen
/// fault, without running it.
struct Failing {
    inner: SqliteStore,
    writes: AtomicU64,
    plan: Mutex<Option<(u64, TxError<()>)>>,
}

impl Store for Failing {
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
        f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let k = self.writes.fetch_add(1, Ordering::SeqCst);
        let mut plan = self.plan.lock().unwrap();
        if plan.as_ref().is_some_and(|(at, _)| *at == k) {
            return match plan.take().unwrap().1 {
                TxError::Unavailable(m) => Err(TxError::Unavailable(m)),
                TxError::Indeterminate(m) => Err(TxError::Indeterminate(m)),
                TxError::Corrupt(m) => Err(TxError::Corrupt(m)),
                TxError::Aborted(()) => unreachable!(),
            };
        }
        drop(plan);
        self.inner.write(f)
    }
}

/// A checkpoint that fails for want of the store is counted, and written after a later commit. A
/// `Corrupt` failure is reported to whoever writes checkpoints (`Corrupt` stops the Engine,
/// store.md §3). The commit that made it due was answered before, and stays applied.
#[test]
fn a_failed_checkpoint_is_counted_and_corrupt_is_reported() {
    let clock = ManualClock::new(0);
    let notifier = RecordingNotifier::default();
    let inner = SqliteStore::memory().unwrap();
    TestEngine::init(&inner, &Fifo, &&clock, &m0()).unwrap();
    let store = Failing { inner, writes: AtomicU64::new(0), plan: Mutex::new(None) };
    let config = EngineConfig { checkpoint_interval_records: 1, ..EngineConfig::default() };
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config).unwrap();
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    // A commit by gen:0, with `fault` injected into the transaction after the commit's: the
    // checkpoint it makes due.
    let commit = |fault: Option<TxError<()>>| {
        let cre = Identity::Gen(0);
        let a = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(cre),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        let v = p(&["m"]);
        let d = a.view.data.clone();
        let steps = vec![
            LocalStep::Comp { data: d.checked_add(&v).unwrap() },
            LocalStep::Write { p: e(Sign::Plus), d0: d, v },
        ];
        let next = engine.store().writes.load(Ordering::SeqCst);
        *engine.store().plan.lock().unwrap() = fault.map(|f| (next + 1, f));
        let result = engine.commit(&CommitRequest {
            executor: cre,
            worker: "w".into(),
            x: a.x,
            n: 0,
            steps,
            inputs: vec![],
        });
        let checkpoint = engine.checkpoint_if_due();
        assert!(engine.store().plan.lock().unwrap().is_none(), "the fault was injected");
        engine
            .release(&ReleaseRequest { executor: cre, worker: "w".into(), x: a.x, retry_after_ms: None })
            .unwrap();
        (result.unwrap(), checkpoint)
    };

    commit(None).1.unwrap();
    assert_eq!(checkpoints(&engine), [1]);
    let (r, failed) = commit(Some(TxError::Unavailable("injected".into())));
    assert!(matches!(failed, Err(EngineError::StoreUnavailable(_))), "{failed:?}");
    assert_eq!((r.record, engine.checkpoint_failures()), (2, 1));
    let (r, failed) = commit(Some(TxError::Indeterminate("injected".into())));
    assert!(matches!(failed, Err(EngineError::OutcomeUnknown(_))), "{failed:?}");
    assert_eq!((r.record, engine.checkpoint_failures()), (3, 2));
    assert_eq!(checkpoints(&engine), [1]);
    commit(None).1.unwrap();
    assert_eq!(checkpoints(&engine), [1, 4], "written again after a later commit");
    assert_eq!(engine.checkpoint_failures(), 0);
    match commit(Some(TxError::Corrupt("injected".into()))) {
        (r, Err(EngineError::Corrupt(m))) => assert_eq!((r.record, m.as_str()), (5, "injected")),
        other => panic!("{other:?}"),
    }
    assert_eq!(engine.snapshot().unwrap().journal.len(), 5, "the commit stays applied");
    engine.verify().unwrap();
}

fn checkpoints<S: Store>(engine: &Engine<S, &ManualClock, &RecordingNotifier, Fifo>) -> Vec<u64> {
    let mut found = Vec::new();
    let mut below = u64::MAX;
    while let Some(c) = engine.store().read(|tx| tx.checkpoint_at_or_before(below)).unwrap() {
        found.push(c.index);
        if c.index == 0 {
            break;
        }
        below = c.index - 1;
    }
    found.reverse();
    found
}

/// Replay and verification read the journal in batches (history-lifecycle.md §2): across batch
/// boundaries, a restore gives the state a checkpointed restore gives, and a missing record in a
/// later batch is still a gap.
#[test]
fn replay_across_record_batches_is_the_whole_replay() {
    let batch = entelia_engine::engine::RECORD_BATCH;
    let records = 2 * batch + 40;
    for prefix in [batch - 1, batch, batch + 1, 2 * batch, records] {
        let mut snapshots = Vec::new();
        for interval in [0, 7] {
            let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
            let engine = start(&clock, &notifier, interval);
            history(&engine, records);
            engine.verify().unwrap();
            engine.restore(prefix).unwrap();
            engine.verify().unwrap();
            snapshots.push(engine.snapshot().unwrap());
        }
        assert_eq!(snapshots[0], snapshots[1], "prefix {prefix}");
    }
    // a record missing from the second batch: a gap, never a shorter history
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("j.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    {
        let store = SqliteStore::create(&path).unwrap();
        TestEngine::init(&store, &Fifo, &&clock, &m0()).unwrap();
        let engine = Engine::open_with(store, &clock, &notifier, Fifo, EngineConfig::default()).unwrap();
        history(&engine, records);
    }
    rusqlite::Connection::open(&path)
        .unwrap()
        .execute("DELETE FROM record WHERE idx = ?1", [i64::try_from(batch + 3).unwrap()])
        .unwrap();
    let engine = Engine::open_with(
        SqliteStore::open(&path).unwrap(),
        &clock,
        &notifier,
        Fifo,
        EngineConfig::default(),
    );
    let gap = match engine {
        Err(e) => format!("{e:?}"),
        Ok(engine) => format!("{:?}", engine.restore(records)),
    };
    assert!(gap.contains("gaps"), "{gap}");
}

/// A store that, before its next write transaction, truncates the journal and starts a new
/// generation, as a restore between a checkpoint's read and its install would.
struct Restoring {
    inner: SqliteStore,
    to: Mutex<Option<u64>>,
}

impl Store for Restoring {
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
        f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        if let Some(to) = self.to.lock().unwrap().take() {
            self.inner
                .write(|tx| {
                    let mut meta = tx.meta()?.expect("initialized");
                    tx.truncate_records(to)?;
                    tx.delete_checkpoints_after(to)?;
                    meta.journal_length = to;
                    meta.generation += 1;
                    tx.put_meta(&meta)?;
                    Ok::<_, StoreFault>(())
                })
                .unwrap();
        }
        self.inner.write(f)
    }
}

/// History-lifecycle.md §3: a checkpoint is read and encoded outside any write transaction, and
/// installed only if the journal it was read from is still there. A restore in between leaves no
/// checkpoint of a history that no longer exists; without one, the checkpoint is installed.
#[test]
fn a_checkpoint_read_before_a_restore_is_never_installed() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let inner = SqliteStore::memory().unwrap();
    TestEngine::init(&inner, &Fifo, &&clock, &m0()).unwrap();
    let store = Restoring { inner, to: Mutex::new(None) };
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, EngineConfig::default()).unwrap();
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    for round in 0..6u64 {
        let cre = Identity::Gen(0);
        let a = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(cre),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        let v = p(&[&format!("m{round}")]);
        let d = a.view.data.clone();
        let steps = vec![
            LocalStep::Comp { data: d.checked_add(&v).unwrap() },
            LocalStep::Write { p: e(Sign::Plus), d0: d, v },
        ];
        engine
            .commit(&CommitRequest { executor: cre, worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
            .unwrap();
        engine.checkpoint_if_due().unwrap();
        engine
            .release(&ReleaseRequest { executor: cre, worker: "w".into(), x: a.x, retry_after_ms: None })
            .unwrap();
    }
    *engine.store().to.lock().unwrap() = Some(3);
    engine.checkpoint().unwrap();
    assert!(checkpoints(&engine).is_empty(), "the checkpoint at 6 was read from a history restored to 3");
    engine.checkpoint().unwrap();
    assert_eq!(checkpoints(&engine), [3]);
}

/// A store whose reads stop at their end, inside the transaction, in the thread named `held`:
/// [`Holding::held`] tells when, and the test's permit lets it go on.
struct Holding {
    inner: SqliteStore,
    held: Barrier,
    go: Barrier,
}

impl Store for Holding {
    type Read<'a> = SqliteTx<'a>;
    type Write<'a> = SqliteTx<'a>;

    fn read<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        self.inner.read(|tx| {
            let read = f(tx);
            if std::thread::current().name() == Some("held") {
                self.held.wait();
                self.go.wait();
            }
            read
        })
    }

    fn write<T, E: From<StoreFault>>(
        &self,
        f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        self.inner.write(f)
    }
}

fn round<S: Store>(engine: &Engine<S, &ManualClock, &RecordingNotifier, Fifo>) -> Result<u64, EngineError> {
    let worker = || "w".to_owned();
    let cre = Identity::Gen(0);
    let a = engine
        .acquire(&AcquireRequest { classes: None, worker: worker(), executor: Some(cre), lease_ms: None })?
        .unwrap();
    let steps = vec![LocalStep::Comp { data: a.view.data }];
    let commit = CommitRequest { executor: cre, worker: worker(), x: a.x, n: 0, steps, inputs: vec![] };
    let record = engine.commit(&commit)?.record;
    engine.release(&ReleaseRequest { executor: cre, worker: worker(), x: a.x, retry_after_ms: None })?;
    Ok(record)
}

/// No commit waits for a checkpoint: while one is held in the middle of its reads, commits go on
/// being applied and answered; each says that one is due. Let go, it is installed where it was
/// read, and the next, for all those notices, at the journal's end.
#[test]
fn a_checkpoint_held_back_delays_no_commit() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let dir = tempfile::tempdir().unwrap();
    let inner = SqliteStore::create(&dir.path().join("h.db")).unwrap();
    TestEngine::init(&inner, &Fifo, &&clock, &m0()).unwrap();
    let store = Holding { inner, held: Barrier::new(2), go: Barrier::new(2) };
    let config = EngineConfig { checkpoint_interval_records: 3, ..EngineConfig::default() };
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config).unwrap();
    let due = || notifier.take().iter().filter(|n| matches!(n, Notice::CheckpointDue)).count();
    for record in 1..=3 {
        assert_eq!(due(), 0);
        assert_eq!(round(&engine), Ok(record));
    }
    assert_eq!(due(), 1);
    std::thread::scope(|scope| {
        let checkpoint = || engine.checkpoint_if_due().unwrap();
        let writing =
            std::thread::Builder::new().name("held".into()).spawn_scoped(scope, checkpoint).unwrap();
        // its two reads: whether one is due, and the state
        for record in [4, 14] {
            engine.store().held.wait();
            for record in record..record + 10 {
                assert_eq!(round(&engine), Ok(record));
            }
            assert_eq!(due(), 10);
            assert!(checkpoints(&engine).is_empty());
            engine.store().go.wait();
        }
        writing.join().unwrap();
    });
    assert_eq!(checkpoints(&engine), [13], "as read, before the last ten");
    engine.checkpoint_if_due().unwrap();
    engine.checkpoint_if_due().unwrap();
    assert_eq!(checkpoints(&engine), [13, 23]);
    assert_eq!(round(&engine), Ok(24));
    assert_eq!(due(), 0);
    engine.verify().unwrap();
}

/// Commits, revokes, restores, forgets and checkpoints at once: whatever came between a checkpoint's
/// read and its install, every checkpoint left is the replay at its index, none is beyond the
/// journal or below the horizon (`verify`), and nothing failed. The commits go on until each of the
/// others has come often enough among them, however fast the store is.
#[test]
fn checkpoints_among_restores_forgets_and_revokes() {
    const COMMITS: u64 = 600;
    const EACH: u64 = 10;
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let dir = tempfile::tempdir().unwrap();
    let store = SqliteStore::create(&dir.path().join("c.db")).unwrap();
    TestEngine::init(&store, &Fifo, &&clock, &m0()).unwrap();
    let config = EngineConfig { checkpoint_interval_records: 2, ..EngineConfig::default() };
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config).unwrap();
    let done = AtomicBool::new(false);
    let (written, applied) = (AtomicU64::new(0), AtomicU64::new(0));
    let running = || !done.load(Ordering::SeqCst);
    let (restored, forgot) = (AtomicU64::new(0), AtomicU64::new(0));
    let count = |n: &AtomicU64| n.load(Ordering::SeqCst);
    let enough = || [&applied, &restored, &forgot, &written].iter().all(|n| count(n) > EACH);
    let start = std::time::Instant::now();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for turn in 0u64.. {
                if turn >= COMMITS && (enough() || start.elapsed().as_secs() > 60) {
                    break;
                }
                match round(&engine) {
                    Ok(_) => drop(applied.fetch_add(1, Ordering::SeqCst)),
                    Err(EngineError::StaleRight) => {}
                    Err(e) => panic!("{e:?}"),
                }
            }
            done.store(true, Ordering::SeqCst);
        });
        for _ in 0..2 {
            scope.spawn(|| {
                let mut last = None;
                while running() {
                    engine.checkpoint_if_due().unwrap();
                    let now = engine.store().read(|tx| tx.last_checkpoint()).unwrap();
                    written.fetch_add(u64::from(now != last), Ordering::SeqCst);
                    last = now;
                }
            });
        }
        scope.spawn(|| {
            while running() {
                engine.revoke(&Identity::Gen(0)).unwrap();
                std::thread::sleep(std::time::Duration::from_millis(7));
            }
        });
        // a forget, two restores, and again; each waits for the journal to be long enough, however slow the disk
        let mut turn = 0u64;
        while running() {
            let (generation, length) = engine.position().unwrap();
            let horizon = engine.store().read(|tx| tx.meta()).unwrap().unwrap().horizon;
            if turn % 3 == 0 {
                if length > horizon + 6 {
                    // a restore of this thread only: the generation holds, the length may have grown
                    engine.forget(length - 5, generation).unwrap();
                    forgot.fetch_add(1, Ordering::SeqCst);
                    turn += 1;
                }
            } else if length > horizon + 2 {
                engine.restore(length - 2).unwrap();
                restored.fetch_add(1, Ordering::SeqCst);
                turn += 1;
            }
            std::thread::sleep(std::time::Duration::from_millis(4));
        }
    });
    engine.verify().unwrap();
    let counts = [&applied, &restored, &forgot, &written].map(count);
    eprintln!("applied, restored, forgot, checkpoints seen: {counts:?}");
    assert!(counts.iter().all(|n| *n > EACH), "{counts:?}");
    assert_eq!(engine.checkpoint_failures(), 0);
}
