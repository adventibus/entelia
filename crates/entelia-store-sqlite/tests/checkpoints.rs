//! Checkpoints (engine.md §9): written at the configured interval, used by restore, checked by
//! `verify`; a restore to every position gives the same state with and without them.

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialChannel, InitialConfig,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{CheckpointRow, ReadTx, Store, WriteTx};
use entelia_engine::{ChannelName, Endpoint, Identity, LocalStep, Payload, Sign};
use entelia_store_sqlite::SqliteStore;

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
    Engine::open_with(store, clock, notifier, Fifo, EngineConfig { checkpoint_interval_records: interval })
        .unwrap()
}

/// `records` commits alternating between the two executors: `gen:0` writes a message, `gen:1`
/// reads what arrived and spawns a child on every third round, and every fourth commit is empty.
fn history(engine: &TestEngine<'_>, records: u64) {
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    for round in 0..records {
        let cre = Identity::Gen(round % 2);
        let a = engine
            .acquire(&AcquireRequest { worker: "w".into(), executor: Some(cre), lease_ms: None })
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

/// A checkpoint that differs from the replay is found by `verify`, and a restore starts from it
/// (so the check is what guards it).
#[test]
fn a_wrong_checkpoint_is_found_and_is_what_restore_uses() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&clock, &notifier, 4);
    history(&engine, 9);
    // The checkpoint at 8 replaced by the one at 4.
    let at4 = engine.store().read(|tx| tx.checkpoint_at_or_before(4)).unwrap().unwrap();
    assert_eq!(at4.index, 4);
    engine
        .store()
        .write(|tx| tx.put_checkpoint(&CheckpointRow { index: 8, state: at4.state.clone() }))
        .unwrap();
    assert!(matches!(engine.verify(), Err(EngineError::VerifyFailed(m)) if m.contains("checkpoint at 8")));
    // Restoring to 8 now gives the state at 4: the materialized state disagrees with the replay.
    engine.restore(8).unwrap();
    assert!(matches!(engine.verify(), Err(EngineError::VerifyFailed(_))));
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
