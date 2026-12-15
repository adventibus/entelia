//! Group commit (`store-sqlite.md` §3.1) under concurrent Workers, on a file store: transactions
//! of many threads share `COMMIT`s, and still each one is applied once or not at all, refused ones
//! leave nothing, and a commit's answer is given only once the commit is visible to every
//! transaction that starts after it (its outcome reads `applied` at once, from any connection).

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, InitialConfig, Outcome, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::{ChannelName, Endpoint, Identity, LocalStep, Payload, Sign};
use entelia_store_sqlite::SqliteStore;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const WORKERS: u64 = 12;
const ROUNDS: u64 = 60;

fn p(key: &str) -> Payload {
    Payload::single(key.as_bytes().to_vec())
}

/// One activation of `gen:k` by its own Worker: a refused commit (illegal or stale) now and
/// then, then a legal one, whose outcome is read at once, then release. Returns the number of
/// commits applied (0 or 1).
fn round(engine: &TestEngine<'_>, k: u64, i: u64) -> u64 {
    let worker = format!("w{k}");
    let a = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: worker.clone(),
            executor: Some(Identity::Gen(k)),
            lease_ms: None,
        })
        .unwrap()
        .expect("named");
    let request = |n, steps| CommitRequest {
        executor: a.executor,
        worker: worker.clone(),
        x: a.x,
        n,
        steps,
        inputs: vec![],
    };
    let data = a.view.data.checked_add(&p(&format!("{k}:{i}"))).unwrap();
    match i % 4 {
        // A write to a channel that does not exist: illegal, refused, nothing written.
        1 => {
            let e = Endpoint::new(ChannelName::Init(99), Sign::Plus);
            let steps = vec![LocalStep::Write { p: e, d0: a.view.data.clone(), v: p("x") }];
            let refused = engine.commit(&request(a.n, steps));
            assert!(matches!(refused, Err(EngineError::IllegalStep(_))), "{refused:?}");
        }
        // A stale number.
        2 => {
            let refused = engine.commit(&request(a.n + 1, vec![LocalStep::Comp { data: data.clone() }]));
            assert!(matches!(refused, Err(EngineError::StaleRight)), "{refused:?}");
        }
        _ => {}
    }
    let done = engine.commit(&request(a.n, vec![LocalStep::Comp { data }])).unwrap();
    // Answered only after the batch's COMMIT: a read started now sees it.
    assert!(
        matches!(engine.outcome(a.x, a.n).unwrap(), Outcome::Applied { record, .. } if record == done.record),
        "commit {k}:{i}"
    );
    engine.release(&ReleaseRequest { executor: a.executor, worker, x: a.x, retry_after_ms: None }).unwrap();
    1
}

#[test]
fn concurrent_commits_share_commits_and_each_applies_once() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::create(&path).unwrap();
    let m0 = InitialConfig {
        executors: (0..WORKERS).map(|k| (k, p(&format!("e{k}")))).collect(),
        channels: vec![],
        exposure: vec![],
    };
    TestEngine::init(&store, &Fifo, &&clock, &m0).unwrap();
    let engine = Engine::open(store, &clock, &notifier, Fifo).unwrap();

    let applied = AtomicU64::new(0);
    let done = AtomicBool::new(false);
    std::thread::scope(|scope| {
        // A reader: the journal never shrinks, and never shows a record twice.
        scope.spawn(|| {
            let mut last = 0;
            while !done.load(Ordering::SeqCst) {
                let length = engine.position().unwrap().1;
                assert!(length >= last, "the journal went from {last} to {length}");
                last = length;
            }
        });
        let workers: Vec<_> = (0..WORKERS)
            .map(|k| {
                let (engine, applied) = (&engine, &applied);
                scope.spawn(move || {
                    for i in 0..ROUNDS {
                        applied.fetch_add(round(engine, k, i), Ordering::SeqCst);
                    }
                })
            })
            .collect();
        for worker in workers {
            worker.join().unwrap();
        }
        done.store(true, Ordering::SeqCst);
    });

    let applied = applied.load(Ordering::SeqCst);
    assert_eq!(applied, WORKERS * ROUNDS);
    assert_eq!(engine.position().unwrap().1, applied, "one record per applied commit, none else");
    engine.verify().unwrap();
    let (transactions, commits) = engine.store().group_commits();
    eprintln!("{transactions} write transactions in {commits} COMMITs");
    assert!(transactions > commits, "concurrent transactions shared no COMMIT");
    // Reopened, the same history.
    drop(engine);
    let engine = Engine::open(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo).unwrap();
    assert_eq!(engine.position().unwrap().1, applied);
    engine.verify().unwrap();
}
