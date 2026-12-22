//! Type-aware acquire (engine.md §7.1): offer classes derived by a configured classifier, kept
//! with every data write, recomputed when the Engine opens a store classified otherwise, and
//! filled in for a store upgraded from schema version 1.

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialConfig, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::store::{ReadTx, Store};
use entelia_engine::{ChannelName, Cre, Identity, LocalStep, Payload, Sign};
use entelia_store_sqlite::SqliteStore;

/// A test classifier: the class of data holding one message once is that message, as text.
const TEXT: Classifier = Classifier {
    id: "text",
    classify: |data| {
        let mut items = data.iter();
        match (items.next(), items.next()) {
            (Some((m, 1)), None) => String::from_utf8(m.clone()).ok(),
            _ => None,
        }
    },
};

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn m0(classes: &[&str]) -> InitialConfig {
    InitialConfig {
        executors: classes
            .iter()
            .enumerate()
            .map(|(k, c)| (k as u64, Payload::single(c.as_bytes())))
            .collect(),
        channels: vec![],
        exposure: vec![],
    }
}

fn config(classifier: Classifier) -> EngineConfig {
    EngineConfig { classifier, ..EngineConfig::default() }
}

fn acquire(executor: Option<Cre>, classes: Option<&[&str]>) -> AcquireRequest {
    AcquireRequest {
        worker: "w".into(),
        executor,
        lease_ms: None,
        classes: classes.map(|cs| cs.iter().map(|c| (*c).into()).collect()),
    }
}

fn class_of(store: &SqliteStore, cre: Cre) -> Option<String> {
    store.read(|tx| tx.executor(&cre)).unwrap().unwrap().class
}

#[test]
fn a_filtered_acquire_offers_only_executors_of_its_classes() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["agent", "tool", "agent"]))
        .unwrap();
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config(TEXT)).unwrap();

    let got = |classes: &[&str]| engine.acquire(&acquire(None, Some(classes))).unwrap().map(|a| a.executor);
    assert_eq!(got(&["tool"]), Some(g(1)));
    assert_eq!(got(&["tool"]), None, "the only tool holds a right");
    assert_eq!(got(&["agent", "x"]), Some(g(0)));
    assert_eq!(got(&["agent"]), Some(g(2)));
    assert_eq!(got(&["model"]), None, "no executor of that class");
    // Without classes every executable executor is a candidate; a named acquire ignores classes.
    let a = engine.acquire(&acquire(Some(g(0)), Some(&["model"])));
    assert!(matches!(a, Err(entelia_engine::engine::EngineError::RightHeld)), "{a:?}");
}

#[test]
fn every_data_write_classifies_again() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["agent"])).unwrap();
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config(TEXT)).unwrap();
    let a = engine.acquire(&acquire(None, Some(&["agent"]))).unwrap().unwrap();
    let steps = vec![
        // the child's data is part of the parent's
        LocalStep::Comp {
            data: Payload::from_pairs([(b"agent2".to_vec(), 1), (b"child".to_vec(), 1)]).unwrap(),
        },
        LocalStep::Spawn {
            v: Payload::single(b"child".to_vec()),
            e: ChannelName::Init(9),
            sigma: Sign::Plus,
        },
        LocalStep::Comp { data: Payload::single(b"agent2".to_vec()) }, // the parent keeps its data (Rule 5.4)
    ];
    engine
        .commit(&CommitRequest { executor: g(0), worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
        .unwrap();
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: a.x, retry_after_ms: None })
        .unwrap();
    assert_eq!(class_of(engine.store(), g(0)), Some("agent2".into()));
    let child = engine.acquire(&acquire(None, Some(&["child"]))).unwrap().map(|a| a.executor);
    assert!(
        matches!(child, Some(Identity::At { .. })),
        "the spawned child is offered by its class: {child:?}"
    );
}

#[test]
fn opening_with_another_classifier_reclassifies() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::create(&path).unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["agent", "tool"])).unwrap();
    drop(store);

    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, config(TEXT)).unwrap();
    assert_eq!(class_of(engine.store(), g(1)), Some("tool".into()));
    assert_eq!(engine.store().read(|tx| tx.meta()).unwrap().unwrap().classifier, "text");
    drop(engine);

    let engine = Engine::open_with(
        SqliteStore::open(&path).unwrap(),
        &clock,
        &notifier,
        Fifo,
        config(Classifier::NONE),
    )
    .unwrap();
    assert_eq!(class_of(engine.store(), g(1)), None);
    assert_eq!(engine.acquire(&acquire(None, Some(&["tool"]))).unwrap(), None);
    assert_eq!(engine.acquire(&acquire(None, None)).unwrap().map(|a| a.executor), Some(g(0)));
}

#[test]
fn a_version_1_store_is_upgraded_and_classified() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::create(&path).unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["agent", "tool"])).unwrap();
    drop(store);
    // The schema of version 1: no classifier, no class, no class index.
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute_batch(include_str!("fixtures/to-version-8.sql")).unwrap();
    raw.execute_batch(
        "ALTER TABLE record DROP COLUMN digest; ALTER TABLE meta DROP COLUMN digest; ALTER TABLE receipt DROP COLUMN digest; ALTER TABLE input DROP COLUMN digest; ALTER TABLE output DROP COLUMN digest; DROP INDEX input_offer; ALTER TABLE input DROP COLUMN fence; DROP INDEX input_taken; DROP INDEX receipt_idx; ALTER TABLE output DROP COLUMN acked; ALTER TABLE meta DROP COLUMN horizon; ALTER TABLE meta DROP COLUMN base_digest; ALTER TABLE meta DROP COLUMN x_floor; ALTER TABLE meta DROP COLUMN input_floor; 
         DROP TABLE segment;
         DROP TABLE chunk;
         ALTER TABLE record DROP COLUMN steps_form;
         DROP INDEX executor_offer_class;
         ALTER TABLE executor DROP COLUMN class;
         ALTER TABLE meta DROP COLUMN classifier;
         PRAGMA user_version = 1;",
    )
    .unwrap();
    drop(raw);

    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, config(TEXT)).unwrap();
    assert_eq!(engine.acquire(&acquire(None, Some(&["tool"]))).unwrap().map(|a| a.executor), Some(g(1)));
    drop(engine);
    let raw = rusqlite::Connection::open(&path).unwrap();
    let version: i64 = raw.query_row("PRAGMA user_version", [], |row| row.get(0)).unwrap();
    assert_eq!(version, 9);
    // The copy taken before the upgrade is still version 1, and a version-1 build could open it.
    let copies: Vec<_> = std::fs::read_dir(dir.path())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().contains("state.db.v1-"))
        .collect();
    assert_eq!(copies.len(), 1, "{copies:?}");
    let old = rusqlite::Connection::open(&copies[0]).unwrap();
    let version: i64 = old.query_row("PRAGMA user_version", [], |row| row.get(0)).unwrap();
    assert_eq!(version, 1);
}

#[test]
fn a_restore_classifies_the_restored_executors() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["agent"])).unwrap();
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config(TEXT)).unwrap();
    let a = engine.acquire(&acquire(None, Some(&["agent"]))).unwrap().unwrap();
    let steps = vec![LocalStep::Comp { data: Payload::single(b"agent2".to_vec()) }];
    engine
        .commit(&CommitRequest { executor: g(0), worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
        .unwrap();
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: a.x, retry_after_ms: None })
        .unwrap();
    assert_eq!(class_of(engine.store(), g(0)), Some("agent2".into()));
    engine.checkpoint().unwrap();
    let a = engine.acquire(&acquire(None, Some(&["agent2"]))).unwrap().unwrap();
    let steps = vec![LocalStep::Comp { data: Payload::single(b"agent3".to_vec()) }];
    engine
        .commit(&CommitRequest { executor: g(0), worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
        .unwrap();
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: a.x, retry_after_ms: None })
        .unwrap();

    engine.restore(1).unwrap(); // from the checkpoint at record 1
    assert_eq!(class_of(engine.store(), g(0)), Some("agent2".into()));
    assert_eq!(engine.acquire(&acquire(None, Some(&["agent3"]))).unwrap(), None);

    engine.restore(0).unwrap(); // back to M0: the executor's data, and so its class, as there
    assert_eq!(class_of(engine.store(), g(0)), Some("agent".into()));
    assert_eq!(engine.acquire(&acquire(None, Some(&["agent2"]))).unwrap(), None);
    assert_eq!(engine.acquire(&acquire(None, Some(&["agent"]))).unwrap().map(|a| a.executor), Some(g(0)));
}

#[test]
fn a_scoped_credential_is_checked_on_the_executor_as_it_is_at_the_acquire() {
    // engine.md §18: the scope is checked in the acquire's own transaction, on the executor's class then. A program
    // may change its data, and so its class, after any earlier look (the server's quick check of a named acquire).
    use entelia_engine::engine::EngineError;
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["a", "a"])).unwrap();
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config(TEXT)).unwrap();
    engine.add_credential("tools", &[7; 32], Some(&["a".to_string()])).unwrap();
    engine.add_credential("all", &[8; 32], None).unwrap();
    // gen:0 was of class a; its program makes it b
    let a = engine.acquire(&acquire(Some(g(0)), None)).unwrap().unwrap();
    let steps = vec![LocalStep::Comp { data: Payload::single(b"b".to_vec()) }];
    engine
        .commit(&CommitRequest { executor: g(0), worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
        .unwrap();
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: a.x, retry_after_ms: None })
        .unwrap();
    let length = engine.position().unwrap().1;
    let named = |k| AcquireRequest {
        worker: "w".into(),
        executor: Some(g(k)),
        lease_ms: Some(60_000),
        classes: None,
    };
    assert_eq!(engine.acquire_as(Some("tools"), &named(0)).unwrap_err(), EngineError::OutOfScope);
    assert_eq!(engine.position().unwrap().1, length, "nothing happened");
    assert_eq!(engine.acquire_as(Some("tools"), &named(1)).unwrap().map(|a| a.executor), Some(g(1)));
    // a credential without classes, and the unrestricted token, acquire any class
    assert_eq!(engine.acquire_as(Some("all"), &named(0)).unwrap().map(|a| a.executor), Some(g(0)));
}

#[test]
fn a_scoped_credential_is_offered_only_its_classes() {
    // engine.md §18: an offered acquire under a credential with classes chooses only among them, whatever the
    // request asks: none asked is all of them, others asked are narrowed to them, and none left offers nothing.
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Fifo, &&clock, &m0(&["b", "a", "b"])).unwrap();
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, config(TEXT)).unwrap();
    engine.add_credential("tools", &[7; 32], Some(&["a".to_string()])).unwrap();
    let offered = |classes: Option<&[&str]>| {
        engine.acquire_as(Some("tools"), &acquire(None, classes)).unwrap().map(|a| a.executor)
    };
    assert_eq!(offered(Some(&["b"])), None, "b is outside its classes");
    assert_eq!(offered(None), Some(g(1)), "none asked: its own classes");
    assert_eq!(offered(Some(&["b", "a"])), None, "the only a holds a right; b is never offered to it");
    assert_eq!(engine.acquire(&acquire(None, None)).unwrap().map(|a| a.executor), Some(g(0)));
}
