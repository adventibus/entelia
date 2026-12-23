//! The upgrade 7 → 8 (`store-sqlite.md` §4.1, §4.7), which the upgrade 8 → 9 follows (`upgrade_9.rs`).
//! A version-7 store is this build's store taken back to version 8, with its digest columns dropped
//! and `user_version = 7` (version 8 adds only those columns). Opened,
//! it is upgraded: every row as before, its digests the very ones this build writes, the store
//! verifying, and a copy of the version-7 store kept. A chunk that differs from its key refuses the
//! upgrade, and the store stays at version 7, unchanged. And the old build's own store:
//! `fixtures/develop-v7.db`, written by `entelia-server` built at `72f87bd` (`develop` before
//! version 8) with `fixtures/make-develop-v7.sh` (the counter example, 1 753 records and their
//! receipts, one right held), upgraded and verified.

use std::path::{Path, PathBuf};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, OutputRequest,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 4, classifier: Classifier::NONE };

const DIGESTS: [&str; 5] = ["record", "meta", "receipt", "input", "output"];

fn noise(seed: u64, len: usize) -> Vec<u8> {
    let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..len)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s as u8
        })
        .collect()
}

/// A version-8 store with rows in every table that has a digest: records (in chunks and inline,
/// two generations), receipts, inputs (one taken), outputs (one acknowledged).
fn prepare(dir: &Path) -> PathBuf {
    let path = dir.join("state.db");
    {
        let store = SqliteStore::create(&path).unwrap();
        let m0 = InitialConfig {
            executors: vec![(0, Payload::single(b"a".to_vec())), (1, Payload::single(b"b".to_vec()))],
            channels: vec![InitialChannel {
                k: 0,
                plus: (0, Payload::default()),
                minus: (1, Payload::default()),
            }],
            exposure: vec![("u".into(), 0)],
        };
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0).unwrap();
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    let input = engine.submit_input("u", b"taken-input", None).unwrap();
    for index in 1..=6u64 {
        if index == 4 {
            engine.restore(3).unwrap();
        }
        let executor = Some(Identity::Gen(if index == 2 { 0 } else { 1 }));
        let request = AcquireRequest { classes: None, worker: "h".into(), executor, lease_ms: None };
        let a = engine.acquire(&request).unwrap().unwrap();
        let data = if index % 2 == 1 { noise(index, 30_000) } else { format!("small-{index}").into_bytes() };
        let steps = vec![LocalStep::Comp { data: Payload::single(data) }];
        let inputs = if index == 2 { vec![input] } else { vec![] };
        let commit =
            CommitRequest { executor: a.executor, worker: "h".into(), x: a.x, n: a.n, steps, inputs };
        engine.commit(&commit).unwrap();
        engine.checkpoint_if_due().unwrap();
        engine
            .release(&ReleaseRequest {
                executor: a.executor,
                worker: "h".into(),
                x: a.x,
                retry_after_ms: None,
            })
            .unwrap();
    }
    engine.submit_input("u", b"pending-input", Some(1)).unwrap();
    let request = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let a = engine.acquire(&request).unwrap().unwrap();
    for key in ["o1", "o2"] {
        let output = OutputRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            key: key.into(),
            body: key.into(),
        };
        assert!(engine.post_output(&output).unwrap());
    }
    assert_eq!(engine.ack_outputs("u", 1).unwrap(), 1);
    engine.verify().unwrap();
    drop(engine);
    settle(&path);
    path
}

fn settle(path: &Path) {
    let c = Connection::open(path).unwrap();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
}

/// What versions 8 and 9 added to the older rows, and the tables version 9 added.
const ADDED: [&str; 3] = ["digest", "right_digest", "credential"];
const ADDED_TABLES: [&str; 3] = ["access", "worker_credential", "worker_credential_class"];

/// Every row of every table, sorted, its columns named; without what versions 8 and 9 added if
/// `digests` is false.
fn rows(path: &Path, digests: bool) -> Vec<String> {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let tables: Vec<String> = c
        .prepare("SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name")
        .unwrap()
        .query_map([], |r| r.get(0))
        .unwrap()
        .map(Result::unwrap)
        .filter(|name: &String| digests || !ADDED_TABLES.contains(&name.as_str()))
        .collect();
    let mut out = vec![];
    for table in tables {
        let mut select = c.prepare(&format!("SELECT * FROM \"{table}\"")).unwrap();
        let columns: Vec<String> = select.column_names().map(String::from).collect();
        let mut found: Vec<String> = select
            .query_map([], |r| {
                Ok(columns
                    .iter()
                    .enumerate()
                    .filter(|(_, name)| digests || !ADDED.contains(&name.as_str()))
                    .map(|(i, name)| format!("{name}={:?}", r.get_ref(i).unwrap()))
                    .collect::<Vec<_>>()
                    .join(", "))
            })
            .unwrap()
            .map(Result::unwrap)
            .collect();
        found.sort();
        out.extend(found.into_iter().map(|row| format!("{table}: {row}")));
    }
    out
}

/// Takes the store back to version 7: the digest columns dropped.
fn to_version_7(path: &Path) {
    let c = Connection::open(path).unwrap();
    c.execute_batch(include_str!("fixtures/to-version-8.sql")).unwrap();
    for table in DIGESTS {
        c.execute_batch(&format!("ALTER TABLE \"{table}\" DROP COLUMN digest;")).unwrap();
    }
    c.execute_batch("PRAGMA user_version = 7; VACUUM;").unwrap();
    drop(c);
    settle(path);
}

fn version(path: &Path) -> i64 {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    c.query_row("PRAGMA user_version", [], |r| r.get(0)).unwrap()
}

/// The copies taken before an upgrade, beside the store.
fn copies(path: &Path) -> Vec<PathBuf> {
    let dir = path.parent().unwrap();
    let mut found: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.file_name().unwrap().to_string_lossy().starts_with("state.db.v7-"))
        .collect();
    found.sort();
    found
}

#[test]
fn a_version_7_store_is_upgraded_with_the_digests_this_build_writes() {
    let dir = tempfile::tempdir().unwrap();
    let path = prepare(dir.path());
    let written = rows(&path, true);
    for table in DIGESTS {
        assert!(
            written.iter().any(|r| r.starts_with(&format!("{table}: ")) && r.contains("digest=Blob")),
            "{table}"
        );
    }
    to_version_7(&path);
    let old = rows(&path, false);
    assert_eq!(version(&path), 7);

    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    engine.verify().unwrap();
    assert!(engine.store().check_rows().unwrap() >= 10);
    drop(engine);
    assert_eq!(version(&path), 9);
    settle(&path);
    assert_eq!(rows(&path, false), old, "every row as before");
    assert_eq!(rows(&path, true), written, "every digest the one this build writes");
    let copies = copies(&path);
    assert_eq!(copies.len(), 1, "{copies:?}");
    assert_eq!((version(&copies[0]), rows(&copies[0], false)), (7, old), "the copy is the version-7 store");
}

#[test]
fn a_chunk_that_differs_from_its_key_refuses_the_upgrade_and_changes_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let path = prepare(dir.path());
    to_version_7(&path);
    let c = Connection::open(&path).unwrap();
    let changed = c
        .execute("UPDATE chunk SET bytes = CAST(x'00' || substr(bytes, 2) AS BLOB) WHERE id = (SELECT min(id) FROM chunk)", [])
        .unwrap();
    assert_eq!(changed, 1);
    drop(c);
    settle(&path);
    let before = rows(&path, true);
    let error = SqliteStore::open(&path).err().expect("the upgrade is refused").0;
    assert!(
        error.contains("upgrade to schema 8 refused") && error.contains("differs from its key"),
        "{error}"
    );
    settle(&path);
    assert_eq!(version(&path), 7);
    assert_eq!(rows(&path, true), before, "nothing changed");
}

#[test]
fn the_old_builds_version_7_store_is_upgraded_and_verifies() {
    const FIXTURE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/develop-v7.db");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    std::fs::copy(FIXTURE, &path).unwrap();
    assert_eq!(version(&path), 7);
    let old = rows(&path, false);
    // the upgrade alone (the Engine's open would classify executors with its own classifier)
    drop(SqliteStore::open(&path).unwrap());
    settle(&path);
    assert_eq!(version(&path), 9);
    assert_eq!(rows(&path, false), old, "every row as before");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    engine.verify().unwrap();
    assert_eq!(engine.position().unwrap().1, 1753);
    assert_eq!(engine.store().check_rows().unwrap(), 1753 + 1, "every receipt checked, and the held right");
}
