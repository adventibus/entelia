//! The upgrade 8 → 9 (`store-sqlite.md` §4.1, §4.8, §4.9): Worker credentials, and the integrity of
//! the rows that decide access. On the old build's own store, `fixtures/develop-v8.db`, written by
//! `entelia-server` built at `b18ac76` (`develop` before version 9); on a store of this build taken
//! back to version 8, which must upgrade to the very rows this build writes; refused, leaving the
//! store unchanged, when the old rows cannot be what the old build wrote; and opened for the first
//! time by several processes at once. Killed and faulted at each write and sync:
//! `entelia-sqlite-faults/tests/operations.rs`.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialConfig,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, Payload};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 0, classifier: Classifier::NONE };
const V7: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/develop-v7.db");
const V8: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/develop-v8.db");
/// Before the lease of the right held in `develop-v8.db` ends.
const THEN: u64 = 1_797_431_494_680 - 300_000;

fn open<'a>(path: &Path, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    Engine::open_with(SqliteStore::open(path).unwrap(), clock, notifier, Fifo, CONFIG).unwrap()
}

fn version(path: &Path) -> i64 {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    c.query_row("PRAGMA user_version", [], |r| r.get(0)).unwrap()
}

/// Every row of the tables `only` (all, if empty), its columns named, without those of `without`.
fn rows(path: &Path, without: &[&str]) -> Vec<String> {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let mut tables = c.prepare("SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name").unwrap();
    let tables: Vec<String> = tables.query_map([], |r| r.get(0)).unwrap().map(Result::unwrap).collect();
    let mut out = vec![];
    for table in tables.iter().filter(|t| !without.contains(&t.as_str())) {
        let mut select = c.prepare(&format!("SELECT * FROM \"{table}\"")).unwrap();
        let columns: Vec<String> = select.column_names().map(String::from).collect();
        let found = select.query_map([], |r| {
            let named = columns
                .iter()
                .enumerate()
                .filter(|(_, n)| !without.contains(&format!("{table}.{n}").as_str()));
            Ok(named.map(|(i, n)| format!("{n}={:?}", r.get_ref(i).unwrap())).collect::<Vec<_>>().join(", "))
        });
        let mut found: Vec<String> = found.unwrap().map(Result::unwrap).collect();
        found.sort();
        out.extend(found.into_iter().map(|row| format!("{table}: {row}")));
    }
    out
}

/// What version 9 adds.
const ADDED: [&str; 7] = [
    "access",
    "worker_credential",
    "worker_credential_class",
    "right.credential",
    "right.digest",
    "exposure.digest",
    "executor.right_digest",
];

fn settle(path: &Path) {
    let c = Connection::open(path).unwrap();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
}

/// The copies taken before an upgrade from version `old`.
fn copies(path: &Path, old: i64) -> Vec<PathBuf> {
    let start = format!("state.db.v{old}-");
    let entries = std::fs::read_dir(path.parent().unwrap()).unwrap().map(|e| e.unwrap().path());
    entries.filter(|p| p.file_name().unwrap().to_string_lossy().starts_with(&start)).collect()
}

#[test]
fn the_old_builds_version_8_store_is_upgraded_and_verifies() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    std::fs::copy(V8, &path).unwrap();
    assert_eq!(version(&path), 8);
    let old = rows(&path, &[]);
    drop(SqliteStore::open(&path).unwrap());
    settle(&path);
    assert_eq!(version(&path), 9);
    assert_eq!(rows(&path, &ADDED), old, "every row as before, its version-8 digest included");
    let copies = copies(&path, 8);
    assert_eq!(copies.len(), 1, "{copies:?}");
    assert_eq!((version(&copies[0]), rows(&copies[0], &[])), (8, old), "the copy is the version-8 store");

    let (clock, notifier) = (ManualClock::new(THEN), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    engine.verify().unwrap();
    assert_eq!(engine.store().check_rows().unwrap(), 545 + 1, "every receipt, and the held right");
    assert!(engine.credentials().unwrap().is_empty());
    // the held right is the unrestricted token's, and goes on
    let right = engine.rights().unwrap().remove(0);
    assert_eq!((right.worker.as_str(), right.credential), ("old", None));
    engine.add_credential("a", &[1; 32], None).unwrap();
    let request = CommitRequest {
        executor: right.executor,
        worker: "old".into(),
        x: right.x,
        n: right.n,
        steps: vec![],
        inputs: vec![],
    };
    assert_eq!(engine.commit_as(Some("a"), &request).unwrap_err(), EngineError::OtherCredential);
    assert_eq!(engine.commit(&request).unwrap().record, 546);
    engine.verify().unwrap();
    engine.store().check_rows().unwrap();
}

/// A store of this build with rights held and executors exposed, and no credential.
fn prepare(dir: &Path) -> PathBuf {
    let path = dir.join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let m0 = InitialConfig {
        executors: (0..4).map(|k| (k, Payload::single(format!("e{k}").into_bytes()))).collect(),
        channels: vec![],
        exposure: vec![("u".into(), 2), ("v".into(), 3)],
    };
    TestEngine::init(&SqliteStore::create(&path).unwrap(), &Fifo, &&clock, &m0).unwrap();
    let engine = open(&path, &clock, &notifier);
    for (k, lease_ms) in [(0, None), (1, Some(60_000)), (2, None)] {
        let executor = Some(Identity::Gen(k));
        let request = AcquireRequest { worker: "w".into(), executor, lease_ms, classes: None };
        let a = engine.acquire(&request).unwrap().unwrap();
        if k == 2 {
            assert!(engine.revoke(&a.executor).unwrap());
        }
    }
    drop(engine);
    settle(&path);
    path
}

fn change(path: &Path, sql: &str) {
    Connection::open(path).unwrap().execute_batch(sql).unwrap();
    settle(path);
}

const TO_VERSION_8: &str = include_str!("fixtures/to-version-8.sql");

#[test]
fn a_version_8_store_is_upgraded_to_the_rows_this_build_writes() {
    let dir = tempfile::tempdir().unwrap();
    let path = prepare(dir.path());
    let written = rows(&path, &[]);
    change(&path, TO_VERSION_8);
    assert_eq!(version(&path), 8);
    assert_ne!(rows(&path, &[]), written);
    drop(SqliteStore::open(&path).unwrap());
    settle(&path);
    assert_eq!(rows(&path, &[]), written);
}

/// Rows the old build cannot have written: the upgrade would seal damage as if it were right.
#[test]
fn a_damaged_store_refuses_the_upgrade_and_is_left_unchanged() {
    for (sql, reason) in [
        ("UPDATE meta SET next_right = next_right + 1", "the meta row differs from its digest"),
        (r#"DELETE FROM "right" WHERE cre LIKE '0:%0'"#, "executors disagree with the rights held"),
        (
            "UPDATE executor SET has_right = 0 WHERE cre LIKE '0:%1'",
            "executors disagree with the rights held",
        ),
        (r#"UPDATE "right" SET x = 1000 WHERE cre LIKE '0:%1'"#, "was never issued"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = prepare(dir.path());
        change(&path, TO_VERSION_8);
        change(&path, sql);
        let before = rows(&path, &[]);
        for _ in 0..2 {
            let error = SqliteStore::open(&path).err().expect(sql).0;
            assert!(
                error.contains("upgrade to schema 9 refused") && error.contains(reason),
                "{sql}: {error}"
            );
            settle(&path);
            assert_eq!((version(&path), rows(&path, &[])), (8, before.clone()), "{sql}: nothing changed");
        }
    }
    // in the chain from version 7, the step to 8 is done and the store stays there
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    std::fs::copy(V7, &path).unwrap();
    change(&path, r#"UPDATE "right" SET x = 1000"#);
    let error = SqliteStore::open(&path).err().expect("refused").0;
    assert!(error.contains("the store stays at version 8, unchanged"), "{error}");
    settle(&path);
    assert_eq!(version(&path), 8);
    let copies = copies(&path, 7);
    assert_eq!((copies.len(), version(&copies[0])), (1, 7), "the way back is the version-7 copy");
}

/// The child of the test below: opens the store once the file `go` is there; without its variable
/// it does nothing.
#[test]
fn first_open_child() {
    let Ok(dir) = std::env::var("ENTELIA_FIRST_OPEN") else { return };
    let dir = Path::new(&dir);
    while !dir.join("go").exists() {
        std::hint::spin_loop();
    }
    let store = SqliteStore::open(&dir.join("state.db")).unwrap();
    store.check_rows().unwrap();
}

/// Several processes open an old store for the first time at once: one upgrades it, the others
/// find it upgraded; every one opens it, and every copy taken is of the old version.
#[test]
fn several_processes_open_a_version_7_or_8_store_for_the_first_time_at_once() {
    for (fixture, old) in [(V8, 8), (V7, 7)] {
        for round in 0..4 {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("state.db");
            std::fs::copy(fixture, &path).unwrap();
            let before = rows(&path, &[]);
            let children: Vec<_> = (0..4)
                .map(|_| {
                    Command::new(std::env::current_exe().unwrap())
                        .args(["--exact", "first_open_child", "--nocapture"])
                        .env("ENTELIA_FIRST_OPEN", dir.path())
                        .stdout(Stdio::piped())
                        .stderr(Stdio::piped())
                        .spawn()
                        .unwrap()
                })
                .collect();
            std::thread::sleep(std::time::Duration::from_millis(100));
            std::fs::write(dir.path().join("go"), "").unwrap();
            for child in children {
                let out = child.wait_with_output().unwrap();
                let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
                assert!(out.status.success(), "from {old}, round {round}: {said}");
            }
            assert_eq!(version(&path), 9);
            let copies = copies(&path, old);
            assert!(!copies.is_empty());
            for copy in &copies {
                assert_eq!(
                    (version(copy), rows(copy, &[])),
                    (old, before.clone()),
                    "a copy of the old store"
                );
            }
            let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
            open(&path, &clock, &notifier).verify().unwrap();
        }
    }
}
