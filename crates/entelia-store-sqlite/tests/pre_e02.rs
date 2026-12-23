//! A store written before checkpoints carried their index and digest (E-02), by the server built
//! at `49ce692` (`fixtures/README.md`): schema 6, a restore, a forget to the horizon 12, old-format
//! checkpoints at 12 (the base), 23 and 33. The upgrade to schema 7 (store-sqlite.md §4.6) keeps
//! the base only if it matches its digest, seals it, and drops the other checkpoints; a store whose
//! base is missing or changed is refused before anything is modified.

use std::path::{Path, PathBuf};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{Engine, EngineConfig, EngineError, seal_checkpoint};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{CheckpointRow, CheckpointWrite, Store};
use entelia_store_sqlite::SqliteStore;

const FIXTURE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/pre-e02-v6.db");

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn copy(dir: &Path) -> PathBuf {
    let path = dir.join("state.db");
    std::fs::copy(FIXTURE, &path).unwrap();
    path
}

fn raw_checkpoints(path: &Path) -> Vec<(u64, Vec<u8>)> {
    let raw = rusqlite::Connection::open(path).unwrap();
    let mut q = raw.prepare("SELECT idx, state FROM checkpoint ORDER BY idx").unwrap();
    q.query_map([], |r| Ok((r.get::<_, i64>(0)? as u64, r.get(1)?))).unwrap().map(Result::unwrap).collect()
}

fn version(path: &Path) -> i64 {
    let raw = rusqlite::Connection::open(path).unwrap();
    raw.query_row("PRAGMA user_version", [], |r| r.get(0)).unwrap()
}

fn open<'a>(path: &Path, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    let config = EngineConfig { checkpoint_interval_records: 10, ..EngineConfig::default() };
    Engine::open_with(SqliteStore::open(path).unwrap(), clock, notifier, Fifo, config).unwrap()
}

#[test]
fn the_fixture_is_what_the_old_build_wrote() {
    let dir = tempfile::tempdir().unwrap();
    let path = copy(dir.path());
    assert_eq!(version(&path), 6);
    let indexes: Vec<u64> = raw_checkpoints(&path).into_iter().map(|(i, _)| i).collect();
    assert_eq!(indexes, [12, 23, 33]);
}

/// The upgrade keeps everything the old build verified: the horizon, the generation, the records,
/// the state; the new build verifies it, reads and restores at and above the horizon, refuses
/// below it, and writes new checkpoints. The old build's own checkpoints at 23 and 33, sealed and
/// put back, equal the new build's replay there.
#[test]
fn a_pre_e02_store_with_a_horizon_upgrades_and_answers_as_before() {
    let dir = tempfile::tempdir().unwrap();
    let path = copy(dir.path());
    let old = raw_checkpoints(&path);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    assert_eq!(version(&path), 9);
    // Only the base is kept, sealed for its index.
    let kept = raw_checkpoints(&path);
    assert_eq!(kept, [(12, seal_checkpoint(12, &old[0].1))]);
    assert_eq!(engine.position().unwrap(), (1, 33), "(generation, journal length)");
    assert_eq!(engine.snapshot().unwrap().horizon, 12);
    engine.verify().unwrap();
    let before = engine.snapshot().unwrap();

    // The old build's states at 23 and 33 are the new build's replay there.
    for (index, content) in &old[1..] {
        let row = CheckpointRow { index: *index, state: seal_checkpoint(*index, content) };
        engine.store().write(|tx| tx.put_checkpoint(&row)).unwrap();
    }
    engine.verify().unwrap();
    assert_eq!(engine.snapshot().unwrap(), before);

    for prefix in [12, 15, 23, 33] {
        engine.state_at(prefix).unwrap();
    }
    assert!(matches!(engine.state_at(11), Err(EngineError::BeyondRetention { .. })), "below the horizon");
    let restored = engine.restore(15).unwrap();
    assert_eq!((restored.generation, restored.journal_length), (2, 15));
    engine.verify().unwrap();
}

/// A base that no longer matches its digest refuses the upgrade; the file is as it was.
#[test]
fn a_pre_e02_store_with_a_changed_base_is_refused_unchanged() {
    let dir = tempfile::tempdir().unwrap();
    let path = copy(dir.path());
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute("UPDATE checkpoint SET state = CAST(state || x'00' AS BLOB) WHERE idx = 12", []).unwrap();
    drop(raw);
    let before = raw_checkpoints(&path);
    let refused = SqliteStore::open(&path).err().expect("refused");
    assert!(
        refused.0.contains("differs from its digest") && refused.0.contains("nothing was changed"),
        "{refused}"
    );
    assert_eq!(version(&path), 6);
    assert_eq!(raw_checkpoints(&path), before);
}

/// A missing base refuses the upgrade; the file is as it was.
#[test]
fn a_pre_e02_store_without_its_base_is_refused_unchanged() {
    let dir = tempfile::tempdir().unwrap();
    let path = copy(dir.path());
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute("DELETE FROM checkpoint WHERE idx = 12", []).unwrap();
    drop(raw);
    let before = raw_checkpoints(&path);
    let refused = SqliteStore::open(&path).err().expect("refused");
    assert!(refused.0.contains("is missing"), "{refused}");
    assert_eq!(version(&path), 6);
    assert_eq!(raw_checkpoints(&path), before);
}
