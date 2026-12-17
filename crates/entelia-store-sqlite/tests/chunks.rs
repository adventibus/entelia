//! Chunked steps (`store-sqlite.md` §4.2): lossless, shared across records, released on
//! truncation, and readable next to records written before version 3.

use entelia_engine::store::{LogicalWrite, ReadTx, RecordRow, Store};
use entelia_engine::{Cre, Identity};
use entelia_store_sqlite::SqliteStore;

fn actor() -> Cre {
    Identity::Gen(1)
}

/// An executor's data that grows a little every record, as a conversation's does.
fn steps(i: u64) -> Vec<u8> {
    let mut data: Vec<u8> = Vec::new();
    for k in 0..(200 + i * 20) {
        data.extend(format!("{{\"seq\":{k},\"text\":\"event number {k} of the conversation\"}},").bytes());
    }
    data.extend(format!("counter={i}").bytes());
    data
}

fn row(index: u64, steps: Vec<u8>) -> RecordRow {
    RecordRow { index, generation: 1, actor: actor(), steps, decl: None }
}

fn append(store: &SqliteStore, r: RecordRow) {
    store.write(|tx| tx.append_record(&r)).unwrap();
}

fn all(store: &SqliteStore) -> Vec<RecordRow> {
    store.read(|tx| tx.records(0, u64::MAX)).unwrap()
}

fn sizes(path: &std::path::Path) -> (i64, i64) {
    let raw = rusqlite::Connection::open(path).unwrap();
    let chunks: i64 =
        raw.query_row("SELECT coalesce(sum(length(bytes)), 0) FROM chunk", [], |r| r.get(0)).unwrap();
    let rows: i64 = raw.query_row("SELECT count(*) FROM chunk", [], |r| r.get(0)).unwrap();
    (chunks, rows)
}

#[test]
fn records_read_back_exactly_and_repeated_data_is_stored_once() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let store = SqliteStore::create(&path).unwrap();
    let written: Vec<RecordRow> = (1..=100).map(|i| row(i, steps(i))).collect();
    for r in &written {
        append(&store, r.clone());
    }
    append(&store, row(101, b"small".to_vec()));
    let back = all(&store);
    assert_eq!(&back[..100], &written[..]);
    assert_eq!(back[100].steps, b"small");
    let logical: usize = written.iter().map(|r| r.steps.len()).sum();
    let (stored, _) = sizes(&path);
    // Each record changes the data near its end: it adds a few new chunks (about 4 KiB each),
    // never another copy of the whole (measured: 0.95 MB stored for 7.07 MB).
    let last = written[99].steps.len();
    assert!((stored as usize) <= last + 100 * 3 * 4096, "{stored} stored for {logical} logical bytes");
}

#[test]
fn truncation_releases_chunks_no_remaining_record_uses() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let store = SqliteStore::create(&path).unwrap();
    for i in 1..=30 {
        append(&store, row(i, steps(i)));
    }
    let at_10 = {
        let other = dir.path().join("ten.db");
        let ten = SqliteStore::create(&other).unwrap();
        for i in 1..=10 {
            append(&ten, row(i, steps(i)));
        }
        sizes(&other)
    };
    store.write(|tx| tx.truncate_records(10)).unwrap();
    assert_eq!(sizes(&path), at_10, "the chunks left are exactly those of records 1..=10");
    assert_eq!(all(&store), (1..=10).map(|i| row(i, steps(i))).collect::<Vec<_>>());
    store.write(|tx| tx.truncate_records(0)).unwrap();
    assert_eq!(sizes(&path), (0, 0));
}

#[test]
fn a_version_2_store_keeps_its_records_and_chunks_the_new_ones() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    drop(SqliteStore::create(&path).unwrap());
    // Version 2: no chunk table, no steps_form; a record stored whole.
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute_batch(include_str!("fixtures/to-version-8.sql")).unwrap();
    raw.execute_batch(
        "ALTER TABLE record DROP COLUMN digest; ALTER TABLE meta DROP COLUMN digest; ALTER TABLE receipt DROP COLUMN digest; ALTER TABLE input DROP COLUMN digest; ALTER TABLE output DROP COLUMN digest; DROP INDEX input_offer; ALTER TABLE input DROP COLUMN fence; DROP INDEX input_taken; DROP INDEX receipt_idx; ALTER TABLE output DROP COLUMN acked; ALTER TABLE meta DROP COLUMN horizon; ALTER TABLE meta DROP COLUMN base_digest; ALTER TABLE meta DROP COLUMN x_floor; ALTER TABLE meta DROP COLUMN input_floor; DROP TABLE segment; DROP TABLE chunk; ALTER TABLE record DROP COLUMN steps_form; PRAGMA user_version = 2;",
    )
    .unwrap();
    raw.execute(
        "INSERT INTO record (idx, generation, actor, steps, decl) VALUES (1, 1, ?1, ?2, NULL)",
        rusqlite::params![raw_cre(&store_cre()), steps(1)],
    )
    .unwrap();
    drop(raw);
    let store = SqliteStore::open(&path).unwrap();
    append(&store, row(2, steps(2)));
    assert_eq!(all(&store), vec![row(1, steps(1)), row(2, steps(2))]);
    assert!(
        std::fs::read_dir(dir.path()).unwrap().any(|e| e
            .unwrap()
            .file_name()
            .to_string_lossy()
            .contains(".v2-"))
    );
    let raw = rusqlite::Connection::open(&path).unwrap();
    let forms: Vec<i64> = raw
        .prepare("SELECT steps_form FROM record ORDER BY idx")
        .unwrap()
        .query_map([], |r| r.get(0))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert_eq!(forms, [0, 1]);
}

fn store_cre() -> Cre {
    actor()
}

/// The stored text of a CRE, as the store writes it: read back from a record it wrote.
fn raw_cre(cre: &Cre) -> String {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("probe.db");
    let store = SqliteStore::create(&path).unwrap();
    append(&store, RecordRow { index: 1, generation: 1, actor: *cre, steps: vec![], decl: None });
    drop(store);
    rusqlite::Connection::open(&path)
        .unwrap()
        .query_row("SELECT actor FROM record", [], |r| r.get(0))
        .unwrap()
}
