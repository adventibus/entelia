//! SQLite-specific behaviour (`store-sqlite.md` §2, §3, §6). Process kills and fault injection
//! (SQ-1, SQ-2) and backup (SQ-5) come with the durable runtime and the server.

use entelia_engine::store::{Meta, ReadTx, Store, StoreFault, TxError, WriteTx};
use entelia_store_sqlite::SqliteStore;

fn meta(generation: u64) -> Meta {
    Meta {
        classifier: String::new(),
        format: 1,
        generation,
        journal_length: 0,
        next_right: 0,
        next_seq: 0,
        m0: vec![1, 2],
        horizon: 0,
        base_digest: vec![],
        x_floor: 0,
        input_floor: 0,
    }
}

fn generation(store: &SqliteStore) -> Option<u64> {
    store.read(|tx| Ok::<_, StoreFault>(tx.meta()?.map(|m| m.generation))).unwrap()
}

/// SQ-3: a database of another schema version is refused and left unchanged.
#[test]
fn another_schema_version_is_refused_unchanged() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let store = SqliteStore::create(&path).unwrap();
    store.write(|tx| tx.put_meta(&meta(4))).unwrap();
    drop(store);

    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute_batch("PRAGMA user_version = 10").unwrap();
    drop(raw);
    let error = SqliteStore::open(&path).err().expect("version 10 is refused");
    assert!(error.0.contains("schema version 10"), "{error}");
    let raw = rusqlite::Connection::open(&path).unwrap();
    let version: i64 = raw.query_row("PRAGMA user_version", [], |row| row.get(0)).unwrap();
    assert_eq!(version, 10, "refusing changed nothing");
    raw.execute_batch("PRAGMA user_version = 9").unwrap();
    drop(raw);
    assert_eq!(generation(&SqliteStore::open(&path).unwrap()), Some(4));
}

#[test]
fn create_refuses_an_existing_file_and_open_a_missing_or_foreign_one() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    assert!(SqliteStore::open(&path).is_err(), "no file");
    assert!(!path.exists(), "open creates nothing");
    drop(SqliteStore::create(&path).unwrap());
    assert!(SqliteStore::create(&path).is_err(), "the file exists");

    let foreign = dir.path().join("foreign.db");
    std::fs::write(&foreign, b"not a database, but long enough to look like a header ......").unwrap();
    assert!(SqliteStore::open(&foreign).is_err());
    let empty = dir.path().join("empty.db");
    rusqlite::Connection::open(&empty).unwrap().execute_batch("CREATE TABLE t (x)").unwrap();
    assert!(SqliteStore::open(&empty).is_err(), "user_version 0 is not this schema");
}

#[test]
fn the_file_is_in_wal_mode() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let store = SqliteStore::create(&path).unwrap();
    store.write(|tx| tx.put_meta(&meta(1))).unwrap();
    let raw = rusqlite::Connection::open(&path).unwrap();
    let mode: String = raw.query_row("PRAGMA journal_mode", [], |row| row.get(0)).unwrap();
    assert_eq!(mode, "wal");
    assert!(dir.path().join("state.db-wal").exists());
}

/// More concurrent readers than pooled connections wait for one, and see committed states.
#[test]
fn readers_beyond_the_pool_wait_for_a_connection() {
    let dir = tempfile::tempdir().unwrap();
    let store = SqliteStore::create(&dir.path().join("state.db")).unwrap();
    store.write(|tx| tx.put_meta(&meta(0))).unwrap();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for g in 1..=100 {
                store.write(|tx| tx.put_meta(&meta(g))).unwrap();
            }
        });
        for _ in 0..12 {
            scope.spawn(|| {
                let mut last = 0;
                for _ in 0..50 {
                    let g = generation(&store).unwrap();
                    assert!(g >= last, "generations never go back for one reader");
                    last = g;
                }
            });
        }
    });
    assert_eq!(generation(&store), Some(100));
}

/// A transaction function that panics leaves no open transaction behind (in memory too).
#[test]
fn a_panicking_transaction_leaves_the_store_usable() {
    let store = SqliteStore::memory().unwrap();
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = store.write(|tx| -> Result<(), StoreFault> {
            tx.put_meta(&meta(9))?;
            panic!("dies");
        });
    }));
    assert!(panicked.is_err());
    assert_eq!(generation(&store), None);
    store.write(|tx| tx.put_meta(&meta(1))).unwrap();
    assert_eq!(generation(&store), Some(1));
}

/// Contract integers are below `2^63` (`store.rs`); a larger one is a contract violation,
/// refused without writing.
#[test]
fn integers_at_or_above_two_to_the_63_are_refused() {
    let store = SqliteStore::memory().unwrap();
    let outcome = store.write(|tx| tx.put_meta(&Meta { generation: 1 << 63, ..meta(0) }));
    assert!(matches!(outcome, Err(TxError::Corrupt(_))), "{outcome:?}");
    assert_eq!(generation(&store), None);
}

/// A panic inside a read returns its connection to the pool: reads keep working after more
/// panics than the pool has connections.
#[test]
fn panicking_reads_do_not_drain_the_pool() {
    let dir = tempfile::tempdir().unwrap();
    let store = SqliteStore::create(&dir.path().join("state.db")).unwrap();
    store.write(|tx| tx.put_meta(&meta(2))).unwrap();
    for _ in 0..10 {
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            store.read(|tx| -> Result<(), StoreFault> {
                tx.meta()?;
                panic!("inside a read")
            })
        }));
        assert!(panicked.is_err());
    }
    assert_eq!(generation(&store), Some(2));
}

/// `create` leaves no temporary files beside the store.
#[test]
fn create_leaves_only_the_store() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    drop(SqliteStore::create(&path).unwrap());
    let mut names: Vec<_> = std::fs::read_dir(dir.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    assert!(names.iter().all(|n| n.starts_with("state.db") && !n.contains("creating")), "{names:?}");
}
