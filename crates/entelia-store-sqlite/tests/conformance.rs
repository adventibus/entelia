//! The Store conformance suite (`store.md` §4) on SQLite, in memory and on file.

use entelia_engine::store_conformance::Harness;
use entelia_store_sqlite::SqliteStore;

/// In memory: one connection, no durable storage.
struct Memory;

impl Harness for Memory {
    type Store = SqliteStore;

    fn fresh(&self) -> SqliteStore {
        SqliteStore::memory().expect("an in-memory store")
    }

    fn reopen(&self, store: SqliteStore) -> SqliteStore {
        store
    }
}

/// On file, in a temporary directory that lives as long as the harness.
struct File(tempfile::TempDir);

impl File {
    fn new() -> Self {
        File(tempfile::tempdir().expect("a temporary directory"))
    }
}

impl Harness for File {
    type Store = SqliteStore;

    fn fresh(&self) -> SqliteStore {
        let path = self
            .0
            .path()
            .join(format!("{}.db", std::time::SystemTime::UNIX_EPOCH.elapsed().unwrap().as_nanos()));
        SqliteStore::create(&path).expect("a new store file")
    }

    fn reopen(&self, store: SqliteStore) -> SqliteStore {
        let path = store.path().expect("a file store").to_path_buf();
        drop(store);
        SqliteStore::open(&path).expect("the store reopens")
    }
}

mod memory {
    use super::*;
    entelia_engine::store_conformance_tests!(Memory);
}

mod file {
    use super::*;
    entelia_engine::store_conformance_tests!(File::new());
}
