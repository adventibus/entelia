//! The Entelia Store contract (`docs/spec/store.md`) on SQLite (`docs/spec/store-sqlite.md`).
//!
//! One writer connection behind a mutex runs every write transaction with `BEGIN IMMEDIATE`, so
//! write transactions are serial in real-time order; read transactions run on a small pool of
//! WAL readers and see the last commit before they start. Everything here is product-specific
//! and invisible to the Engine.

mod keys;
mod schema;
mod tx;

use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex, MutexGuard};

use entelia_engine::store::{FaultKind, Store, StoreFault, TxError};
use rusqlite::{Connection, ErrorCode, OpenFlags};

pub use tx::SqliteTx;

/// Read connections of a file store.
const READERS: usize = 4;

/// Opening or creating a store failed.
#[derive(Debug)]
pub struct OpenError(pub String);

impl std::fmt::Display for OpenError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for OpenError {}

impl From<rusqlite::Error> for OpenError {
    fn from(error: rusqlite::Error) -> Self {
        OpenError(error.to_string())
    }
}

pub struct SqliteStore {
    writer: Mutex<Writer>,
    /// `None` for an in-memory store, whose one connection serves reads too.
    readers: Option<Pool>,
    path: Option<PathBuf>,
}

struct Writer {
    conn: Connection,
    /// After an indeterminate commit the connection is reopened before the next write, so that
    /// opening (WAL recovery) decides the outcome first (store-sqlite.md §3).
    reopen: bool,
}

struct Pool {
    idle: Mutex<Vec<Connection>>,
    available: Condvar,
}

impl SqliteStore {
    /// Creates a new store file with the schema. Fails if the file exists.
    pub fn create(path: &Path) -> Result<Self, OpenError> {
        if path.exists() {
            return Err(OpenError(format!("{} exists", path.display())));
        }
        let conn = schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE)?;
        schema::create(&conn)?;
        drop(conn);
        Self::open(path)
    }

    /// Opens an existing store file; refuses another schema version.
    pub fn open(path: &Path) -> Result<Self, OpenError> {
        let conn = schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE)?;
        schema::check_version(&conn)?;
        let readers = (0..READERS)
            .map(|_| schema::connect(path, OpenFlags::SQLITE_OPEN_READ_ONLY))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            writer: Mutex::new(Writer { conn, reopen: false }),
            readers: Some(Pool { idle: Mutex::new(readers), available: Condvar::new() }),
            path: Some(path.to_path_buf()),
        })
    }

    /// A store in memory, for tests: the same schema and code paths on one connection.
    pub fn memory() -> Result<Self, OpenError> {
        let conn = Connection::open_in_memory()?;
        schema::configure(&conn)?;
        schema::create(&conn)?;
        Ok(Self { writer: Mutex::new(Writer { conn, reopen: false }), readers: None, path: None })
    }

    /// The database file, or `None` in memory.
    pub fn path(&self) -> Option<&Path> {
        self.path.as_deref()
    }

    fn writer(&self) -> MutexGuard<'_, Writer> {
        self.writer.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// Runs `f` in one transaction on `conn`: `BEGIN …`, `f`, then `COMMIT` or `ROLLBACK`.
    fn run<'c, T, E: From<StoreFault>>(
        conn: &'c Connection,
        begin: &str,
        f: impl FnOnce(&mut SqliteTx<'c>) -> Result<T, E>,
    ) -> (Result<T, TxError<E>>, bool) {
        if let Err(error) = conn.execute_batch(begin) {
            return (Err(TxError::Unavailable(error.to_string())), false);
        }
        // Rolls back if `f` panics, so the connection never stays inside a transaction.
        let guard = RollbackOnUnwind(conn);
        let mut tx = SqliteTx::new(conn);
        let result = f(&mut tx);
        std::mem::forget(guard);
        if let Some(fault) = tx.fault() {
            rollback(conn);
            return (Err(from_fault(fault)), false);
        }
        let value = match result {
            Ok(value) => value,
            Err(error) => {
                rollback(conn);
                return (Err(TxError::Aborted(error)), false);
            }
        };
        match conn.execute_batch("COMMIT") {
            Ok(()) => (Ok(value), false),
            Err(error) => {
                let message = error.to_string();
                let code = error.sqlite_error_code();
                rollback(conn);
                match code {
                    // Not committed: the transaction is still open and is rolled back.
                    Some(ErrorCode::DatabaseBusy | ErrorCode::DatabaseLocked) => {
                        (Err(TxError::Unavailable(message)), false)
                    }
                    // A deferred constraint failed: an Engine defect, never retried.
                    Some(ErrorCode::ConstraintViolation) => {
                        (Err(TxError::Corrupt(format!("constraint at commit: {message}"))), false)
                    }
                    // An I/O error during COMMIT: present or absent, unknown which.
                    _ => (Err(TxError::Indeterminate(message)), true),
                }
            }
        }
    }
}

struct RollbackOnUnwind<'c>(&'c Connection);

impl Drop for RollbackOnUnwind<'_> {
    fn drop(&mut self) {
        rollback(self.0);
    }
}

fn rollback(conn: &Connection) {
    if !conn.is_autocommit() {
        let _ = conn.execute_batch("ROLLBACK");
    }
}

fn from_fault<E>(fault: StoreFault) -> TxError<E> {
    match fault.kind {
        FaultKind::Unavailable => TxError::Unavailable(fault.message),
        FaultKind::Corrupt => TxError::Corrupt(fault.message),
    }
}

impl Store for SqliteStore {
    type Read<'a> = SqliteTx<'a>;
    type Write<'a> = SqliteTx<'a>;

    fn read<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let Some(pool) = &self.readers else {
            let writer = self.writer();
            return Self::run(&writer.conn, "BEGIN", |tx| f(tx)).0;
        };
        let conn = {
            let mut idle = pool.idle.lock().unwrap_or_else(|p| p.into_inner());
            loop {
                if let Some(conn) = idle.pop() {
                    break conn;
                }
                idle = pool.available.wait(idle).unwrap_or_else(|p| p.into_inner());
            }
        };
        let result = Self::run(&conn, "BEGIN", |tx| f(tx)).0;
        pool.idle.lock().unwrap_or_else(|p| p.into_inner()).push(conn);
        pool.available.notify_one();
        result
    }

    fn write<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let mut writer = self.writer();
        if writer.reopen {
            let Some(path) = &self.path else {
                return Err(TxError::Corrupt("in-memory store after an indeterminate commit".into()));
            };
            match schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE) {
                Ok(conn) => *writer = Writer { conn, reopen: false },
                Err(error) => return Err(TxError::Unavailable(error.to_string())),
            }
        }
        // SQLite needs no retry: `f` runs exactly once (store.md §3, guarantee 4).
        let (result, reopen) = Self::run(&writer.conn, "BEGIN IMMEDIATE", |tx| f(tx));
        writer.reopen = reopen;
        result
    }
}
