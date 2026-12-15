//! The Entelia Store contract (`docs/spec/store.md`) on SQLite (`docs/spec/store-sqlite.md`).
//!
//! One writer connection behind a mutex runs every write transaction with `BEGIN IMMEDIATE`, so
//! write transactions are serial in real-time order; read transactions run on a small pool of
//! WAL readers and see the last commit before they start. Everything here is product-specific
//! and invisible to the Engine.

mod chunks;
mod keys;
mod schema;
mod segments;
mod tx;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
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
    /// A commit returned `Indeterminate` and its outcome is not yet decided. Until it is, no read
    /// or write transaction runs (store.md §3, guarantee 2; store-sqlite.md §3).
    undecided: AtomicBool,
    /// Held while a segment is archived or unreferenced files are collected (§4.3).
    archiving: Mutex<()>,
}

/// Archiving or collecting segments failed; nothing named a partial file.
#[derive(Debug)]
pub struct ArchiveError(pub String);

impl std::fmt::Display for ArchiveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ArchiveError {}

fn archive_error<E: std::fmt::Debug>(e: E) -> ArchiveError {
    ArchiveError(format!("{e:?}"))
}

struct Writer {
    conn: Connection,
    /// The connection is reopened before its next use: after an I/O error at `COMMIT`, or when a
    /// `ROLLBACK` left it inside a transaction.
    reopen: bool,
}

struct Pool {
    slots: Mutex<Slots>,
    available: Condvar,
}

struct Slots {
    idle: Vec<Connection>,
    /// Connections lost (a reconnect failed); the next read that finds none idle opens one.
    missing: usize,
}

impl SqliteStore {
    /// Creates a new store file with the schema. Fails if the file exists. The schema is written
    /// to a temporary file beside it, which is then linked into place, so a failure leaves no
    /// partial store and two concurrent creates cannot both succeed.
    pub fn create(path: &Path) -> Result<Self, OpenError> {
        if path.exists() {
            return Err(OpenError(format!("{} exists", path.display())));
        }
        static CREATES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let mut temporary = path.as_os_str().to_owned();
        let unique = CREATES.fetch_add(1, Ordering::Relaxed);
        temporary.push(format!(".creating-{}-{unique}", std::process::id()));
        let temporary = PathBuf::from(temporary);
        let created = (|| {
            // The schema is written with a rollback journal, so the closed file is complete
            // without a WAL; `open` switches the file to WAL.
            let conn = Connection::open_with_flags(
                &temporary,
                OpenFlags::SQLITE_OPEN_READ_WRITE
                    | OpenFlags::SQLITE_OPEN_CREATE
                    | OpenFlags::SQLITE_OPEN_NO_MUTEX,
            )?;
            schema::configure(&conn)?;
            schema::create(&conn)?;
            conn.close().map_err(|(_, error)| OpenError::from(error))?;
            // A hard link fails if `path` exists: no store is ever replaced.
            std::fs::hard_link(&temporary, path)
                .map_err(|error| OpenError(format!("{}: {error}", path.display())))?;
            // The new name survives power loss.
            if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
                std::fs::File::open(dir)
                    .and_then(|d| d.sync_all())
                    .map_err(|error| OpenError(format!("{}: {error}", dir.display())))?;
            }
            Ok::<_, OpenError>(())
        })();
        for leftover in ["", "-wal", "-shm"] {
            let mut name = temporary.as_os_str().to_owned();
            name.push(leftover);
            let _ = std::fs::remove_file(PathBuf::from(name));
        }
        created?;
        Self::open(path)
    }

    /// Opens an existing store file; refuses another schema version.
    pub fn open(path: &Path) -> Result<Self, OpenError> {
        let conn = schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE)?;
        let old = schema::version(&conn)?;
        if (1..schema::VERSION).contains(&old) {
            // The way back to an older build: a copy taken before the upgrade, while nothing
            // has used the upgraded store yet (store-sqlite.md §4.1).
            copy_into(&conn, &pre_upgrade_copy(path, old))?;
            schema::upgrade(&conn)?;
        }
        schema::check_version(&conn)?;
        let readers = (0..READERS)
            .map(|_| schema::connect(path, OpenFlags::SQLITE_OPEN_READ_ONLY))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            writer: Mutex::new(Writer { conn, reopen: false }),
            readers: Some(Pool {
                slots: Mutex::new(Slots { idle: readers, missing: 0 }),
                available: Condvar::new(),
            }),
            path: Some(path.to_path_buf()),
            undecided: AtomicBool::new(false),
            archiving: Mutex::new(()),
        })
    }

    /// Copies the store at `source` into a new file `dest`, consistently, while a server may be
    /// writing to it (`store-sqlite.md` §6, SQ-5): `VACUUM INTO` from a read transaction of its
    /// own connection, which sees one committed state. `dest` must not exist. The copy is a store
    /// of this format; open it with [`SqliteStore::open`] and check it with `verify`.
    pub fn backup(source: &Path, dest: &Path) -> Result<(), OpenError> {
        if dest.exists() {
            return Err(OpenError(format!("{} exists", dest.display())));
        }
        let conn = schema::connect(source, OpenFlags::SQLITE_OPEN_READ_ONLY)?;
        schema::check_version(&conn)?;
        copy_into(&conn, dest)?;
        // The segments the copy names (§4.3): immutable, and never removed while a row names them.
        let copy = Connection::open_with_flags(dest, OpenFlags::SQLITE_OPEN_READ_ONLY)?;
        let files: Vec<String> = copy
            .prepare("SELECT file FROM segment")?
            .query_map([], |r| r.get(0))?
            .collect::<Result<_, _>>()?;
        if !files.is_empty() {
            let (from, to) = (archive_dir(source), archive_dir(dest));
            std::fs::create_dir_all(&to).map_err(|e| OpenError(format!("{}: {e}", to.display())))?;
            for file in files {
                let target = to.join(&file);
                std::fs::copy(from.join(&file), &target)
                    .and_then(|_| std::fs::File::open(&target)?.sync_all())
                    .map_err(|e| OpenError(format!("segment {file}: {e}")))?;
            }
            std::fs::File::open(&to)
                .and_then(|d| d.sync_all())
                .map_err(|e| OpenError(format!("{}: {e}", to.display())))?;
        }
        Ok(())
    }

    /// A store in memory, for tests: the same schema and code paths on one connection.
    pub fn memory() -> Result<Self, OpenError> {
        let conn = Connection::open_in_memory()?;
        schema::configure(&conn)?;
        schema::create(&conn)?;
        Ok(Self {
            writer: Mutex::new(Writer { conn, reopen: false }),
            readers: None,
            path: None,
            undecided: AtomicBool::new(false),
            archiving: Mutex::new(()),
        })
    }

    /// Archives the oldest records still in the store (§4.3): up to `max_records` from the first
    /// one, none past `upto` (the caller's sealed bound: at or below its latest checkpoint).
    /// The segment file is written, synced and read back before one write transaction replaces
    /// the rows by the segment's row; a truncation in between leaves the rows and the file is
    /// removed. Returns the range archived, or none. The logical journal does not change.
    pub fn archive(&self, upto: u64, max_records: u64) -> Result<Option<(u64, u64)>, ArchiveError> {
        let _one = self.archiving.lock().unwrap_or_else(|p| p.into_inner());
        let Some(dir) = self.path.as_deref().map(archive_dir) else { return Ok(None) };
        let range =
            self.read(|tx: &SqliteTx<'_>| tx.archive_range(upto, max_records)).map_err(archive_error)?;
        let (Some(&(lo, _)), Some(&(hi, _))) = (range.first(), range.last()) else { return Ok(None) };
        let unique =
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let name = format!("seg-{lo:020}-{hi:020}-{unique}");
        // Written a block at a time: memory is one block, whatever the segment's length.
        let mut writer = segments::Writer::create(&dir, &name).map_err(archive_error)?;
        let mut at = lo;
        while at <= hi {
            let last = (at + segments::BLOCK_RECORDS - 1).min(hi);
            let block = self.read(|tx: &SqliteTx<'_>| tx.archived_rows(at, last)).map_err(archive_error);
            let written = block.and_then(|rows| {
                let same: Vec<_> = rows.iter().map(|r| (r.index, r.generation)).collect();
                if same.as_slice() != &range[(at - lo) as usize..=(last - lo) as usize] {
                    return Err(ArchiveError("the records changed while they were archived".into()));
                }
                writer.block(&rows).map_err(archive_error)
            });
            if let Err(e) = written {
                writer.abandon();
                return Err(e);
            }
            at = last + 1;
        }
        let (file, sha) = writer.finish().map_err(archive_error)?;
        let installed = segments::check(&file, lo).map_err(archive_error).and_then(|checked| {
            if checked != sha {
                return Err(ArchiveError(format!("{name} does not read back as written")));
            }
            self.write(|tx: &mut SqliteTx<'_>| tx.install_segment(&range, &name, &sha)).map_err(archive_error)
        });
        match installed {
            Ok(true) => Ok(Some((lo, hi))),
            Ok(false) => {
                let _ = std::fs::remove_file(&file);
                Ok(None)
            }
            // An undecided commit may have named the file: it is collected only once no row does.
            Err(e) => Err(e),
        }
    }

    /// Checks every segment file a row names, whole: present, its checksum its row's, every
    /// record its hash. Returns the number of files checked.
    pub fn check_archive(&self) -> Result<usize, ArchiveError> {
        let Some(dir) = self.path.as_deref().map(archive_dir) else { return Ok(0) };
        let named = self.read(|tx: &SqliteTx<'_>| tx.segment_files()).map_err(archive_error)?;
        for (lo, file, sha) in &named {
            if segments::check(&dir.join(file), *lo).map_err(archive_error)?.as_slice() != sha.as_slice() {
                return Err(ArchiveError(format!("{file}: its checksum is not its row's")));
            }
        }
        Ok(named.len())
    }

    /// Removes the archive's files that no segment row names: archives interrupted before their
    /// transaction. Returns the files removed.
    pub fn collect_archive(&self) -> Result<usize, ArchiveError> {
        let _one = self.archiving.lock().unwrap_or_else(|p| p.into_inner());
        let Some(dir) = self.path.as_deref().map(archive_dir) else { return Ok(0) };
        let named = self.read(|tx: &SqliteTx<'_>| tx.segment_files()).map_err(archive_error)?;
        let names: Vec<String> = named.into_iter().map(|(_, f, _)| f).collect();
        let stale = segments::unreferenced(&dir, &names).map_err(archive_error)?;
        for path in &stale {
            std::fs::remove_file(path).map_err(archive_error)?;
        }
        Ok(stale.len())
    }

    /// The database file, or `None` in memory.
    pub fn path(&self) -> Option<&Path> {
        self.path.as_deref()
    }

    fn writer(&self) -> MutexGuard<'_, Writer> {
        self.writer.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// The writer, reopened if it must be, with any undecided commit decided.
    fn ready_writer(&self) -> Result<MutexGuard<'_, Writer>, String> {
        let mut writer = self.writer();
        if writer.reopen {
            let Some(path) = &self.path else {
                return Err("the in-memory store's connection failed".into());
            };
            let conn = schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE).map_err(|e| e.0)?;
            *writer = Writer { conn, reopen: false };
        }
        if self.undecided.load(Ordering::SeqCst) {
            self.decide(&mut writer)?;
        }
        Ok(writer)
    }

    /// Decides an indeterminate commit, durably: a committed write transaction that
    /// changes nothing logical, only the header's `application_id`, which counts these decisions.
    /// Its WAL frames are written where the undecided commit's frames began (the WAL index never
    /// counted them) and differ from them (page 1 carries the new count), so recovery after a
    /// crash ends at this transaction and never reaches the undecided one: the commit is durably
    /// absent. (If `COMMIT` failed after the WAL index already counted the frames, the commit is
    /// visible, and the fence makes it durably present; the contract allows either.) Until the
    /// fence commits, every transaction is refused `Unavailable`. The flag belongs to this
    /// instance: one `SqliteStore` per file is assumed; after a restart, opening runs SQLite's
    /// recovery, which decides before the first transaction.
    fn decide(&self, writer: &mut Writer) -> Result<(), String> {
        let fence = |conn: &Connection| -> rusqlite::Result<()> {
            conn.execute_batch("BEGIN IMMEDIATE")?;
            let count: i64 = conn.query_row("PRAGMA application_id", [], |row| row.get(0))?;
            conn.execute_batch(&format!("PRAGMA application_id = {}; COMMIT;", (count + 1) % (1 << 31)))
        };
        match fence(&writer.conn) {
            Ok(()) => {
                self.undecided.store(false, Ordering::SeqCst);
                Ok(())
            }
            Err(error) => {
                rollback(&writer.conn);
                writer.reopen = true;
                Err(format!("an earlier commit is still undecided: {error}"))
            }
        }
    }

    /// Runs `f` in one transaction on `conn`: `BEGIN …`, `f`, then `COMMIT` or `ROLLBACK`.
    fn run<'c, T, E: From<StoreFault>>(
        conn: &'c Connection,
        begin: &str,
        f: impl FnOnce(&mut SqliteTx<'c>) -> Result<T, E>,
    ) -> (Result<T, TxError<E>>, bool) {
        if let Err(error) = conn.execute_batch(begin) {
            return (Err(from_fault(tx::sql(error))), !conn.is_autocommit());
        }
        // Rolls back if `f` panics, so the connection never stays inside a transaction.
        let guard = RollbackOnUnwind(conn);
        let mut tx = SqliteTx::new(conn);
        let result = f(&mut tx);
        std::mem::forget(guard);
        if let Some(fault) = tx.fault() {
            return (Err(from_fault(fault)), !rollback(conn));
        }
        let value = match result {
            Ok(value) => value,
            Err(error) => return (Err(TxError::Aborted(error)), !rollback(conn)),
        };
        match conn.execute_batch("COMMIT") {
            Ok(()) => (Ok(value), false),
            Err(error) => {
                let message = error.to_string();
                let code = error.sqlite_error_code();
                let clean = rollback(conn);
                match code {
                    // Not committed: the transaction is still open and is rolled back.
                    Some(ErrorCode::DatabaseBusy | ErrorCode::DatabaseLocked) => {
                        (Err(TxError::Unavailable(message)), !clean)
                    }
                    // A deferred constraint failed: an Engine defect, never retried.
                    Some(ErrorCode::ConstraintViolation) => {
                        (Err(TxError::Corrupt(format!("constraint at commit: {message}"))), !clean)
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

/// Ends an open transaction; returns whether the connection is outside a transaction afterwards.
fn rollback(conn: &Connection) -> bool {
    if !conn.is_autocommit() {
        let _ = conn.execute_batch("ROLLBACK");
    }
    conn.is_autocommit()
}

/// A connection borrowed from the read pool; returned on drop, even when `f` panics.
struct Borrowed<'p> {
    pool: &'p Pool,
    conn: Option<Connection>,
    path: &'p Path,
}

impl Drop for Borrowed<'_> {
    fn drop(&mut self) {
        let Some(mut conn) = self.conn.take() else { return };
        if !rollback(&conn) {
            // Never return a connection inside a transaction; replace it if possible.
            match schema::connect(self.path, OpenFlags::SQLITE_OPEN_READ_ONLY) {
                Ok(fresh) => conn = fresh,
                Err(_) => {
                    // The slot stays empty; the next read that needs it reconnects.
                    self.pool.slots.lock().unwrap_or_else(|p| p.into_inner()).missing += 1;
                    self.pool.available.notify_one();
                    return;
                }
            }
        }
        self.pool.slots.lock().unwrap_or_else(|p| p.into_inner()).idle.push(conn);
        self.pool.available.notify_one();
    }
}

/// A read transaction wrote nothing, so a failed `COMMIT` of it is not indeterminate.
fn read_outcome<T, E>(result: Result<T, TxError<E>>) -> Result<T, TxError<E>> {
    match result {
        Err(TxError::Indeterminate(message)) => Err(TxError::Unavailable(message)),
        other => other,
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
        let (Some(pool), Some(path)) = (&self.readers, &self.path) else {
            let mut writer = self.ready_writer().map_err(TxError::Unavailable)?;
            let (result, reopen) = Self::run(&writer.conn, "BEGIN", |tx| f(tx));
            writer.reopen |= reopen;
            return read_outcome(result);
        };
        // A read never starts while a commit is undecided: deciding takes the writer.
        if self.undecided.load(Ordering::SeqCst) {
            drop(self.ready_writer().map_err(TxError::Unavailable)?);
        }
        let conn = {
            let mut slots = pool.slots.lock().unwrap_or_else(|p| p.into_inner());
            loop {
                if let Some(conn) = slots.idle.pop() {
                    break conn;
                }
                if slots.missing > 0 {
                    slots.missing -= 1;
                    drop(slots);
                    match schema::connect(path, OpenFlags::SQLITE_OPEN_READ_ONLY) {
                        Ok(conn) => break conn,
                        Err(error) => {
                            pool.slots.lock().unwrap_or_else(|p| p.into_inner()).missing += 1;
                            return Err(TxError::Unavailable(error.0));
                        }
                    }
                }
                slots = pool.available.wait(slots).unwrap_or_else(|p| p.into_inner());
            }
        };
        let borrowed = Borrowed { pool, conn: Some(conn), path };
        let conn = borrowed.conn.as_ref().expect("borrowed connection");
        read_outcome(Self::run(conn, "BEGIN", |tx| f(tx)).0)
    }

    fn write<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let mut writer = self.ready_writer().map_err(TxError::Unavailable)?;
        // SQLite needs no retry: `f` runs exactly once (store.md §3, guarantee 4).
        let (result, reopen) = Self::run(&writer.conn, "BEGIN IMMEDIATE", |tx| f(tx));
        writer.reopen |= reopen;
        if matches!(result, Err(TxError::Indeterminate(_))) {
            // Set before `write` returns and the writer is released: no later transaction runs
            // until the outcome is decided.
            self.undecided.store(true, Ordering::SeqCst);
        }
        result
    }
}

/// `VACUUM INTO` a new file `dest`, synced with its directory entry before it is reported done.
fn copy_into(conn: &Connection, dest: &Path) -> Result<(), OpenError> {
    if dest.exists() {
        return Err(OpenError(format!("{} exists", dest.display())));
    }
    let name = dest.to_str().ok_or_else(|| OpenError(format!("{} is not UTF-8", dest.display())))?;
    conn.execute("VACUUM INTO ?1", [name])?;
    let sync = |path: &Path| std::fs::File::open(path).and_then(|f| f.sync_all());
    let dir = dest.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    sync(dest)
        .and_then(|()| if cfg!(unix) { sync(dir) } else { Ok(()) })
        .map_err(|e| OpenError(format!("cannot sync {}: {e}", dest.display())))
}

/// `<store>.archive`: the directory of a file store's archived segments (§4.3).
fn archive_dir(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".archive");
    PathBuf::from(name)
}

/// `<store>.v<old>-<seconds since the epoch>`: a new name for each upgrade attempt.
fn pre_upgrade_copy(path: &Path, old: i64) -> PathBuf {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
    let mut name = path.as_os_str().to_owned();
    name.push(format!(".v{old}-{now}"));
    PathBuf::from(name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use entelia_engine::store::{Meta, ReadTx, WriteTx};

    fn decisions(store: &SqliteStore) -> i64 {
        let raw = Connection::open(store.path().unwrap()).unwrap();
        raw.query_row("PRAGMA application_id", [], |row| row.get(0)).unwrap()
    }

    fn meta(generation: u64) -> Meta {
        Meta {
            classifier: String::new(),
            format: 1,
            generation,
            journal_length: 0,
            next_right: 0,
            next_seq: 0,
            m0: vec![],
            horizon: 0,
            base_digest: vec![],
            x_floor: 0,
            input_floor: 0,
        }
    }

    /// After an `Indeterminate` commit (simulated: the flag `write` sets), the next transaction,
    /// a read included, first commits the deciding transaction; nothing logical changes.
    #[test]
    fn an_undecided_commit_is_decided_before_any_later_transaction() {
        let dir = tempfile::tempdir().unwrap();
        let store = SqliteStore::create(&dir.path().join("state.db")).unwrap();
        store.write(|tx| tx.put_meta(&meta(3))).unwrap();
        assert_eq!(decisions(&store), 0);

        store.undecided.store(true, Ordering::SeqCst);
        let read = store.read(|tx| Ok::<_, StoreFault>(tx.meta()?.map(|m| m.generation)));
        assert_eq!(read, Ok(Some(3)));
        assert!(!store.undecided.load(Ordering::SeqCst));
        assert_eq!(decisions(&store), 1, "the read waited for a durable decision");

        store.undecided.store(true, Ordering::SeqCst);
        store.write(|tx| tx.put_meta(&meta(4))).unwrap();
        assert_eq!(decisions(&store), 2);
        assert_eq!(store.read(|tx| Ok::<_, StoreFault>(tx.meta()?.map(|m| m.generation))), Ok(Some(4)));
        assert_eq!(decisions(&store), 2, "decided once");
    }

    /// If the decision cannot commit, transactions are refused `Unavailable` and nothing runs.
    #[test]
    fn transactions_are_refused_while_the_decision_fails() {
        let dir = tempfile::tempdir().unwrap();
        let store = SqliteStore::create(&dir.path().join("state.db")).unwrap();
        store.undecided.store(true, Ordering::SeqCst);
        // Another connection holds the write lock past the busy timeout's reach: shorten it.
        store.writer().conn.busy_timeout(std::time::Duration::from_millis(10)).unwrap();
        let blocker = Connection::open(store.path().unwrap()).unwrap();
        blocker.execute_batch("BEGIN IMMEDIATE").unwrap();
        let mut ran = false;
        let result = store.read(|_| {
            ran = true;
            Ok::<_, StoreFault>(())
        });
        assert!(matches!(result, Err(TxError::Unavailable(_))), "{result:?}");
        assert!(!ran);
        blocker.execute_batch("ROLLBACK").unwrap();
        // The writer was marked for reopening; the reopened one decides.
        assert_eq!(store.read(|_| Ok::<_, StoreFault>(1)), Ok(1));
        assert_eq!(decisions(&store), 1);
    }
}
