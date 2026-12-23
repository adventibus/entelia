//! The Entelia Store contract (`docs/spec/store.md`) on SQLite (`docs/spec/store-sqlite.md`).
//!
//! One writer connection behind a mutex runs every write transaction, so
//! write transactions are serial in real-time order (the file store lets concurrent ones share a
//! `COMMIT`, §3.1); read transactions run on a small pool of
//! WAL readers and see the last commit before they start. Everything here is product-specific
//! and invisible to the Engine.

mod access;
mod chunks;
mod group;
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
    /// Held while a segment is archived or unreferenced files are collected (§4.3), with the
    /// file lock that excludes other processes ([`ArchiveLock`]).
    archiving: Mutex<()>,
    /// Group commit of the file store's write transactions (§3.1).
    group: group::Group,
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
    /// The open group-commit batch (§3.1); `None` while no transaction is open. Never open with
    /// `reopen` set.
    batch: Option<group::Batch>,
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

    /// Opens an existing store file; refuses another schema version, and a store whose rows that
    /// decide access are damaged, missing or not the last written (§4.9).
    pub fn open(path: &Path) -> Result<Self, OpenError> {
        schema::check_known(path)?;
        let conn = schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE)?;
        // One name for the files beside the store, whatever link each instance opened it by.
        let path = &real(path)?;
        let old = schema::version(&conn)?;
        if (1..schema::VERSION).contains(&old) {
            // The way back to an older build: a copy taken before the upgrade, while nothing
            // has used the upgraded store yet (store-sqlite.md §4.1).
            copy_before_upgrade(&conn, path, old)?;
            schema::upgrade(&conn)?;
        }
        schema::check_version(&conn)?;
        check_access(&conn)?;
        let readers = (0..READERS)
            .map(|_| schema::connect(path, OpenFlags::SQLITE_OPEN_READ_ONLY))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            writer: Mutex::new(Writer { conn, reopen: false, batch: None }),
            readers: Some(Pool {
                slots: Mutex::new(Slots { idle: readers, missing: 0 }),
                available: Condvar::new(),
            }),
            path: Some(path.to_path_buf()),
            undecided: AtomicBool::new(false),
            archiving: Mutex::new(()),
            group: group::Group::default(),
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
        schema::check_known(source)?;
        let conn = schema::connect(source, OpenFlags::SQLITE_OPEN_READ_ONLY)?;
        let source = &real(source)?;
        schema::check_version(&conn)?;
        // A backup reads the store, so an undecided commit is decided first (§3.2).
        if undecided_dir(source).try_exists().unwrap_or(true) {
            drop(Self::open(source)?.ready_writer().map_err(OpenError)?);
        }
        // No segment file is collected while the copy and its files are taken (§4.3).
        let _files = ArchiveLock::take(source).map_err(OpenError)?;
        // The segments the copy names (§4.3): immutable, and never removed while a row names them.
        // They are copied before the copy takes its name, so `dest` is never a partial backup.
        let segments = |copy: &Path| -> Result<(), OpenError> {
            let copy = Connection::open_with_flags(copy, OpenFlags::SQLITE_OPEN_READ_ONLY)?;
            let files: Vec<String> = copy
                .prepare("SELECT file FROM segment")?
                .query_map([], |r| r.get(0))?
                .collect::<Result<_, _>>()?;
            if files.is_empty() {
                return Ok(());
            }
            let (from, to) = (archive_dir(source), archive_dir(dest));
            segments::create_dir(&to).map_err(|e| OpenError(format!("{}: {e}", to.display())))?;
            for file in files {
                let target = to.join(&file);
                std::fs::copy(from.join(&file), &target)
                    .and_then(|_| std::fs::File::open(&target)?.sync_all())
                    .map_err(|e| OpenError(format!("segment {file}: {e}")))?;
            }
            std::fs::File::open(&to)
                .and_then(|d| d.sync_all())
                .map_err(|e| OpenError(format!("{}: {e}", to.display())))
        };
        copy_into(&conn, dest, segments)
    }

    /// A store in memory, for tests: the same schema and code paths on one connection.
    pub fn memory() -> Result<Self, OpenError> {
        let conn = Connection::open_in_memory()?;
        schema::configure(&conn)?;
        schema::create(&conn)?;
        Ok(Self {
            writer: Mutex::new(Writer { conn, reopen: false, batch: None }),
            readers: None,
            path: None,
            undecided: AtomicBool::new(false),
            archiving: Mutex::new(()),
            group: group::Group::default(),
        })
    }

    /// Archives the oldest records still in the store (§4.3): up to `max_records` from the first
    /// one, none past `upto` (the caller's sealed bound: at or below its latest checkpoint).
    /// The segment file is written, synced and read back before one write transaction replaces
    /// the rows by the segment's row; a truncation in between leaves the rows and the file is
    /// removed. Returns the range archived, or none. The logical journal does not change.
    pub fn archive(&self, upto: u64, max_records: u64) -> Result<Option<(u64, u64)>, ArchiveError> {
        let _one = self.archiving.lock().unwrap_or_else(|p| p.into_inner());
        let Some(path) = self.path.as_deref() else { return Ok(None) };
        let _files = ArchiveLock::take(path).map_err(ArchiveError)?;
        let dir = archive_dir(path);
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
            let block = self.read(|tx: &SqliteTx<'_>| {
                let (mut rows, mut bytes) = (Vec::new(), 0);
                for index in at..=last {
                    for row in tx.archived_rows(index, index)? {
                        bytes += row.steps.len() + row.decl.as_ref().map_or(0, Vec::len);
                        rows.push(row);
                    }
                    if bytes >= segments::BLOCK_BYTES {
                        break;
                    }
                }
                Ok::<_, StoreFault>(rows)
            });
            let written = block.map_err(archive_error).and_then(|rows| {
                let same: Vec<_> = rows.iter().map(|r| (r.index, r.generation)).collect();
                if same.is_empty() || !range[(at - lo) as usize..].starts_with(&same) {
                    return Err(ArchiveError("the records changed while they were archived".into()));
                }
                writer.block(&rows).map_err(archive_error)?;
                Ok(at + same.len() as u64)
            });
            match written {
                Ok(next) => at = next,
                Err(e) => {
                    writer.abandon();
                    return Err(e);
                }
            }
        }
        let (file, sha) = writer.finish().map_err(archive_error)?;
        let checked = segments::check(&file, lo).map_err(archive_error).and_then(|checked| {
            if checked == sha {
                Ok(())
            } else {
                Err(ArchiveError(format!("{name} does not read back as written")))
            }
        });
        if let Err(e) = checked {
            let _ = std::fs::remove_file(&file); // no row was ever given its name
            return Err(e);
        }
        let installed = self.write(|tx: &mut SqliteTx<'_>| tx.install_segment(&range, &name, &sha));
        match installed.map_err(archive_error) {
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
    /// The files are checked inside the read transaction that names them, so a collection cannot
    /// remove one meanwhile (§4.3).
    pub fn check_archive(&self) -> Result<usize, ArchiveError> {
        let Some(dir) = self.path.as_deref().map(archive_dir) else { return Ok(0) };
        let checked = self.read(|tx: &SqliteTx<'_>| {
            let named = tx.segment_files()?;
            for (lo, file, sha) in &named {
                if segments::check(&dir.join(file), *lo)?.as_slice() != sha.as_slice() {
                    return Ok(Err(ArchiveError(format!("{file}: its checksum is not its row's"))));
                }
            }
            Ok::<_, StoreFault>(Ok(named.len()))
        });
        checked.map_err(archive_error)?
    }

    /// Checks every receipt, input and output row against its digest (§4.7, §5.2), and every row
    /// that decides access, none missing and none older than the last written (§4.9): the rows that
    /// the Engine's `verify` does not derive from the journal. Returns the number of rows checked.
    pub fn check_rows(&self) -> Result<u64, ArchiveError> {
        self.read(|tx: &SqliteTx<'_>| tx.check_rows()).map_err(archive_error)
    }

    /// Removes the archive's files that no segment row names: archives interrupted before their
    /// transaction, and segments a forget released (§4.4). Returns the files removed.
    ///
    /// A read transaction that started before the row naming a file was deleted still sees the
    /// row, and reads the file. So no file is removed until no read transaction older than this
    /// collection's own remains, in any process (§4.3): see [`no_older_snapshot`].
    ///
    /// Nor on the word of a state a recovery could change: a process killed inside the `COMMIT`
    /// that names a file leaves its frames written but not counted, with no mark (it never
    /// answered). The row reads absent, and a later recovery finds it. So a deciding transaction
    /// comes before the listing: a row absent after it stays absent.
    pub fn collect_archive(&self) -> Result<usize, ArchiveError> {
        let _one = self.archiving.lock().unwrap_or_else(|p| p.into_inner());
        let Some(path) = self.path.as_deref() else { return Ok(0) };
        let _files = ArchiveLock::take(path).map_err(ArchiveError)?;
        let dir = archive_dir(path);
        let unreferenced = || {
            let named = self.read(|tx: &SqliteTx<'_>| tx.segment_files()).map_err(archive_error)?;
            let names: Vec<String> = named.into_iter().map(|(_, f, _)| f).collect();
            segments::unreferenced(&dir, &names).map_err(archive_error)
        };
        if unreferenced()?.is_empty() {
            return Ok(0);
        }
        self.settle(&mut self.writer()).map_err(ArchiveError)?;
        let stale = unreferenced()?;
        no_older_snapshot(path).map_err(ArchiveError)?;
        for path in &stale {
            std::fs::remove_file(path).map_err(archive_error)?;
        }
        Ok(stale.len())
    }

    /// The database file, or `None` in memory.
    pub fn path(&self) -> Option<&Path> {
        self.path.as_deref()
    }

    /// Batches transactions run, and `COMMIT`s that made them durable (§3.1).
    pub fn group_commits(&self) -> (u64, u64) {
        use std::sync::atomic::Ordering::Relaxed;
        (self.group.transactions.load(Relaxed), self.group.commits.load(Relaxed))
    }

    /// Threads waiting for the writer connection, and members of the open batch (0: none open), as
    /// they are now (§3.1; tests and measurements).
    pub fn group_now(&self) -> (usize, usize) {
        (self.group.waiting.load(Ordering::SeqCst), self.group.members.load(Ordering::SeqCst))
    }

    /// One write transaction as a member of a group-commit batch (§3.1): `f` runs once, in a
    /// savepoint of the batch's transaction, after the members before it; the answer is given
    /// after the batch's `COMMIT`.
    fn write_grouped<T, E: From<StoreFault>>(
        &self,
        f: impl FnOnce(&mut SqliteTx<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        self.group.waiting.fetch_add(1, Ordering::SeqCst);
        let writer = self.ready_writer();
        self.group.waiting.fetch_sub(1, Ordering::SeqCst);
        let mut writer = writer.map_err(TxError::Unavailable)?;
        let id = match &mut writer.batch {
            Some(batch) => {
                batch.size += 1;
                self.group.members.store(batch.size, Ordering::SeqCst);
                batch.id
            }
            None => {
                let begun = writer.conn.execute_batch("BEGIN IMMEDIATE").and_then(|()| {
                    writer.conn.query_row("PRAGMA application_id", [], |row| row.get::<_, i64>(0))
                });
                let decisions = match begun {
                    Ok(decisions) => decisions,
                    Err(error) => {
                        writer.reopen |= !rollback(&writer.conn);
                        return Err(from_fault(tx::sql(error)));
                    }
                };
                let id = self.group.open();
                writer.batch = Some(group::Batch { id, size: 1, decisions });
                self.group.members.store(1, Ordering::SeqCst);
                id
            }
        };
        // A panic in `f` ends the whole batch, rolled back: every member answers `Unavailable`.
        let mut abort = AbortOnUnwind { writer: &mut writer, group: &self.group, armed: true };
        let own = member(&abort.writer.conn, f);
        abort.armed = false;
        drop(abort);
        let own = match own {
            Ok(own) => own,
            Err(message) => {
                // a savepoint could not be released or rolled back: the batch is rolled back
                self.abort_batch(&mut writer, &message);
                Err(TxError::Unavailable(message))
            }
        };
        // Left open only while another writer is waiting to join, and not full.
        let full = writer.batch.as_ref().is_none_or(|b| b.size >= group::MAX_BATCH);
        if full || self.group.waiting.load(Ordering::SeqCst) == 0 {
            self.commit_batch(&mut writer);
        }
        drop(writer);
        // Wait for the batch to end; commit it if it was left open with no member to come.
        loop {
            if let Some(how) = self.group.collect(id) {
                return answer(own, how);
            }
            self.group.wait(id);
            let mut writer = match self.writer.try_lock() {
                Ok(writer) => writer,
                Err(std::sync::TryLockError::Poisoned(p)) => p.into_inner(),
                Err(std::sync::TryLockError::WouldBlock) => continue,
            };
            if writer.batch.as_ref().is_some_and(|b| b.id == id) {
                self.commit_batch(&mut writer);
            }
        }
    }

    /// Commits the open batch, if any, and records how it ended.
    fn commit_batch(&self, writer: &mut Writer) {
        let Some(batch) = writer.batch.take() else { return };
        let how = match writer.conn.execute_batch("COMMIT") {
            Ok(()) => group::Finished::Committed,
            Err(error) => {
                let message = error.to_string();
                let code = error.sqlite_error_code();
                let clean = rollback(&writer.conn);
                match code {
                    Some(ErrorCode::DatabaseBusy | ErrorCode::DatabaseLocked) => {
                        writer.reopen |= !clean;
                        group::Finished::Unavailable(message)
                    }
                    Some(ErrorCode::ConstraintViolation) => {
                        writer.reopen |= !clean;
                        group::Finished::Corrupt(format!("constraint at commit: {message}"))
                    }
                    _ => {
                        // Before any member answers: no later transaction runs until decided, in
                        // this instance or any other (§3.2). Decided now if it can be.
                        writer.reopen = true;
                        self.undecided.store(true, Ordering::SeqCst);
                        self.mark_undecided(batch.decisions);
                        let _ = self.prepare(writer);
                        group::Finished::Indeterminate(message)
                    }
                }
            }
        };
        self.group.finish(batch.id, batch.size, how);
    }

    /// Rolls the open batch back; every member answers `Unavailable`.
    fn abort_batch(&self, writer: &mut Writer, message: &str) {
        writer.reopen |= !rollback(&writer.conn);
        if let Some(batch) = writer.batch.take() {
            self.group.finish(batch.id, batch.size, group::Finished::Unavailable(message.into()));
        }
    }

    fn writer(&self) -> MutexGuard<'_, Writer> {
        self.writer.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// The writer, reopened if it must be, with any undecided commit decided.
    fn ready_writer(&self) -> Result<MutexGuard<'_, Writer>, String> {
        let mut writer = self.writer();
        self.prepare(&mut writer)?;
        Ok(writer)
    }

    /// Reopens the writer if it must be, and decides any undecided commit. With another
    /// instance's commit undecided, a batch open on this connection is committed first: a decision
    /// is a transaction of its own, and the next transaction may not join a batch that has not
    /// decided (one whose members were all refused writes nothing, so it decides nothing).
    fn prepare(&self, writer: &mut Writer) -> Result<(), String> {
        if self.must_decide() {
            return self.settle(writer);
        }
        self.reopen(writer)
    }

    /// Ends the open batch, if any, then commits a deciding transaction (§3).
    fn settle(&self, writer: &mut Writer) -> Result<(), String> {
        self.commit_batch(writer);
        self.reopen(writer)?;
        self.decide(writer)
    }

    /// Replaces the writer's connection if it must be. No batch is open then.
    fn reopen(&self, writer: &mut Writer) -> Result<(), String> {
        if writer.reopen {
            let Some(path) = &self.path else {
                return Err("the in-memory store's connection failed".into());
            };
            let conn = schema::connect(path, OpenFlags::SQLITE_OPEN_READ_WRITE).map_err(|e| e.0)?;
            debug_assert!(writer.batch.is_none(), "a batch is ended before its connection");
            *writer = Writer { conn, reopen: false, batch: None };
        }
        Ok(())
    }

    /// Whether a commit, of this instance or of any other on the file, may be undecided: this
    /// instance's flag, or a mark in `<store>.undecided` (§3.2). One `stat` per transaction.
    fn must_decide(&self) -> bool {
        self.undecided.load(Ordering::SeqCst)
            || self.path.as_deref().is_some_and(|p| undecided_dir(p).try_exists().unwrap_or(true))
    }

    /// Marks an indeterminate commit for every instance on the file, before any member of its
    /// batch answers (§3.2): a new file `<store>.undecided/<decisions>-…`, `decisions` being the
    /// count of decisions when the batch began. A decision that counts past it covers it. If the
    /// mark cannot be made, no member may answer: the commit would stay undecided for the other
    /// instances, which could read it absent while a later recovery finds it. The process then
    /// stops, as a crash would, with the batch unanswered.
    fn mark_undecided(&self, decisions: i64) {
        static MARKS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let Some(path) = self.path.as_deref() else { return };
        let dir = undecided_dir(path);
        let name = format!("{decisions}-{}-{}", std::process::id(), MARKS.fetch_add(1, Ordering::Relaxed));
        let start = std::time::Instant::now();
        loop {
            let made = std::fs::create_dir_all(&dir).and_then(|()| {
                std::fs::OpenOptions::new().write(true).create_new(true).open(dir.join(&name))
            });
            match made {
                Ok(_) => return,
                Err(error) if start.elapsed() > MARK_LIMIT => {
                    eprintln!(
                        "entelia store: an indeterminate commit cannot be marked in {}: {error}; \
                         stopping before any transaction of its batch answers",
                        dir.display()
                    );
                    std::process::abort();
                }
                Err(_) => std::thread::sleep(std::time::Duration::from_millis(20)),
            }
        }
    }

    /// Decides an indeterminate commit, durably: a committed write transaction that
    /// changes nothing logical, only the header's `application_id`, which counts these decisions.
    /// Its WAL frames are written where the undecided commit's frames began (the WAL index never
    /// counted them) and differ from them (page 1 carries the new count), so recovery after a
    /// crash ends at this transaction and never reaches the undecided one: the commit is durably
    /// absent. (If `COMMIT` failed after the WAL index already counted the frames, the commit is
    /// visible, and the fence makes it durably present; the contract allows either.) Until the
    /// fence commits, every transaction is refused `Unavailable`.
    ///
    /// Any instance on the file, in this process or another, can decide, and must before its
    /// next transaction while a mark says a commit may be undecided (§3.2): a read that found
    /// the uncounted frames absent while no one decided could be contradicted by a recovery that
    /// counts them. Its own commits decide too (they are written where the counted WAL ends),
    /// but a reader writes nothing. After a decision, the marks it covers are removed: those made
    /// when the count was below the new one. A mark is only ever removed by its exact name, once
    /// covered, so no mark of a later failure is lost. After a restart, opening runs SQLite's
    /// recovery, which decides before the first transaction.
    fn decide(&self, writer: &mut Writer) -> Result<(), String> {
        let fence = |conn: &Connection| -> rusqlite::Result<i64> {
            conn.execute_batch("BEGIN IMMEDIATE")?;
            let count: i64 = conn.query_row("PRAGMA application_id", [], |row| row.get(0))?;
            let count = (count + 1) % (1 << 31);
            conn.execute_batch(&format!("PRAGMA application_id = {count}; COMMIT;"))?;
            Ok(count)
        };
        match fence(&writer.conn) {
            Ok(count) => {
                self.undecided.store(false, Ordering::SeqCst);
                if let Some(path) = self.path.as_deref() {
                    remove_covered_marks(&undecided_dir(path), count);
                }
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
        if result.is_ok() {
            tx.finish();
        }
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

/// Rolls the open batch back if a member's `f` panics (§3.1).
struct AbortOnUnwind<'a, 'w> {
    writer: &'a mut MutexGuard<'w, Writer>,
    group: &'a group::Group,
    armed: bool,
}

impl Drop for AbortOnUnwind<'_, '_> {
    fn drop(&mut self) {
        if self.armed {
            self.writer.reopen |= !rollback(&self.writer.conn);
            if let Some(batch) = self.writer.batch.take() {
                let how = group::Finished::Unavailable("a transaction of the batch panicked".into());
                // the panicking member never collects
                self.group.finish(batch.id, batch.size - 1, how);
            }
        }
    }
}

/// Runs `f` in a savepoint of the open transaction: released on `Ok`, rolled back otherwise.
/// `Err` (the outer one) when the savepoint itself fails, which ends the batch.
fn member<'c, T, E: From<StoreFault>>(
    conn: &'c Connection,
    f: impl FnOnce(&mut SqliteTx<'c>) -> Result<T, E>,
) -> Result<Result<T, TxError<E>>, String> {
    conn.execute_batch("SAVEPOINT member").map_err(|e| e.to_string())?;
    let mut tx = SqliteTx::new(conn);
    let result = f(&mut tx);
    if result.is_ok() {
        tx.finish();
    }
    let own = match (tx.fault(), result) {
        (Some(fault), _) => Err(from_fault(fault)),
        (None, Err(error)) => Err(TxError::Aborted(error)),
        (None, Ok(value)) => Ok(value),
    };
    let end = if own.is_ok() { "RELEASE member" } else { "ROLLBACK TO member; RELEASE member" };
    conn.execute_batch(end).map_err(|e| e.to_string())?;
    Ok(own)
}

/// A member's answer once its batch has ended. A member whose own transaction was refused wrote
/// nothing; if the batch did not commit, its refusal may rest on writes that are gone, so it
/// answers `Unavailable` (nothing happened, retry) instead.
fn answer<T, E>(own: Result<T, TxError<E>>, how: group::Finished) -> Result<T, TxError<E>> {
    use group::Finished as F;
    match (own, how) {
        (own, F::Committed) => own,
        (Err(TxError::Corrupt(m)), _) => Err(TxError::Corrupt(m)),
        (Ok(_), F::Indeterminate(m)) => Err(TxError::Indeterminate(m)),
        (Ok(_), F::Corrupt(m)) => Err(TxError::Corrupt(m)),
        (_, F::Unavailable(m) | F::Indeterminate(m) | F::Corrupt(m)) => Err(TxError::Unavailable(m)),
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
        // A read never starts while a commit, of any instance, is undecided: deciding takes the
        // writer.
        if self.must_decide() {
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
        if self.path.is_some() {
            return self.write_grouped(|tx| f(tx));
        }
        // The in-memory store serves reads on its writer: no batch is ever left open.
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

/// Copies the version-`old` store beside itself before its upgrade. Another process may open the
/// store for the first time at the same moment (§3.2): a copy whose name it took is written under
/// another, and none is needed once it has upgraded the store, for it took its own before.
fn copy_before_upgrade(conn: &Connection, path: &Path, old: i64) -> Result<(), OpenError> {
    let of_the_old_version = |copy: &Path| -> Result<(), OpenError> {
        let copy = Connection::open_with_flags(copy, OpenFlags::SQLITE_OPEN_READ_ONLY)?;
        match schema::version(&copy)? {
            version if version == old => Ok(()),
            version => Err(OpenError(format!("the store became version {version} meanwhile"))),
        }
    };
    let mut attempts = 0;
    loop {
        attempts += 1;
        let dest = pre_upgrade_copy(path, old);
        let Err(error) = copy_into(conn, &dest, of_the_old_version) else { return Ok(()) };
        if schema::version(conn)? != old {
            return Ok(());
        }
        if attempts == 16 || !dest.exists() {
            return Err(error);
        }
    }
}

/// Checks the rows that decide access (§4.9) in one read transaction.
fn check_access(conn: &Connection) -> Result<(), OpenError> {
    conn.execute_batch("BEGIN")?;
    let checked = access::check(conn);
    rollback(conn);
    checked.map(drop).map_err(|e| OpenError(e.message))
}

/// `VACUUM INTO` a new file `dest`, synced with its directory entry before it is reported done.
/// The copy is written under a temporary name, `<dest>.partial-<process>-<n>`, and takes the name
/// `dest` only once it is whole, synced, and `then` (given the temporary file) has succeeded: a
/// crash, a full disk or a failed write leaves no file named `dest`, only the temporary one if
/// the process was killed. The name is a hard link, which never replaces a file.
fn copy_into(
    conn: &Connection,
    dest: &Path,
    then: impl FnOnce(&Path) -> Result<(), OpenError>,
) -> Result<(), OpenError> {
    static COPIES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    if dest.exists() {
        return Err(OpenError(format!("{} exists", dest.display())));
    }
    let mut partial = dest.as_os_str().to_owned();
    partial.push(format!(".partial-{}-{}", std::process::id(), COPIES.fetch_add(1, Ordering::Relaxed)));
    let partial = PathBuf::from(partial);
    let name = partial.to_str().ok_or_else(|| OpenError(format!("{} is not UTF-8", dest.display())))?;
    let sync = |path: &Path| std::fs::File::open(path).and_then(|f| f.sync_all());
    let dir = dest.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let copied = (|| {
        conn.execute("VACUUM INTO ?1", [name])?;
        sync(&partial).map_err(|e| OpenError(format!("cannot sync {}: {e}", partial.display())))?;
        then(&partial)?;
        std::fs::hard_link(&partial, dest).map_err(|e| OpenError(format!("{}: {e}", dest.display())))?;
        if cfg!(unix) {
            sync(dir).map_err(|e| OpenError(format!("cannot sync {}: {e}", dir.display())))?;
        }
        Ok(())
    })();
    for leftover in ["", "-journal"] {
        let mut file = partial.as_os_str().to_owned();
        file.push(leftover);
        let _ = std::fs::remove_file(PathBuf::from(file));
    }
    copied
}

/// Returns once no read transaction of the store, in any process, sees a state older than the
/// last commit before the call: then a file that no row of that state names is read by no one
/// (§4.3). SQLite's `wal_checkpoint(FULL)` succeeds only when every reader reads the latest
/// state (a reader of an older one holds the WAL frames, or the database pages, it reads). Each
/// attempt waits for readers briefly, so writers, which wait for a pending checkpoint, are held
/// back only that long; after [`OLD_READ_LIMIT`] it gives up and nothing is removed.
fn no_older_snapshot(store: &Path) -> Result<(), String> {
    let conn = schema::connect(store, OpenFlags::SQLITE_OPEN_READ_WRITE).map_err(|e| e.0)?;
    conn.busy_timeout(std::time::Duration::from_millis(20)).map_err(|e| e.to_string())?;
    let start = std::time::Instant::now();
    loop {
        let busy: i64 =
            conn.query_row("PRAGMA wal_checkpoint(FULL)", [], |row| row.get(0)).map_err(|e| e.to_string())?;
        if busy == 0 {
            return Ok(());
        }
        if start.elapsed() > OLD_READ_LIMIT {
            return Err("a read transaction that may read the released segments is still open; \
                        nothing was collected, collect again later"
                .into());
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

/// `<store>.undecided`: one empty file per indeterminate commit not yet known to be decided,
/// named `<decisions>-<process>-<n>` (§3.2).
fn undecided_dir(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".undecided");
    PathBuf::from(name)
}

/// Removes the marks a decision that brought the count to `count` covers, then the directory if
/// it is empty (another failure may have just made it again: then it stays).
fn remove_covered_marks(dir: &Path, count: i64) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let made_at = name.to_str().and_then(|n| n.split('-').next()).and_then(|c| c.parse::<i64>().ok());
        if made_at.is_some_and(|c| c < count) {
            let _ = std::fs::remove_file(entry.path());
        }
    }
    let _ = std::fs::remove_dir(dir);
}

/// How long an indeterminate commit's mark is retried before the process stops.
const MARK_LIMIT: std::time::Duration = std::time::Duration::from_secs(10);

/// How long a collection waits for older read transactions to end.
const OLD_READ_LIMIT: std::time::Duration = std::time::Duration::from_secs(60);

/// `<store>.archive`: the directory of a file store's archived segments (§4.3).
/// Held while segment files are written, collected or copied (§4.3), by every process that uses
/// the store: an exclusive transaction on a small SQLite file beside it, `<store>.archive-lock`.
/// SQLite's file locks exclude other processes and other connections of this one, and end when
/// the holder ends, even killed. The file holds nothing.
struct ArchiveLock(#[allow(dead_code)] Connection);

impl ArchiveLock {
    fn take(store: &Path) -> Result<Self, String> {
        let mut name = store.as_os_str().to_owned();
        name.push(".archive-lock");
        let conn = Connection::open(PathBuf::from(name)).map_err(|e| e.to_string())?;
        conn.busy_timeout(std::time::Duration::from_secs(600)).map_err(|e| e.to_string())?;
        conn.execute_batch("BEGIN EXCLUSIVE").map_err(|e| format!("the archive lock: {e}"))?;
        Ok(Self(conn))
    }
}

/// The store file's own path, links resolved.
fn real(path: &Path) -> Result<PathBuf, OpenError> {
    path.canonicalize().map_err(|e| OpenError(format!("{}: {e}", path.display())))
}

fn archive_dir(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".archive");
    PathBuf::from(name)
}

/// `<store>.v<old>-<seconds since the epoch>`, or with `-<n>` added if that exists (an attempt in
/// the same second): a new name for each upgrade attempt.
fn pre_upgrade_copy(path: &Path, old: i64) -> PathBuf {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
    let mut name = path.as_os_str().to_owned();
    name.push(format!(".v{old}-{now}"));
    let first = PathBuf::from(&name);
    (1..)
        .map(|n| if n == 1 { first.clone() } else { PathBuf::from(format!("{}-{n}", first.display())) })
        .find(|candidate| !candidate.exists())
        .expect("a free name")
}

#[cfg(test)]
mod tests {
    use super::*;
    use entelia_engine::store::{LogicalWrite, Meta, ReadTx};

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

    /// A kept statement is compiled once, whatever is bound to it (`schema::configure`): the three
    /// of every activation that SQLite would otherwise compile again for each value.
    #[test]
    fn a_new_value_compiles_no_statement_again() {
        let store = SqliteStore::memory().unwrap();
        let writer = store.writer();
        for query in [tx::right_of(), tx::channels_of(), tx::undelayed()] {
            let mut statement = writer.conn.prepare(&query).unwrap();
            for value in [1, 2, 3] {
                let mut rows = statement.query([value]).unwrap();
                while rows.next().unwrap().is_some() {}
            }
            let again = statement.get_status(rusqlite::StatementStatus::RePrepare);
            assert_eq!(again, 0, "{query}");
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

    /// Another instance's commit is marked undecided while a batch is open here, left for writers
    /// that wait: the next transaction, a write or a read, ends that batch, then decides. Every
    /// member is answered by its own batch's end. (Deciding inside the open batch rolled it back,
    /// and its members waited forever or were told `Indeterminate`.)
    #[test]
    fn a_mark_made_while_a_batch_is_open_does_not_break_the_batch() {
        use std::sync::{Arc, mpsc};
        for round in 0..50u64 {
            let dir = tempfile::tempdir().unwrap();
            let store = Arc::new(SqliteStore::create(&dir.path().join("state.db")).unwrap());
            store.write(|tx| tx.put_meta(&meta(1))).unwrap();
            let (answers, answered) = mpsc::channel();
            let (begun, started) = mpsc::channel();
            let (first, answer) = (store.clone(), answers.clone());
            std::thread::spawn(move || {
                let result = first.write(|tx| {
                    begun.send(()).unwrap();
                    while first.group.waiting.load(Ordering::SeqCst) == 0 {
                        std::thread::yield_now();
                    }
                    first.mark_undecided(0);
                    tx.put_meta(&meta(2))
                });
                answer.send(result).unwrap();
            });
            started.recv().unwrap();
            for k in 0..4 {
                let (store, answer) = (store.clone(), answers.clone());
                std::thread::spawn(move || {
                    let result = if k == 0 || (k + round) % 2 == 0 {
                        store.write(|tx| tx.meta().map(drop))
                    } else {
                        store.read(|tx| tx.meta().map(drop))
                    };
                    answer.send(result).unwrap();
                });
            }
            for _ in 0..5 {
                let result = answered.recv_timeout(std::time::Duration::from_secs(20));
                assert_eq!(result, Ok(Ok(())), "round {round}: every transaction is answered applied");
            }
            assert!(!undecided_dir(store.path().unwrap()).exists(), "decided");
            assert!(decisions(&store) > 0);
            let read = store.read(|tx| Ok::<_, StoreFault>(tx.meta()?.map(|m| m.generation)));
            assert_eq!(read, Ok(Some(2)));
        }
    }

    /// Instances that open one store by different names share the files beside it.
    #[cfg(unix)]
    #[test]
    fn a_store_opened_through_a_link_uses_the_same_companion_files() {
        let dir = tempfile::tempdir().unwrap();
        let (file, link) = (dir.path().join("state.db"), dir.path().join("link.db"));
        let store = SqliteStore::create(&file).unwrap();
        std::os::unix::fs::symlink(&file, &link).unwrap();
        let linked = SqliteStore::open(&link).unwrap();
        assert_eq!(linked.path(), store.path());
        store.mark_undecided(0);
        assert!(linked.must_decide());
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
