//! Connection settings (`store-sqlite.md` §2), schema version 9 (§4) and the upgrades from 1–8.

use std::path::Path;

use rusqlite::{Connection, OpenFlags};

use crate::OpenError;

/// `PRAGMA user_version` of this schema.
pub const VERSION: i64 = 9;

/// Opens a connection to a file store with the settings of §2.
pub fn connect(path: &Path, flags: OpenFlags) -> Result<Connection, OpenError> {
    let conn = Connection::open_with_flags(path, flags | OpenFlags::SQLITE_OPEN_NO_MUTEX)?;
    configure(&conn)?;
    if !flags.contains(OpenFlags::SQLITE_OPEN_READ_ONLY) {
        // WAL is a property of the file; a writer sets it, readers find it.
        let mode: String = conn.query_row("PRAGMA journal_mode = WAL", [], |row| row.get(0))?;
        if mode != "wal" {
            return Err(OpenError(format!("journal_mode is {mode}, not wal")));
        }
    }
    Ok(conn)
}

/// Refuses a file whose schema version this build does not know, newer or none at all, before
/// anything is written to it (SQ-3): not the journal mode, and not the pending frames of its WAL,
/// which closing the last connection would otherwise move into the file.
pub fn check_known(path: &Path) -> Result<(), OpenError> {
    let mut wal = path.as_os_str().to_owned();
    wal.push("-wal");
    let pending = std::fs::metadata(wal).is_ok_and(|m| m.len() > 0);
    let flags = OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let conn = Connection::open_with_flags(path, flags)?;
    conn.busy_timeout(std::time::Duration::from_millis(5000))?;
    conn.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, pending)?;
    match version(&conn)? {
        1..=VERSION => Ok(()),
        other => Err(OpenError(format!(
            "schema version {other}: this build reads versions 1 to {VERSION}; the store is left unchanged"
        ))),
    }
}

/// The per-connection settings of §2 other than the journal mode.
pub fn configure(conn: &Connection) -> Result<(), OpenError> {
    conn.execute_batch(
        "PRAGMA synchronous = FULL;
         PRAGMA foreign_keys = ON;
         PRAGMA trusted_schema = OFF;",
    )?;
    conn.busy_timeout(std::time::Duration::from_millis(5000))?;
    // More than the statements this crate has: one commit uses about twenty in turn, and a cache
    // that holds fewer than a commit uses prepares each of them again every time.
    conn.set_prepared_statement_cache_capacity(128);
    // Without this, SQLite compiles some kept statements again for every new bound value, in case
    // another plan suits it better: the right of an executor, its channels, the offered page. That was
    // a third of the Engine's CPU time, most of it under the write lock. No query here needs a bound
    // value to choose its index: each names the condition of the partial index it is for.
    conn.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_ENABLE_QPSG, true)?;
    Ok(())
}

/// Upgrades a version-1 store to version 2 in one transaction: offer classes (engine.md §7.1),
/// physical metadata the Engine fills in when it opens the store. Any other version is left
/// to [`check_version`].
/// The database's schema version (`PRAGMA user_version`).
pub fn version(conn: &Connection) -> Result<i64, OpenError> {
    Ok(conn.query_row("PRAGMA user_version", [], |row| row.get(0))?)
}

pub fn upgrade(conn: &Connection) -> Result<(), OpenError> {
    if version(conn)? == 1 {
        upgrade_1(conn)?;
    }
    if version(conn)? == 2 {
        // §4.2: chunked steps; existing records stay as they are (`steps_form = 0`).
        conn.execute_batch(&format!(
            "BEGIN IMMEDIATE;
             ALTER TABLE record ADD COLUMN steps_form INTEGER NOT NULL DEFAULT 0 CHECK (steps_form IN (0, 1));
             {CHUNK}
             PRAGMA user_version = 3;
             COMMIT;"
        ))?;
    }
    if version(conn)? == 3 {
        // §4.3: archived segments; nothing is archived yet.
        conn.execute_batch(&format!("BEGIN IMMEDIATE; {SEGMENT} PRAGMA user_version = 4; COMMIT;"))?;
    }
    if version(conn)? == 4 {
        // §4.4: the horizon; nothing is forgotten yet, no output acknowledged.
        conn.execute_batch(&format!("BEGIN IMMEDIATE; {HORIZON} PRAGMA user_version = 5; COMMIT;"))?;
    }
    if version(conn)? == 5 {
        // §4.5: fenced inputs; every existing input is unfenced.
        conn.execute_batch(&format!("BEGIN IMMEDIATE; {FENCE} PRAGMA user_version = 6; COMMIT;"))?;
    }
    if version(conn)? == 6 {
        upgrade_6(conn)?;
    }
    if version(conn)? == 7 {
        upgrade_7(conn)?;
    }
    if version(conn)? == 8 {
        upgrade_8(conn)?;
    }
    Ok(())
}

/// §4.8, §4.9: Worker credentials, none yet, and every held right was acquired under the
/// unrestricted token (`credential` NULL); every right and exposure row carries a digest, and the
/// `access` row says which rows there are. The upgrade computes them from the rows as they are. It
/// is refused, and nothing is changed, if the meta row differs from its digest or the rights do not
/// agree with it and with their executors: those rows cannot be what the old build wrote.
fn upgrade_8(conn: &Connection) -> Result<(), OpenError> {
    conn.execute_batch("BEGIN IMMEDIATE;")?;
    let added = (|| -> Result<(), OpenError> {
        // Another process may have upgraded the store since its version was read (§3.2).
        if version(conn)? != 8 {
            return Ok(());
        }
        conn.execute_batch(CREDENTIALS)?;
        conn.execute_batch(ACCESS)?;
        seal_access(conn).map_err(|e| {
            OpenError(format!(
                "upgrade to schema 9 refused: {}; the store stays at version 8, unchanged",
                e.message
            ))
        })?;
        conn.execute_batch("PRAGMA user_version = 9;")?;
        Ok(())
    })();
    match added {
        Ok(()) => conn.execute_batch("COMMIT;")?,
        // As in `upgrade_7`.
        Err(_) => drop(conn.execute_batch("ROLLBACK;")),
    }
    added
}

/// Writes the digest of every right and exposure row, each executor's record of its right, and the
/// `access` row (§4.9).
fn seal_access(conn: &Connection) -> Result<(), entelia_engine::store::StoreFault> {
    use crate::access::{Root, Set, position};
    use crate::tx::{RightFields, exposure_digest, right_digest, sql};
    use entelia_engine::store::StoreFault;
    crate::tx::checked_meta(conn)?;
    let mut root = Root { position: position(conn)?, ..Root::default() };
    let query = r#"SELECT count(*) FROM executor e
                   WHERE has_right <> EXISTS (SELECT 1 FROM "right" r WHERE r.cre = e.cre)"#;
    let wrong: i64 = conn.query_row(query, [], |r| r.get(0)).map_err(sql)?;
    if wrong > 0 {
        return Err(StoreFault::corrupt(format!("{wrong} executors disagree with the rights held")));
    }
    let rights: Vec<RightFields> = conn
        .prepare(r#"SELECT cre, worker, x, n, view, observed_at, lease_expires FROM "right""#)
        .map_err(sql)?
        .query_map([], |r| {
            Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?, r.get(6)?, None))
        })
        .map_err(sql)?
        .collect::<Result<_, _>>()
        .map_err(sql)?;
    for right in rights {
        let (cre, x, next_right) = (&right.0, right.2, root.position.2);
        if x >= next_right {
            return Err(StoreFault::corrupt(format!(
                "the right {x} of {cre} was never issued (next: {next_right})"
            )));
        }
        let digest = right_digest(&right);
        conn.execute(r#"UPDATE "right" SET digest = ?2 WHERE cre = ?1"#, rusqlite::params![cre, digest])
            .map_err(sql)?;
        conn.execute("UPDATE executor SET right_digest = ?2 WHERE cre = ?1", rusqlite::params![cre, digest])
            .map_err(sql)?;
        root.change(Set::Rights, None, Some(&digest));
    }
    let exposures: Vec<(String, String)> = conn
        .prepare("SELECT alias, cre FROM exposure")
        .map_err(sql)?
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .map_err(sql)?
        .collect::<Result<_, _>>()
        .map_err(sql)?;
    for (alias, cre) in exposures {
        let digest = exposure_digest(&alias, &cre);
        conn.execute("UPDATE exposure SET digest = ?2 WHERE alias = ?1", rusqlite::params![alias, digest])
            .map_err(sql)?;
        root.change(Set::Exposures, None, Some(&digest));
    }
    root.write(conn)
}

/// §4.7: every record row, the meta row, and every receipt, input and output row carry a digest,
/// checked whenever they are read. The upgrade computes them from the rows as they are, in one
/// transaction: each record's steps read from their chunks, each chunk checked against its key; a
/// chunk that differs refuses the upgrade and nothing is changed.
fn upgrade_7(conn: &Connection) -> Result<(), OpenError> {
    use entelia_engine::store::StoreFault;
    conn.execute_batch("BEGIN IMMEDIATE;")?;
    let sealed = (|| -> Result<(), OpenError> {
        // Another process may have upgraded the store since its version was read (§3.2).
        if version(conn)? != 7 {
            return Ok(());
        }
        conn.execute_batch(DIGEST)?;
        let fault = |e: StoreFault| {
            OpenError(format!(
                "upgrade to schema 8 refused: {}; the store stays at version 7, unchanged",
                e.message
            ))
        };
        let indexes: Vec<i64> = conn
            .prepare("SELECT idx FROM record ORDER BY idx")?
            .query_map([], |r| r.get(0))?
            .collect::<Result<_, _>>()?;
        for index in indexes {
            let query = format!("SELECT {} FROM record WHERE idx = ?1", crate::tx::RECORD);
            let raw = conn.query_row(&query, [index], crate::tx::raw_record)?;
            let (record, _) = crate::tx::stored_record(conn, raw).map_err(fault)?;
            let digest = crate::segments::digest(&record);
            conn.execute(
                "UPDATE record SET digest = ?1 WHERE idx = ?2",
                rusqlite::params![digest.as_slice(), index],
            )?;
        }
        seal_rows(conn)?;
        if let Some((meta, _)) = crate::tx::meta_row(conn).map_err(fault)? {
            conn.execute("UPDATE meta SET digest = ?1", [crate::tx::meta_digest(&meta)])?;
        }
        conn.execute_batch("PRAGMA user_version = 8;")?;
        Ok(())
    })();
    match sealed {
        Ok(()) => conn.execute_batch("COMMIT;")?,
        // The refusal is the error; a failed rollback leaves the transaction to the connection's
        // close, which rolls it back.
        Err(_) => drop(conn.execute_batch("ROLLBACK;")),
    }
    sealed
}

/// Writes the digest of every receipt, input and output row, from the row as it is (§4.7).
fn seal_rows(conn: &Connection) -> Result<(), OpenError> {
    use crate::tx::{input_digest, output_digest, receipt_digest};
    let receipts: Vec<(i64, i64, i64, i64)> = conn
        .prepare("SELECT x, n, idx, generation FROM receipt")?
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))?
        .collect::<Result<_, _>>()?;
    for (x, n, idx, generation) in receipts {
        let digest = receipt_digest(x, n, idx, generation);
        conn.execute(
            "UPDATE receipt SET digest = ?3 WHERE x = ?1 AND n = ?2",
            rusqlite::params![x, n, digest],
        )?;
    }
    let query = "SELECT id, alias, cre, body, submitted, taken_idx, taken_generation, fence FROM input";
    let mut inputs = conn.prepare(query)?;
    let mut rows = inputs.query([])?;
    while let Some(r) = rows.next()? {
        let (id, alias, cre): (i64, String, String) = (r.get(0)?, r.get(1)?, r.get(2)?);
        let body: Vec<u8> = r.get(3)?;
        let digest = input_digest((id, &alias, &cre, &body, r.get(4)?, r.get(5)?, r.get(6)?, r.get(7)?));
        conn.execute("UPDATE input SET digest = ?2 WHERE id = ?1", rusqlite::params![id, digest])?;
    }
    let mut outputs = conn.prepare("SELECT seq, cre, key, body, posted, acked FROM output")?;
    let mut rows = outputs.query([])?;
    while let Some(r) = rows.next()? {
        let (seq, cre, key): (i64, String, String) = (r.get(0)?, r.get(1)?, r.get(2)?);
        let body: Vec<u8> = r.get(3)?;
        let digest = output_digest(seq, &cre, &key, &body, r.get(4)?, r.get(5)?);
        conn.execute("UPDATE output SET digest = ?2 WHERE seq = ?1", rusqlite::params![seq, digest])?;
    }
    Ok(())
}

/// §4.6: checkpoints carry their index and a digest. Checkpoints are derived data: every one but
/// the base is dropped, and later ones are written again as commits go on. The base at the horizon
/// is the only state below the retained records; it is kept only if it matches the meta's
/// `base_digest`, then sealed for its index and its digest recomputed. A missing or changed base
/// refuses the upgrade and nothing is changed.
fn upgrade_6(conn: &Connection) -> Result<(), OpenError> {
    use sha2::{Digest, Sha256};
    conn.execute_batch("BEGIN IMMEDIATE;")?;
    let sealed = (|| -> Result<(), OpenError> {
        // Another process may have upgraded the store since its version was read (§3.2).
        if version(conn)? != 6 {
            return Ok(());
        }
        // A store created and never initialized has no meta row, no base and no checkpoint.
        let (horizon, digest): (i64, Vec<u8>) = conn
            .query_row("SELECT horizon, base_digest FROM meta", [], |row| Ok((row.get(0)?, row.get(1)?)))
            .or_else(
                |e| if e == rusqlite::Error::QueryReturnedNoRows { Ok((0, Vec::new())) } else { Err(e) },
            )?;
        if horizon > 0 {
            let base: Option<Vec<u8>> = conn
                .query_row("SELECT state FROM checkpoint WHERE idx = ?1", [horizon], |row| row.get(0))
                .map(Some)
                .or_else(|e| if e == rusqlite::Error::QueryReturnedNoRows { Ok(None) } else { Err(e) })?;
            let Some(base) = base else {
                return Err(OpenError(format!(
                    "upgrade to schema 7 refused: the base checkpoint at the horizon {horizon} is missing; nothing was changed"
                )));
            };
            if Sha256::digest(&base).as_slice() != digest.as_slice() {
                return Err(OpenError(format!(
                    "upgrade to schema 7 refused: the base checkpoint at the horizon {horizon} differs from its digest; nothing was changed"
                )));
            }
            let index = horizon as u64;
            let base = match entelia_engine::engine::checkpoint_content(index, &base) {
                Ok(_) => base,
                Err(_) => entelia_engine::engine::seal_checkpoint(index, &base),
            };
            conn.execute(
                "UPDATE checkpoint SET state = ?1 WHERE idx = ?2",
                rusqlite::params![base, horizon],
            )?;
            conn.execute("UPDATE meta SET base_digest = ?1", [Sha256::digest(&base).to_vec()])?;
        }
        conn.execute("DELETE FROM checkpoint WHERE idx <> ?1", [horizon])?;
        conn.execute_batch("PRAGMA user_version = 7;")?;
        Ok(())
    })();
    match sealed {
        Ok(()) => conn.execute_batch("COMMIT;")?,
        // The refusal is the error; a failed rollback leaves the transaction to the connection's
        // close, which rolls it back.
        Err(_) => drop(conn.execute_batch("ROLLBACK;")),
    }
    sealed
}

fn upgrade_1(conn: &Connection) -> Result<(), OpenError> {
    conn.execute_batch(
        "BEGIN IMMEDIATE;
             ALTER TABLE meta ADD COLUMN classifier TEXT NOT NULL DEFAULT '';
             ALTER TABLE executor ADD COLUMN class TEXT;
             CREATE INDEX executor_offer_class ON executor (class, offer_key, cre)
               WHERE executable = 1 AND has_right = 0 AND not_before IS NULL AND class IS NOT NULL;
             PRAGMA user_version = 2;
             COMMIT;",
    )?;
    Ok(())
}

/// Refuses a database of another schema version (SQ-3), changing nothing.
pub fn check_version(conn: &Connection) -> Result<(), OpenError> {
    let version: i64 = conn.query_row("PRAGMA user_version", [], |row| row.get(0))?;
    if version != VERSION {
        return Err(OpenError(format!("schema version {version}; this build reads {VERSION}")));
    }
    Ok(())
}

/// Creates schema version 9 in one transaction.
pub fn create(conn: &Connection) -> Result<(), OpenError> {
    conn.execute_batch(&format!(
        "BEGIN IMMEDIATE; {SCHEMA} {CHUNK} {SEGMENT} {HORIZON} {FENCE} {DIGEST} {CREDENTIALS} {ACCESS}"
    ))?;
    crate::access::Root::default().write(conn).map_err(|e| OpenError(e.message))?;
    conn.execute_batch(&format!("PRAGMA user_version = {VERSION}; COMMIT;"))?;
    Ok(())
}

/// Worker credentials (§4.8, engine.md §18): access control, outside the logical state. A row is
/// never deleted: a name and a token digest are used once, ever. `disabled` is when it was disabled
/// (`NULL`: enabled). The classes of a scoped credential are rows of `worker_credential_class`;
/// `scoped = 0`: every class. Each right records the credential it was acquired under (`NULL`: the
/// unrestricted token).
const CREDENTIALS: &str = r#"CREATE TABLE worker_credential (
  name         TEXT    PRIMARY KEY,
  token_sha256 BLOB    NOT NULL UNIQUE CHECK (length(token_sha256) = 32),
  scoped       INTEGER NOT NULL CHECK (scoped IN (0, 1)),
  added        INTEGER NOT NULL,
  disabled     INTEGER,
  digest       BLOB    NOT NULL
) STRICT;
CREATE TABLE worker_credential_class (
  name  TEXT NOT NULL REFERENCES worker_credential (name),
  class TEXT NOT NULL,
  PRIMARY KEY (name, class)
) STRICT, WITHOUT ROWID;
ALTER TABLE "right" ADD COLUMN credential TEXT;
CREATE INDEX right_credential ON "right" (credential) WHERE credential IS NOT NULL;"#;

/// The integrity of the rows that decide access (§4.9): digests of the right and exposure rows
/// (a credential's is in its table), each executor's record of its right's digest (32 zeros: no
/// right), and the one `access` row.
const ACCESS: &str = r#"ALTER TABLE "right" ADD COLUMN digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE exposure ADD COLUMN digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE executor ADD COLUMN right_digest BLOB NOT NULL
  DEFAULT x'0000000000000000000000000000000000000000000000000000000000000000';
CREATE TABLE access (
  id             INTEGER PRIMARY KEY CHECK (id = 1),
  generation     INTEGER NOT NULL,
  journal_length INTEGER NOT NULL,
  next_right     INTEGER NOT NULL,
  credentials    INTEGER NOT NULL,
  credential_sum BLOB    NOT NULL,
  exposures      INTEGER NOT NULL,
  exposure_sum   BLOB    NOT NULL,
  rights         INTEGER NOT NULL,
  right_sum      BLOB    NOT NULL,
  digest         BLOB    NOT NULL
) STRICT;"#;

/// Chunks of stored steps (§4.2), shared by every record that refers to them.
const CHUNK: &str = "CREATE TABLE chunk (
  id    INTEGER PRIMARY KEY,
  h     INTEGER NOT NULL,
  refs  INTEGER NOT NULL CHECK (refs > 0),
  bytes BLOB    NOT NULL
) STRICT;
CREATE INDEX chunk_h ON chunk (h);";

/// Archived segments (§4.3): records `lo ..= hi` are in `file` (under `<store>.archive`), not in
/// `record`. A truncation lowers `hi` (to `lo - 1` when it removes them all); only a
/// forget deletes a row (§4.4), so until then a file a row named stays.
const SEGMENT: &str = "CREATE TABLE segment (
  id      INTEGER PRIMARY KEY,
  lo      INTEGER NOT NULL CHECK (lo > 0),
  hi      INTEGER NOT NULL CHECK (hi >= lo - 1),
  written INTEGER NOT NULL,
  file    TEXT    NOT NULL UNIQUE,
  sha256  BLOB    NOT NULL
) STRICT;
CREATE INDEX segment_lo ON segment (lo);";

/// The horizon (§4.4, engine.md §3.7): the meta fields; the first kept index of an archived
/// segment that straddles the horizon (`NULL`: its `lo`); acknowledged outputs; inputs by the
/// record that took them.
const HORIZON: &str = "ALTER TABLE meta ADD COLUMN horizon INTEGER NOT NULL DEFAULT 0;
ALTER TABLE meta ADD COLUMN base_digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE meta ADD COLUMN x_floor INTEGER NOT NULL DEFAULT 0;
ALTER TABLE meta ADD COLUMN input_floor INTEGER NOT NULL DEFAULT 0;
ALTER TABLE segment ADD COLUMN kept_from INTEGER;
ALTER TABLE output ADD COLUMN acked INTEGER NOT NULL DEFAULT 0 CHECK (acked IN (0, 1));
CREATE INDEX input_taken ON input (taken_idx) WHERE taken_idx IS NOT NULL;
CREATE INDEX receipt_idx ON receipt (idx);";

/// Digests (§4.7): of each record row (the SHA-256 of its record's encoding, as a segment's table
/// holds it), of the meta row (of all its fields), and of each receipt, input and output row (of
/// all its columns).
const DIGEST: &str = "ALTER TABLE record ADD COLUMN digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE meta ADD COLUMN digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE receipt ADD COLUMN digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE input ADD COLUMN digest BLOB NOT NULL DEFAULT x'';
ALTER TABLE output ADD COLUMN digest BLOB NOT NULL DEFAULT x'';";

/// Fenced inputs (§4.5, engine.md §13): the generation an input was submitted for, `NULL` if
/// unfenced.
const FENCE: &str = "ALTER TABLE input ADD COLUMN fence INTEGER;
CREATE INDEX input_offer ON input (cre, fence, id) WHERE taken_idx IS NULL;";

const SCHEMA: &str = r#"
CREATE TABLE meta (
  id             INTEGER PRIMARY KEY CHECK (id = 1),
  format         INTEGER NOT NULL,
  generation     INTEGER NOT NULL,
  journal_length INTEGER NOT NULL,
  next_right     INTEGER NOT NULL,
  next_seq       INTEGER NOT NULL,
  m0             BLOB    NOT NULL,
  classifier     TEXT    NOT NULL DEFAULT ''
) STRICT;

CREATE TABLE executor (
  cre           TEXT    PRIMARY KEY,
  data          BLOB    NOT NULL,
  decl          BLOB,
  executable    INTEGER NOT NULL CHECK (executable IN (0, 1)),
  offer_key     INTEGER,
  not_before    INTEGER,
  sched_state   BLOB    NOT NULL DEFAULT x'',
  touched       INTEGER NOT NULL DEFAULT 0 CHECK (touched IN (0, 1)),
  last_acquired INTEGER,
  has_right     INTEGER NOT NULL DEFAULT 0 CHECK (has_right IN (0, 1)),
  class         TEXT
) STRICT;
CREATE INDEX executor_offer ON executor (offer_key, cre)
  WHERE executable = 1 AND has_right = 0 AND not_before IS NULL;
CREATE INDEX executor_offer_class ON executor (class, offer_key, cre)
  WHERE executable = 1 AND has_right = 0 AND not_before IS NULL AND class IS NOT NULL;
CREATE INDEX executor_delay ON executor (not_before) WHERE not_before IS NOT NULL;

CREATE TABLE channel (
  name        TEXT PRIMARY KEY,
  ref         BLOB NOT NULL,
  plus_owner  TEXT NOT NULL REFERENCES executor (cre) DEFERRABLE INITIALLY DEFERRED,
  plus_h      BLOB NOT NULL,
  minus_owner TEXT NOT NULL REFERENCES executor (cre) DEFERRABLE INITIALLY DEFERRED,
  minus_h     BLOB NOT NULL
) STRICT;
CREATE INDEX channel_plus  ON channel (plus_owner);
CREATE INDEX channel_minus ON channel (minus_owner);

CREATE TABLE "right" (
  cre           TEXT    PRIMARY KEY REFERENCES executor (cre) DEFERRABLE INITIALLY DEFERRED,
  worker        TEXT    NOT NULL,
  x             INTEGER NOT NULL UNIQUE,
  n             INTEGER NOT NULL,
  view          BLOB    NOT NULL,
  observed_at   INTEGER NOT NULL,
  lease_expires INTEGER
) STRICT;
CREATE INDEX right_lease ON "right" (lease_expires) WHERE lease_expires IS NOT NULL;
CREATE INDEX right_worker ON "right" (worker);

CREATE TABLE record (
  idx        INTEGER PRIMARY KEY,
  generation INTEGER NOT NULL,
  actor      TEXT    NOT NULL,
  steps      BLOB    NOT NULL,
  decl       BLOB,
  steps_form INTEGER NOT NULL DEFAULT 0 CHECK (steps_form IN (0, 1))
) STRICT;

CREATE TABLE receipt (
  x          INTEGER NOT NULL,
  n          INTEGER NOT NULL,
  idx        INTEGER NOT NULL,
  generation INTEGER NOT NULL,
  PRIMARY KEY (x, n)
) STRICT, WITHOUT ROWID;

CREATE TABLE checkpoint (
  idx   INTEGER PRIMARY KEY,
  state BLOB    NOT NULL
) STRICT;

CREATE TABLE exposure (
  alias TEXT PRIMARY KEY,
  cre   TEXT NOT NULL UNIQUE
) STRICT;

CREATE TABLE input (
  id               INTEGER PRIMARY KEY AUTOINCREMENT,
  alias            TEXT    NOT NULL,
  cre              TEXT    NOT NULL,
  body             BLOB    NOT NULL,
  submitted        INTEGER NOT NULL,
  taken_idx        INTEGER,
  taken_generation INTEGER
) STRICT;
CREATE INDEX input_pending ON input (cre, id) WHERE taken_idx IS NULL;

CREATE TABLE output (
  seq    INTEGER PRIMARY KEY AUTOINCREMENT,
  cre    TEXT    NOT NULL,
  key    TEXT    NOT NULL,
  body   BLOB    NOT NULL,
  posted INTEGER NOT NULL,
  UNIQUE (cre, key)
) STRICT;
CREATE INDEX output_by_executor ON output (cre, seq);
"#;

#[cfg(test)]
mod tests {
    use super::*;

    /// Two processes read an old version, and both upgrade: the second, which gets the write lock
    /// once the first has committed, finds the version changed and changes nothing (§3.2).
    /// The order is arranged here; `tests/upgrade_9.rs` leaves it to several processes.
    #[test]
    fn an_upgrade_that_comes_second_changes_nothing() {
        type Step = fn(&Connection) -> Result<(), OpenError>;
        for (fixture, step) in [("develop-v7.db", upgrade_7 as Step), ("develop-v8.db", upgrade_8 as Step)] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("state.db");
            std::fs::copy(format!("{}/tests/fixtures/{fixture}", env!("CARGO_MANIFEST_DIR")), &path).unwrap();
            let open = || connect(&path, OpenFlags::SQLITE_OPEN_READ_WRITE).unwrap();
            let (first, second) = (open(), open());
            let old = version(&second).unwrap();
            step(&first).unwrap();
            let changes = || -> (i64, i64) {
                let pragma = |p: &str| second.query_row(p, [], |r| r.get(0)).unwrap();
                (pragma("PRAGMA user_version"), pragma("PRAGMA schema_version"))
            };
            let upgraded = changes();
            assert_eq!(upgraded.0, old + 1);
            step(&second).unwrap();
            assert_eq!(changes(), upgraded, "{fixture}: the second upgrade changed the store");
            assert_eq!(second.total_changes(), 0, "{fixture}: the second upgrade wrote rows");
        }
    }
}
