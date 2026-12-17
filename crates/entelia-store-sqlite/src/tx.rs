//! The operations of a transaction (`store.md` §2.2) over one SQLite connection inside
//! `BEGIN … COMMIT`. A failed operation poisons the transaction: it and every later operation
//! return the fault, and the store reports it whatever the transaction function returns.

use std::cell::{Cell, RefCell};

use entelia_engine::scheduler::OfferMeta;
use entelia_engine::store::{
    ChannelRow, CheckpointRow, CheckpointWrite, CredentialRow, ExecutorRow, Exposure, ExternalWrite,
    InputRow, LogicalWrite, Meta, NewInput, NewOutput, OfferWrite, OutputRow, ReadTx, Receipt, RecordRow,
    RightRow, StoreFault, WorkerWrite,
};
use entelia_engine::{ChannelName, Cre};
use rusqlite::{Connection, ErrorCode, OptionalExtension, Row, params};

use crate::access::{self, Digest, Member, Root, Set};
use crate::segments::{self, Archived};
use crate::{chunks, keys};

pub struct SqliteTx<'c> {
    conn: &'c Connection,
    fault: RefCell<Option<StoreFault>>,
    /// The `access` row (§4.9) once this transaction has read it, and whether it changed it since.
    root: Cell<Option<(Root, bool)>>,
}

impl<'c> SqliteTx<'c> {
    pub(crate) fn new(conn: &'c Connection) -> Self {
        Self { conn, fault: RefCell::new(None), root: Cell::new(None) }
    }

    /// The `access` row as of this transaction: read and checked once, then kept with its changes.
    fn root(&self, c: &Connection) -> Result<Root, StoreFault> {
        if let Some((root, _)) = self.root.get() {
            return Ok(root);
        }
        let root = Root::read(c)?;
        self.root.set(Some((root, false)));
        Ok(root)
    }

    /// One row of `set` written: its digest before, if it was there, and after, if it is.
    fn changed(
        &self,
        c: &Connection,
        set: Set,
        old: Option<&Digest>,
        new: Option<&Digest>,
    ) -> Result<(), StoreFault> {
        let mut root = self.root(c)?;
        root.change(set, old, new);
        self.root.set(Some((root, true)));
        Ok(())
    }

    /// Ends the transaction function: writes the `access` row if the transaction changed it.
    pub(crate) fn finish(&self) {
        // a failure is kept as the transaction's fault
        let _ = self.op(|c| match self.root.get() {
            Some((root, true)) => {
                self.root.set(Some((root, false)));
                root.write(c)
            }
            _ => Ok(()),
        });
    }

    /// `(index, generation)` of up to `max` records from the first one still in `record`, none
    /// past `upto`: what an archive would move (§4.3); empty if there are none.
    pub(crate) fn archive_range(&self, upto: u64, max: u64) -> Result<Vec<(u64, u64)>, StoreFault> {
        self.op(|c| {
            let first: Option<i64> =
                c.query_row("SELECT min(idx) FROM record", [], |r| r.get(0)).map_err(sql)?;
            let Some(first) = first else { return Ok(Vec::new()) };
            let lo = uint(first)?;
            let hi = upto.min(lo.saturating_add(max.max(1) - 1));
            if hi < lo {
                return Ok(Vec::new());
            }
            let query = "SELECT idx, generation FROM record WHERE idx >= ?1 AND idx <= ?2 ORDER BY idx";
            let raw = |row: &Row<'_>| -> Raw<(i64, i64)> { Ok((row.get(0)?, row.get(1)?)) };
            let rows = all(c, query, params![int(lo)?, int(hi)?], raw, |(i, g)| Ok((uint(i)?, uint(g)?)))?;
            if rows.iter().zip(lo..).any(|((i, _), expected)| *i != expected) {
                return Err(StoreFault::corrupt("the journal has gaps"));
            }
            Ok(rows)
        })
    }

    /// The records `from ..= to` still in `record`, as archived.
    pub(crate) fn archived_rows(&self, from: u64, to: u64) -> Result<Vec<Archived>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {RECORD} FROM record WHERE idx >= ?1 AND idx <= ?2 ORDER BY idx");
            all(c, &query, params![int(from)?, int(to)?], raw_record, |raw| checked_record(c, raw))
        })
    }

    /// Replaces the rows `range` names by the segment `file`'s row, if those rows are still there
    /// with the same generations (no truncation came between); false otherwise, changing nothing.
    pub(crate) fn install_segment(
        &mut self,
        range: &[(u64, u64)],
        file: &str,
        sha256: &[u8; 32],
    ) -> Result<bool, StoreFault> {
        self.op(|c| {
            let (Some(first), Some(last)) = (range.first(), range.last()) else { return Ok(false) };
            let (lo, hi) = (int(first.0)?, int(last.0)?);
            let query = "SELECT idx, generation FROM record WHERE idx >= ?1 AND idx <= ?2 ORDER BY idx";
            let raw = |row: &Row<'_>| -> Raw<(i64, i64)> { Ok((row.get(0)?, row.get(1)?)) };
            let now = all(c, query, params![lo, hi], raw, |(i, g)| Ok((uint(i)?, uint(g)?)))?;
            if now != range {
                return Ok(false);
            }
            let query =
                "SELECT steps_form, steps FROM record WHERE idx >= ?1 AND idx <= ?2 AND steps_form = 1";
            let raw = |row: &Row<'_>| -> Raw<(i64, Vec<u8>)> { Ok((row.get(0)?, row.get(1)?)) };
            for (form, stored) in all(c, query, params![lo, hi], raw, Ok)? {
                chunks::release(c, form, &stored)?;
            }
            execute(c, "DELETE FROM record WHERE idx >= ?1 AND idx <= ?2", params![lo, hi])?;
            let query = "INSERT INTO segment (lo, hi, written, file, sha256) VALUES (?1, ?2, ?2, ?3, ?4)";
            execute(c, query, params![lo, hi, file, sha256.as_slice()])?;
            Ok(true)
        })
    }

    /// The segments' rows: `(lo, file, sha256)`.
    pub(crate) fn segment_files(&self) -> Result<Vec<(u64, String, Vec<u8>)>, StoreFault> {
        self.op(|c| {
            let raw = |row: &Row<'_>| -> Raw<(i64, String, Vec<u8>)> {
                Ok((row.get(0)?, row.get(1)?, row.get(2)?))
            };
            all(c, "SELECT lo, file, sha256 FROM segment ORDER BY lo", [], raw, |(lo, f, s)| {
                Ok((uint(lo)?, f, s))
            })
        })
    }

    /// Every receipt, input and output row, and every row that decides access (§4.9), checked; the
    /// number of rows.
    pub(crate) fn check_rows(&self) -> Result<u64, StoreFault> {
        self.op(check_rows)
    }

    pub(crate) fn fault(&self) -> Option<StoreFault> {
        self.fault.borrow().clone()
    }

    /// Runs one operation unless the transaction is poisoned; a failure poisons it.
    fn op<T>(&self, f: impl FnOnce(&Connection) -> Result<T, StoreFault>) -> Result<T, StoreFault> {
        if let Some(fault) = self.fault() {
            return Err(fault);
        }
        f(self.conn).inspect_err(|fault| {
            self.fault.replace(Some(fault.clone()));
        })
    }
}

/// A SQLite error inside a transaction: corruption and constraint violations (the Engine broke a
/// contract invariant) are `Corrupt`; anything else did not commit and is `Unavailable`.
pub(crate) fn sql(error: rusqlite::Error) -> StoreFault {
    match error.sqlite_error_code() {
        Some(ErrorCode::DatabaseCorrupt | ErrorCode::NotADatabase) => StoreFault::corrupt(error.to_string()),
        Some(ErrorCode::ConstraintViolation) => {
            StoreFault::corrupt(format!("contract violation (constraint): {error}"))
        }
        _ => match error {
            rusqlite::Error::FromSqlConversionFailure(..)
            | rusqlite::Error::IntegralValueOutOfRange(..)
            | rusqlite::Error::InvalidColumnType(..) => StoreFault::corrupt(error.to_string()),
            _ => StoreFault::unavailable(error.to_string()),
        },
    }
}

/// Integers are stored as SQLite's signed 64-bit; contract integers are below `2^63` (store.rs).
fn int(value: u64) -> Result<i64, StoreFault> {
    i64::try_from(value).map_err(|_| StoreFault::corrupt(format!("integer {value} is not below 2^63")))
}

/// A value to look up: one of `2^63` or more is stored nowhere, so the lookup finds nothing.
fn lookup(value: u64) -> Option<i64> {
    i64::try_from(value).ok()
}

/// A bound (a time, an upper index): one of `2^63` or more covers every stored value.
fn bound(value: u64) -> i64 {
    i64::try_from(value).unwrap_or(i64::MAX)
}

fn uint(value: i64) -> Result<u64, StoreFault> {
    u64::try_from(value).map_err(|_| StoreFault::corrupt(format!("stored integer {value} is negative")))
}

fn opt_int(value: Option<u64>) -> Result<Option<i64>, StoreFault> {
    value.map(int).transpose()
}

fn opt_uint(value: Option<i64>) -> Result<Option<u64>, StoreFault> {
    value.map(uint).transpose()
}

fn flag(value: i64) -> Result<bool, StoreFault> {
    match value {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(StoreFault::corrupt(format!("stored flag {value}"))),
    }
}

/// A row read in two stages: SQLite values, then the contract's types (which may be `Corrupt`).
type Raw<T> = Result<T, rusqlite::Error>;

const EXECUTOR: &str =
    "cre, data, decl, executable, offer_key, not_before, sched_state, touched, last_acquired, class";

struct RawExecutor(
    String,
    Vec<u8>,
    Option<Vec<u8>>,
    i64,
    Option<i64>,
    Option<i64>,
    Vec<u8>,
    i64,
    Option<i64>,
    Option<String>,
);

fn raw_executor(row: &Row<'_>) -> Raw<RawExecutor> {
    Ok(RawExecutor(
        row.get(0)?,
        row.get(1)?,
        row.get(2)?,
        row.get(3)?,
        row.get(4)?,
        row.get(5)?,
        row.get(6)?,
        row.get(7)?,
        row.get(8)?,
        row.get(9)?,
    ))
}

fn executor_row(raw: RawExecutor) -> Result<ExecutorRow, StoreFault> {
    let RawExecutor(
        cre,
        data,
        decl,
        executable,
        offer_key,
        not_before,
        sched_state,
        touched,
        last_acquired,
        class,
    ) = raw;
    Ok(ExecutorRow {
        cre: keys::parse_cre(&cre)?,
        data,
        decl,
        executable: flag(executable)?,
        offer_key: opt_uint(offer_key)?,
        not_before: opt_uint(not_before)?,
        sched_state,
        touched: flag(touched)?,
        last_acquired: opt_uint(last_acquired)?,
        class,
    })
}

const CHANNEL: &str = "name, ref, plus_owner, plus_h, minus_owner, minus_h";

type RawChannel = (String, Vec<u8>, String, Vec<u8>, String, Vec<u8>);

fn raw_channel(row: &Row<'_>) -> Raw<RawChannel> {
    Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?, row.get(4)?, row.get(5)?))
}

fn channel_row(
    (name, identity, plus_owner, plus_h, minus_owner, minus_h): RawChannel,
) -> Result<ChannelRow, StoreFault> {
    Ok(ChannelRow {
        name: keys::parse_channel(&name)?,
        identity,
        plus_owner: keys::parse_cre(&plus_owner)?,
        plus_h,
        minus_owner: keys::parse_cre(&minus_owner)?,
        minus_h,
    })
}

/// The rights, each with its digest and the one its executor's row has for it (§4.9); followed by
/// a `WHERE` or `ORDER BY` on `r`.
const RIGHTS: &str = r#"SELECT r.cre, r.worker, r.x, r.n, r.view, r.observed_at, r.lease_expires, r.credential,
  r.digest, e.right_digest FROM "right" r LEFT JOIN executor e ON e.cre = r.cre"#;

/// A `right` row's columns but its digest, as stored.
pub(crate) type RightFields = (String, String, i64, i64, Vec<u8>, i64, Option<i64>, Option<String>);

type RawRight = (RightFields, Vec<u8>, Option<Vec<u8>>);

fn raw_right(row: &Row<'_>) -> Raw<RawRight> {
    let fields = (
        row.get(0)?,
        row.get(1)?,
        row.get(2)?,
        row.get(3)?,
        row.get(4)?,
        row.get(5)?,
        row.get(6)?,
        row.get(7)?,
    );
    Ok((fields, row.get(8)?, row.get(9)?))
}

/// A right, checked (§4.9): against its digest, then against the digest its executor's row has for
/// it, which shows a row older than the last written.
fn right_member((fields, stored, at_executor): RawRight) -> Result<(RightRow, Digest), StoreFault> {
    let digest = right_digest(&fields);
    let (cre, worker, x, n, view, observed_at, lease_expires, credential) = fields;
    if digest.as_slice() != stored {
        return Err(StoreFault::corrupt(format!("the right of {cre} differs from its digest")));
    }
    if at_executor.is_none_or(|d| d != digest) {
        return Err(StoreFault::corrupt(format!("the right of {cre} is not the last written")));
    }
    let right = RightRow {
        cre: keys::parse_cre(&cre)?,
        worker,
        x: uint(x)?,
        n: uint(n)?,
        view,
        observed_at: uint(observed_at)?,
        lease_expires: opt_uint(lease_expires)?,
        credential,
    };
    Ok((right, digest))
}

fn right_row(raw: RawRight) -> Result<RightRow, StoreFault> {
    Ok(right_member(raw)?.0)
}

const CREDENTIAL: &str = "name, token_sha256, scoped, added, disabled, digest";

type RawCredential = (String, Vec<u8>, i64, i64, Option<i64>, Vec<u8>);

fn raw_credential(row: &Row<'_>) -> Raw<RawCredential> {
    Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?, row.get(4)?, row.get(5)?))
}

/// A credential row with its classes (§4.8), sorted, checked against its digest, and the digest.
fn credential_row(
    conn: &Connection,
    (name, token_sha256, scoped, added, disabled, stored): RawCredential,
) -> Result<(CredentialRow, Digest), StoreFault> {
    let query = "SELECT class FROM worker_credential_class WHERE name = ?1 ORDER BY class";
    let classes = all(conn, query, [&name], |row| row.get::<_, String>(0), Ok)?;
    let digest = credential_digest(&name, &token_sha256, scoped, added, disabled, &classes);
    if digest.as_slice() != stored {
        return Err(StoreFault::corrupt(format!("the credential {name:?} differs from its digest")));
    }
    let classes = flag(scoped)?.then_some(classes);
    let (added, disabled) = (uint(added)?, opt_uint(disabled)?);
    Ok((CredentialRow { name, token_sha256, classes, added, disabled }, digest))
}

const EXPOSURE: &str = "alias, cre, digest";

fn raw_exposure(row: &Row<'_>) -> Raw<(String, String, Vec<u8>)> {
    Ok((row.get(0)?, row.get(1)?, row.get(2)?))
}

/// An exposure row, checked against its digest, and the digest.
fn exposure_row((alias, cre, stored): (String, String, Vec<u8>)) -> Result<(Exposure, Digest), StoreFault> {
    let digest = exposure_digest(&alias, &cre);
    if digest.as_slice() != stored {
        return Err(StoreFault::corrupt(format!("the exposure {alias:?} differs from its digest")));
    }
    Ok((Exposure { alias, cre: keys::parse_cre(&cre)? }, digest))
}

/// Every row of `set`, each checked against its digest.
pub(crate) fn members(c: &Connection, set: Set) -> Result<Vec<Member>, StoreFault> {
    match set {
        Set::Credentials => {
            let query = format!("SELECT {CREDENTIAL} FROM worker_credential");
            all(c, &query, [], raw_credential, |raw| {
                let (r, digest) = credential_row(c, raw)?;
                Ok(Member { key: r.name, other: r.token_sha256, digest })
            })
        }
        Set::Exposures => {
            let query = format!("SELECT {EXPOSURE} FROM exposure");
            all(c, &query, [], raw_exposure, |raw| {
                let (r, digest) = exposure_row(raw)?;
                Ok(Member { key: r.alias, other: keys::cre(&r.cre).into_bytes(), digest })
            })
        }
        Set::Rights => all(c, RIGHTS, [], raw_right, |raw| {
            let (r, digest) = right_member(raw)?;
            Ok(Member { key: keys::cre(&r.cre), other: r.x.to_le_bytes().to_vec(), digest })
        }),
    }
}

/// A `record` row's columns, as [`RECORD`] lists them.
type RawRecord = (i64, i64, String, (i64, Vec<u8>), Option<Vec<u8>>, Vec<u8>);

pub(crate) const RECORD: &str = "idx, generation, actor, steps, decl, steps_form, digest";

pub(crate) fn raw_record(row: &Row<'_>) -> Raw<RawRecord> {
    let form: i64 = row.get(5)?;
    Ok((row.get(0)?, row.get(1)?, row.get(2)?, (form, row.get(3)?), row.get(4)?, row.get(6)?))
}

/// A record row with its steps read from their chunks (each checked against its key), and the
/// digest stored with it.
pub(crate) fn stored_record(c: &Connection, raw: RawRecord) -> Result<(Archived, Vec<u8>), StoreFault> {
    let (index, generation, actor, (form, stored), decl, digest) = raw;
    let steps = chunks::get(c, form, stored)?;
    Ok((Archived { index: uint(index)?, generation: uint(generation)?, actor, steps, decl }, digest))
}

/// A record row, checked against its digest (§4.7): a changed byte of any of its columns, or of
/// its chunks, is `Corrupt`.
fn checked_record(c: &Connection, raw: RawRecord) -> Result<Archived, StoreFault> {
    let (record, digest) = stored_record(c, raw)?;
    if segments::digest(&record).as_slice() != digest.as_slice() {
        return Err(StoreFault::corrupt(format!("record {} differs from its digest", record.index)));
    }
    Ok(record)
}

/// The SHA-256 of every field of the meta row, in order (§4.7): integers little-endian, bytes and
/// text after their length; `m0` by its own SHA-256 ([`m0_digest`]).
pub(crate) fn meta_digest(m: &Meta) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(m.format.to_le_bytes());
    for v in [m.generation, m.journal_length, m.next_right, m.next_seq] {
        h.update(v.to_le_bytes());
    }
    h.update(m0_digest(&m.m0));
    h.update((m.classifier.len() as u64).to_le_bytes());
    h.update(m.classifier.as_bytes());
    h.update(m.horizon.to_le_bytes());
    h.update((m.base_digest.len() as u64).to_le_bytes());
    h.update(&m.base_digest);
    for v in [m.x_floor, m.input_floor] {
        h.update(v.to_le_bytes());
    }
    h.finalize().to_vec()
}

/// The SHA-256 of `m0`, remembered per thread for the last `m0` it hashed (§4.7). Every
/// transaction checks the meta row, and `m0`, the initial configuration, is its largest field
/// (tens of kilobytes for a thousand executors) and never changes after `init`: comparing it with
/// the remembered bytes costs a fraction of hashing it again. A changed byte differs from them, so
/// it is hashed, and the meta row's check fails as before.
fn m0_digest(m0: &[u8]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    thread_local! {
        static LAST: RefCell<Option<(Vec<u8>, [u8; 32])>> = const { RefCell::new(None) };
    }
    LAST.with(|last| {
        let mut last = last.borrow_mut();
        if let Some((bytes, digest)) = last.as_ref()
            && bytes.as_slice() == m0
        {
            return *digest;
        }
        let digest: [u8; 32] = Sha256::digest(m0).into();
        *last = Some((m0.to_vec(), digest));
        digest
    })
}

/// The meta row and its stored digest, unchecked; `None` before `init`.
pub(crate) fn meta_row(c: &Connection) -> Result<Option<(Meta, Vec<u8>)>, StoreFault> {
    let query = "SELECT format, generation, journal_length, next_right, next_seq, m0, classifier,
                horizon, base_digest, x_floor, input_floor, digest FROM meta WHERE id = 1";
    let raw = |row: &Row<'_>| -> Raw<(RawMeta, Vec<u8>)> {
        Ok((
            (
                (row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?, row.get(4)?, row.get(5)?, row.get(6)?),
                (row.get(7)?, row.get(8)?, row.get(9)?, row.get(10)?),
            ),
            row.get(11)?,
        ))
    };
    one(c, query, [], raw, |((main, horizon), digest)| {
        let (format, generation, journal_length, next_right, next_seq, m0, classifier) = main;
        let (horizon, base_digest, x_floor, input_floor) = horizon;
        let format = u32::try_from(format).map_err(|_| StoreFault::corrupt("format out of range"))?;
        let meta = Meta {
            format,
            generation: uint(generation)?,
            journal_length: uint(journal_length)?,
            next_right: uint(next_right)?,
            next_seq: uint(next_seq)?,
            m0,
            classifier,
            horizon: uint(horizon)?,
            base_digest,
            x_floor: uint(x_floor)?,
            input_floor: uint(input_floor)?,
        };
        Ok((meta, digest))
    })
}

/// The meta row, checked against its digest.
pub(crate) fn checked_meta(c: &Connection) -> Result<Option<Meta>, StoreFault> {
    let Some((meta, digest)) = meta_row(c)? else { return Ok(None) };
    if meta_digest(&meta) != digest {
        return Err(StoreFault::corrupt("the meta row differs from its digest"));
    }
    Ok(Some(meta))
}

const INPUT: &str = "id, alias, cre, body, submitted, taken_idx, taken_generation, fence, digest";

/// Pending inputs of `?1` offered at generation `?2` (store-sqlite.md §4.5): the unfenced ones and
/// those fenced to `?2`, two ranges of the index `input_offer`, so fenced-out rows are neither read
/// nor counted. (SQLite does not use the index for the `OR` of the two.)
const UNFENCED: &str = "cre = ?1 AND taken_idx IS NULL AND fence IS NULL";
const FENCED_TO: &str = "cre = ?1 AND taken_idx IS NULL AND fence = ?2";

/// An `input` row's columns but its digest, as stored.
pub(crate) type InputFields = (i64, String, String, Vec<u8>, i64, Option<i64>, Option<i64>, Option<i64>);

type RawInput = (InputFields, Vec<u8>);

pub(crate) fn raw_input(row: &Row<'_>) -> Raw<RawInput> {
    Ok((
        (
            row.get(0)?,
            row.get(1)?,
            row.get(2)?,
            row.get(3)?,
            row.get(4)?,
            row.get(5)?,
            row.get(6)?,
            row.get(7)?,
        ),
        row.get(8)?,
    ))
}

fn input_row((fields, digest): RawInput) -> Result<InputRow, StoreFault> {
    let (id, alias, cre, body, submitted, idx, generation, fence) = &fields;
    if input_digest((*id, alias, cre, body, *submitted, *idx, *generation, *fence)).as_slice() != digest {
        return Err(StoreFault::corrupt(format!("input {} differs from its digest", fields.0)));
    }
    let (id, alias, cre, body, submitted, idx, generation, fence) = fields;
    let taken = match (idx, generation) {
        (None, None) => None,
        (Some(idx), Some(generation)) => Some((uint(idx)?, uint(generation)?)),
        _ => return Err(StoreFault::corrupt("input taken by half")),
    };
    Ok(InputRow {
        id: uint(id)?,
        alias,
        cre: keys::parse_cre(&cre)?,
        body,
        submitted: uint(submitted)?,
        taken,
        fence: fence.map(uint).transpose()?,
    })
}

// ---- row digests (§4.7) --------------------------------------------------------------------------

/// A field of a row's digest, as stored.
enum Field<'a> {
    Int(i64),
    Opt(Option<i64>),
    Bytes(&'a [u8]),
    OptBytes(Option<&'a [u8]>),
}

/// The SHA-256 of a row of `table` (§4.7): the table's name, then each field in order: an integer
/// as 8 bytes little-endian; bytes and text after their length; an optional value as a byte 0 if
/// absent, else 1 and the value.
fn row_digest(table: &str, fields: &[Field<'_>]) -> Digest {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update((table.len() as u64).to_le_bytes());
    h.update(table.as_bytes());
    for field in fields {
        match field {
            Field::Int(v) => h.update(v.to_le_bytes()),
            Field::Opt(None) => h.update([0]),
            Field::Opt(Some(v)) => {
                h.update([1]);
                h.update(v.to_le_bytes());
            }
            Field::Bytes(b) => {
                h.update((b.len() as u64).to_le_bytes());
                h.update(b);
            }
            Field::OptBytes(None) => h.update([0]),
            Field::OptBytes(Some(b)) => {
                h.update([1]);
                h.update((b.len() as u64).to_le_bytes());
                h.update(b);
            }
        }
    }
    h.finalize().into()
}

/// A right row's digest: every column but the digest.
pub(crate) fn right_digest(
    (cre, worker, x, n, view, observed_at, lease_expires, credential): &RightFields,
) -> Digest {
    row_digest(
        "right",
        &[
            Field::Bytes(cre.as_bytes()),
            Field::Bytes(worker.as_bytes()),
            Field::Int(*x),
            Field::Int(*n),
            Field::Bytes(view),
            Field::Int(*observed_at),
            Field::Opt(*lease_expires),
            Field::OptBytes(credential.as_ref().map(|c| c.as_bytes())),
        ],
    )
}

/// A credential's digest: every column of its row but the digest, then its classes, ascending.
fn credential_digest(
    name: &str,
    token_sha256: &[u8],
    scoped: i64,
    added: i64,
    disabled: Option<i64>,
    classes: &[String],
) -> Digest {
    let mut fields = vec![
        Field::Bytes(name.as_bytes()),
        Field::Bytes(token_sha256),
        Field::Int(scoped),
        Field::Int(added),
        Field::Opt(disabled),
        Field::Int(classes.len() as i64),
    ];
    fields.extend(classes.iter().map(|c| Field::Bytes(c.as_bytes())));
    row_digest("worker_credential", &fields)
}

/// An exposure's digest: its alias and its executor.
pub(crate) fn exposure_digest(alias: &str, cre: &str) -> Digest {
    row_digest("exposure", &[Field::Bytes(alias.as_bytes()), Field::Bytes(cre.as_bytes())])
}

/// A receipt row's digest: `x`, `n`, `idx`, `generation`.
pub(crate) fn receipt_digest(x: i64, n: i64, idx: i64, generation: i64) -> Digest {
    row_digest("receipt", &[Field::Int(x), Field::Int(n), Field::Int(idx), Field::Int(generation)])
}

/// An input row's columns but its digest, borrowed: `id, alias, cre, body, submitted, taken_idx,
/// taken_generation, fence`.
pub(crate) type InputRef<'a> = (i64, &'a str, &'a str, &'a [u8], i64, Option<i64>, Option<i64>, Option<i64>);

/// An input row's digest: every column, as [`INPUT`] lists them.
pub(crate) fn input_digest(
    (id, alias, cre, body, submitted, idx, generation, fence): InputRef<'_>,
) -> Digest {
    row_digest(
        "input",
        &[
            Field::Int(id),
            Field::Bytes(alias.as_bytes()),
            Field::Bytes(cre.as_bytes()),
            Field::Bytes(body),
            Field::Int(submitted),
            Field::Opt(idx),
            Field::Opt(generation),
            Field::Opt(fence),
        ],
    )
}

/// An output row's columns but its digest, as stored: `seq, cre, key, body, posted, acked`.
pub(crate) type OutputFields = (i64, String, String, Vec<u8>, i64, i64);

pub(crate) const OUTPUT: &str = "seq, cre, key, body, posted, acked, digest";

pub(crate) fn raw_output(row: &Row<'_>) -> Raw<(OutputFields, Vec<u8>)> {
    Ok(((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?, row.get(4)?, row.get(5)?), row.get(6)?))
}

/// An output row's digest: every column, as [`OUTPUT`] lists them.
pub(crate) fn output_digest(seq: i64, cre: &str, key: &str, body: &[u8], posted: i64, acked: i64) -> Digest {
    row_digest(
        "output",
        &[
            Field::Int(seq),
            Field::Bytes(cre.as_bytes()),
            Field::Bytes(key.as_bytes()),
            Field::Bytes(body),
            Field::Int(posted),
            Field::Int(acked),
        ],
    )
}

/// An output row, checked against its digest.
fn checked_output((fields, digest): (OutputFields, Vec<u8>)) -> Result<OutputFields, StoreFault> {
    let (seq, cre, key, body, posted, acked) = &fields;
    if output_digest(*seq, cre, key, body, *posted, *acked).as_slice() != digest {
        return Err(StoreFault::corrupt(format!("output {} differs from its digest", fields.0)));
    }
    Ok(fields)
}

/// A receipt row, checked against its digest: `(x, n, idx, generation)`.
fn checked_receipt(
    (x, n, idx, generation, digest): (i64, i64, i64, i64, Vec<u8>),
) -> Result<Receipt, StoreFault> {
    if receipt_digest(x, n, idx, generation).as_slice() != digest {
        return Err(StoreFault::corrupt(format!("the receipt of ({x}, {n}) differs from its digest")));
    }
    Ok(Receipt { x: uint(x)?, n: uint(n)?, index: uint(idx)?, generation: uint(generation)? })
}

pub(crate) const RECEIPT: &str = "x, n, idx, generation, digest";

#[allow(clippy::type_complexity)]
pub(crate) fn raw_receipt(row: &Row<'_>) -> Raw<(i64, i64, i64, i64, Vec<u8>)> {
    Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?, row.get(4)?))
}

/// Reads every receipt, input and output row and checks it against its digest (§5.2), and every
/// row that decides access, with each executor's record of its right (§4.9); returns the number of
/// rows checked.
fn check_rows(c: &Connection) -> Result<u64, StoreFault> {
    let mut checked = 0u64;
    let query = format!("SELECT {RECEIPT} FROM receipt");
    checked += all(c, &query, [], raw_receipt, checked_receipt)?.len() as u64;
    let query = format!("SELECT {INPUT} FROM input");
    checked += all(c, &query, [], raw_input, input_row)?.len() as u64;
    let query = format!("SELECT {OUTPUT} FROM output");
    checked += all(c, &query, [], raw_output, checked_output)?.len() as u64;
    checked += access::check(c)?;
    // an executor whose row has a right that is not there, or has none of one that is
    let query = r#"SELECT count(*) FROM executor e WHERE e.has_right <> (e.right_digest <> zeroblob(32))
                     OR e.has_right <> EXISTS (SELECT 1 FROM "right" r WHERE r.cre = e.cre)"#;
    let wrong: i64 = c.query_row(query, [], |r| r.get(0)).map_err(sql)?;
    if wrong > 0 {
        return Err(StoreFault::corrupt(format!("{wrong} executors disagree with the rights held")));
    }
    Ok(checked)
}

/// Runs a query and converts every row.
fn all<R, T>(
    conn: &Connection,
    query: &str,
    params: impl rusqlite::Params,
    raw: impl FnMut(&Row<'_>) -> Raw<R>,
    convert: impl Fn(R) -> Result<T, StoreFault>,
) -> Result<Vec<T>, StoreFault> {
    let mut statement = conn.prepare_cached(query).map_err(sql)?;
    let rows = statement.query_map(params, raw).map_err(sql)?;
    rows.map(|row| convert(row.map_err(sql)?)).collect()
}

/// Runs a query for at most one row and converts it.
fn one<R, T>(
    conn: &Connection,
    query: &str,
    params: impl rusqlite::Params,
    raw: impl FnOnce(&Row<'_>) -> Raw<R>,
    convert: impl FnOnce(R) -> Result<T, StoreFault>,
) -> Result<Option<T>, StoreFault> {
    let mut statement = conn.prepare_cached(query).map_err(sql)?;
    statement.query_row(params, raw).optional().map_err(sql)?.map(convert).transpose()
}

fn execute(conn: &Connection, query: &str, params: impl rusqlite::Params) -> Result<usize, StoreFault> {
    conn.prepare_cached(query).map_err(sql)?.execute(params).map_err(sql)
}

/// The `meta` row's columns, in query order.
type RawMeta = ((i64, i64, i64, i64, i64, Vec<u8>, String), (i64, Vec<u8>, i64, i64));

/// The right of one executor.
pub(crate) fn right_of() -> String {
    format!("{RIGHTS} WHERE r.cre = ?1")
}

/// The channels one executor owns an endpoint of.
pub(crate) fn channels_of() -> String {
    format!(
        "SELECT {CHANNEL} FROM channel WHERE plus_owner = ?1
         UNION SELECT {CHANNEL} FROM channel WHERE minus_owner = ?1 ORDER BY name"
    )
}

/// A page of the executors that may be offered and wait for no time.
pub(crate) fn undelayed() -> String {
    format!(
        "SELECT {EXECUTOR} FROM executor INDEXED BY executor_offer
         WHERE executable = 1 AND has_right = 0 AND not_before IS NULL
         ORDER BY offer_key, cre LIMIT ?1"
    )
}

impl ReadTx for SqliteTx<'_> {
    fn meta(&self) -> Result<Option<Meta>, StoreFault> {
        self.op(checked_meta)
    }

    fn executor(&self, cre: &Cre) -> Result<Option<ExecutorRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {EXECUTOR} FROM executor WHERE cre = ?1");
            one(c, &query, [keys::cre(cre)], raw_executor, executor_row)
        })
    }

    fn channel(&self, name: &ChannelName) -> Result<Option<ChannelRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {CHANNEL} FROM channel WHERE name = ?1");
            one(c, &query, [keys::channel(name)], raw_channel, channel_row)
        })
    }

    fn channels_of(&self, cre: &Cre) -> Result<Vec<ChannelRow>, StoreFault> {
        self.op(|c| all(c, &channels_of(), [keys::cre(cre)], raw_channel, channel_row))
    }

    fn right(&self, cre: &Cre) -> Result<Option<RightRow>, StoreFault> {
        self.op(|c| {
            let cre = keys::cre(cre);
            if let Some(right) = one(c, &right_of(), [&cre], raw_right, right_row)? {
                return Ok(Some(right));
            }
            // none: the executor's row has none either, or the right's row is missing (§4.9)
            let query = "SELECT right_digest FROM executor WHERE cre = ?1";
            match one(c, query, [&cre], |row| row.get::<_, Digest>(0), Ok)? {
                Some(digest) if digest != access::NONE => {
                    Err(StoreFault::corrupt(format!("the right of {cre} is missing")))
                }
                _ => Ok(None),
            }
        })
    }

    fn right_by_x(&self, x: u64) -> Result<Option<RightRow>, StoreFault> {
        self.op(|c| {
            let Some(x) = lookup(x) else { return Ok(None) };
            let query = format!("{RIGHTS} WHERE r.x = ?1");
            one(c, &query, [x], raw_right, right_row)
        })
    }

    fn rights_of_worker(&self, worker: &str) -> Result<Vec<RightRow>, StoreFault> {
        self.op(|c| {
            let query = format!("{RIGHTS} WHERE r.worker = ?1 ORDER BY r.cre");
            all(c, &query, [worker], raw_right, right_row)
        })
    }

    fn rights_of_credential(&self, name: &str) -> Result<Vec<RightRow>, StoreFault> {
        self.op(|c| {
            let query = format!("{RIGHTS} WHERE r.credential = ?1 ORDER BY r.cre");
            all(c, &query, [name], raw_right, right_row)
        })
    }

    fn credential(&self, name: &str) -> Result<Option<CredentialRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {CREDENTIAL} FROM worker_credential WHERE name = ?1");
            let found = one(c, &query, [name], raw_credential, |raw| credential_row(c, raw))?;
            let known = access::known(c, Set::Credentials, &self.root(c)?)?;
            known.expect(Set::Credentials, name, found.as_ref().map(|(_, digest)| digest))?;
            Ok(found.map(|(row, _)| row))
        })
    }

    fn credential_by_token(&self, token_sha256: &[u8]) -> Result<Option<CredentialRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {CREDENTIAL} FROM worker_credential WHERE token_sha256 = ?1");
            let found = one(c, &query, [token_sha256], raw_credential, |raw| credential_row(c, raw))?;
            let known = access::known(c, Set::Credentials, &self.root(c)?)?;
            let Some((row, digest)) = found else {
                known.expect_none(Set::Credentials, token_sha256)?;
                return Ok(None);
            };
            known.expect(Set::Credentials, &row.name, Some(&digest))?;
            if row.token_sha256 != token_sha256 {
                // a damaged index led to another credential's row
                return Err(StoreFault::corrupt(format!("the credential {:?} has another token", row.name)));
            }
            Ok(Some(row))
        })
    }

    fn credentials(&self) -> Result<Vec<CredentialRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {CREDENTIAL} FROM worker_credential ORDER BY name");
            let found = all(c, &query, [], raw_credential, |raw| credential_row(c, raw))?;
            let known = access::known(c, Set::Credentials, &self.root(c)?)?;
            for (row, digest) in &found {
                known.expect(Set::Credentials, &row.name, Some(digest))?;
            }
            known.expect_count(Set::Credentials, found.len())?;
            Ok(found.into_iter().map(|(row, _)| row).collect())
        })
    }

    fn expired_rights(&self, now: u64) -> Result<Vec<(Cre, u64)>, StoreFault> {
        self.op(|c| {
            let query = format!(
                "{RIGHTS} WHERE r.lease_expires IS NOT NULL AND r.lease_expires <= ?1 ORDER BY r.cre"
            );
            all(c, &query, [bound(now)], raw_right, |raw| right_row(raw).map(|r| (r.cre, r.x)))
        })
    }

    fn records_within(&self, from: u64, to: u64, budget: u64) -> Result<Vec<RecordRow>, StoreFault> {
        self.op(|c| {
            // Archived records first (every archived index is below every row's, §4.3).
            let mut out = Vec::new();
            let mut read = 0u64;
            if let (Some(lo), true) = (lookup(from), from <= to) {
                let query =
                    "SELECT lo, hi, file, kept_from FROM segment WHERE hi >= lo AND hi >= ?1 AND lo <= ?2 ORDER BY lo";
                let raw = |row: &Row<'_>| -> Raw<(i64, i64, String, Option<i64>)> {
                    Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?))
                };
                let found = all(c, query, params![lo, bound(to)], raw, Ok)?;
                if !found.is_empty() {
                    let dir =
                        segments::dir(c).ok_or_else(|| StoreFault::corrupt("archived segments in memory"))?;
                    for (lo, hi, file, kept_from) in found {
                        let (lo, hi) = (uint(lo)?, uint(hi)?);
                        // a segment straddling the horizon serves only its kept records (§4.4)
                        let first = from.max(kept_from.map(uint).transpose()?.unwrap_or(lo));
                        if first > to.min(hi) {
                            continue;
                        }
                        for r in segments::read(&dir.join(&file), lo, first, to.min(hi), budget - read)? {
                            let row = RecordRow {
                                index: r.index,
                                generation: r.generation,
                                actor: keys::parse_cre(&r.actor)?,
                                steps: r.steps,
                                decl: r.decl,
                            };
                            read = read.saturating_add(row.bytes());
                            out.push(row);
                        }
                        if !out.is_empty() && read >= budget {
                            return Ok(out);
                        }
                    }
                }
            }
            let query = format!("SELECT {RECORD} FROM record WHERE idx >= ?1 AND idx <= ?2 ORDER BY idx");
            // No record has an index of 2^63 or more; an upper bound there selects up to the end.
            let Some(from) = lookup(from) else { return Ok(Vec::new()) };
            let to = bound(to);
            // Row by row, so that no more than the budget (and one record) is ever held.
            let mut statement = c.prepare_cached(&query).map_err(sql)?;
            let mut rows = statement.query_map(params![from, to], raw_record).map_err(sql)?;
            while out.is_empty() || read < budget {
                let Some(row) = rows.next() else { break };
                let r = checked_record(c, row.map_err(sql)?)?;
                let row = RecordRow {
                    index: r.index,
                    generation: r.generation,
                    actor: keys::parse_cre(&r.actor)?,
                    steps: r.steps,
                    decl: r.decl,
                };
                read = read.saturating_add(row.bytes());
                out.push(row);
            }
            Ok(out)
        })
    }

    fn receipt(&self, x: u64, n: u64) -> Result<Option<Receipt>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {RECEIPT} FROM receipt WHERE x = ?1 AND n = ?2");
            let (Some(xi), Some(ni)) = (lookup(x), lookup(n)) else { return Ok(None) };
            one(c, &query, params![xi, ni], raw_receipt, checked_receipt)
        })
    }

    fn checkpoint_at_or_before(&self, index: u64) -> Result<Option<CheckpointRow>, StoreFault> {
        self.op(|c| {
            let query = "SELECT idx, state FROM checkpoint WHERE idx <= ?1 ORDER BY idx DESC LIMIT 1";
            let raw = |row: &Row<'_>| -> Raw<(i64, Vec<u8>)> { Ok((row.get(0)?, row.get(1)?)) };
            let index = bound(index);
            one(c, query, [index], raw, |(index, state)| Ok(CheckpointRow { index: uint(index)?, state }))
        })
    }

    fn last_checkpoint(&self) -> Result<Option<u64>, StoreFault> {
        self.op(|c| {
            one(c, "SELECT idx FROM checkpoint ORDER BY idx DESC LIMIT 1", [], |row| row.get(0), uint)
        })
    }

    fn offer_candidates(
        &self,
        now: u64,
        limit: u32,
        classes: Option<&[String]>,
    ) -> Result<Vec<ExecutorRow>, StoreFault> {
        self.op(|c| {
            // The page of undelayed candidates through `executor_offer` (with classes: a page per
            // class through `executor_offer_class`), merged with the due delayed ones through
            // `executor_delay` (store-sqlite.md §4, access paths).
            let due = format!(
                "SELECT {EXECUTOR} FROM executor INDEXED BY executor_delay
                 WHERE not_before IS NOT NULL AND not_before <= ?1 AND executable = 1 AND has_right = 0"
            );
            let mut rows = match classes {
                None => {
                    let mut rows = all(c, &undelayed(), [i64::from(limit)], raw_executor, executor_row)?;
                    rows.extend(all(c, &due, [bound(now)], raw_executor, executor_row)?);
                    rows
                }
                Some(classes) => {
                    let undelayed = format!(
                        "SELECT {EXECUTOR} FROM executor INDEXED BY executor_offer_class
                         WHERE class = ?1 AND executable = 1 AND has_right = 0 AND not_before IS NULL
                         ORDER BY offer_key, cre LIMIT ?2"
                    );
                    let mut rows = Vec::new();
                    for class in classes {
                        rows.extend(all(
                            c,
                            &undelayed,
                            params![class, i64::from(limit)],
                            raw_executor,
                            executor_row,
                        )?);
                    }
                    let due = all(c, &due, [bound(now)], raw_executor, executor_row)?;
                    rows.extend(
                        due.into_iter().filter(|e| e.class.as_ref().is_some_and(|k| classes.contains(k))),
                    );
                    rows.sort_by_key(|a| a.cre);
                    rows.dedup_by_key(|a| a.cre);
                    rows
                }
            };
            rows.sort_by_key(|a| (a.offer_key, a.cre));
            rows.truncate(limit as usize);
            Ok(rows)
        })
    }

    fn executable_executors(&self) -> Result<Vec<Cre>, StoreFault> {
        self.op(|c| {
            let query = "SELECT cre FROM executor WHERE executable = 1 ORDER BY cre";
            all(c, query, [], |row| row.get::<_, String>(0), |cre| keys::parse_cre(&cre))
        })
    }

    fn all_executors(&self) -> Result<Vec<ExecutorRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {EXECUTOR} FROM executor ORDER BY cre");
            all(c, &query, [], raw_executor, executor_row)
        })
    }

    fn all_channels(&self) -> Result<Vec<ChannelRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {CHANNEL} FROM channel ORDER BY name");
            all(c, &query, [], raw_channel, channel_row)
        })
    }

    fn all_rights(&self) -> Result<Vec<RightRow>, StoreFault> {
        self.op(|c| {
            let query = format!("{RIGHTS} ORDER BY r.cre");
            all(c, &query, [], raw_right, right_row)
        })
    }

    fn exposure(&self, alias: &str) -> Result<Option<Exposure>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {EXPOSURE} FROM exposure WHERE alias = ?1");
            let found = one(c, &query, [alias], raw_exposure, exposure_row)?;
            let known = access::known(c, Set::Exposures, &self.root(c)?)?;
            known.expect(Set::Exposures, alias, found.as_ref().map(|(_, digest)| digest))?;
            Ok(found.map(|(row, _)| row))
        })
    }

    fn exposure_of(&self, cre: &Cre) -> Result<Option<Exposure>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {EXPOSURE} FROM exposure WHERE cre = ?1");
            let cre = keys::cre(cre);
            let found = one(c, &query, [&cre], raw_exposure, exposure_row)?;
            let known = access::known(c, Set::Exposures, &self.root(c)?)?;
            let Some((row, digest)) = found else {
                known.expect_none(Set::Exposures, cre.as_bytes())?;
                return Ok(None);
            };
            known.expect(Set::Exposures, &row.alias, Some(&digest))?;
            Ok(Some(row))
        })
    }

    fn exposures(&self) -> Result<Vec<Exposure>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {EXPOSURE} FROM exposure ORDER BY alias");
            let found = all(c, &query, [], raw_exposure, exposure_row)?;
            let known = access::known(c, Set::Exposures, &self.root(c)?)?;
            for (row, digest) in &found {
                known.expect(Set::Exposures, &row.alias, Some(digest))?;
            }
            known.expect_count(Set::Exposures, found.len())?;
            Ok(found.into_iter().map(|(row, _)| row).collect())
        })
    }

    fn exposed_count(&self) -> Result<u32, StoreFault> {
        self.op(|c| {
            let count: i64 =
                c.query_row("SELECT count(*) FROM exposure", [], |row| row.get(0)).map_err(sql)?;
            u32::try_from(count).map_err(|_| StoreFault::corrupt("exposure count out of range"))
        })
    }

    fn input(&self, id: u64) -> Result<Option<InputRow>, StoreFault> {
        self.op(|c| {
            let query = format!("SELECT {INPUT} FROM input WHERE id = ?1");
            let Some(id) = lookup(id) else { return Ok(None) };
            one(c, &query, [id], raw_input, input_row)
        })
    }

    fn pending_inputs(&self, cre: &Cre, generation: u64) -> Result<Vec<InputRow>, StoreFault> {
        self.op(|c| {
            let query = format!(
                "SELECT {INPUT} FROM input WHERE {UNFENCED} UNION ALL SELECT {INPUT} FROM input WHERE {FENCED_TO} ORDER BY id"
            );
            all(c, &query, params![keys::cre(cre), int(generation)?], raw_input, input_row)
        })
    }

    fn pending_input_count(&self, cre: &Cre, generation: u64) -> Result<u32, StoreFault> {
        self.op(|c| {
            let query = format!(
                "SELECT (SELECT count(*) FROM input WHERE {UNFENCED}) + (SELECT count(*) FROM input WHERE {FENCED_TO})"
            );
            let n: i64 =
                c.query_row(&query, params![keys::cre(cre), int(generation)?], |r| r.get(0)).map_err(sql)?;
            Ok(u32::try_from(n).unwrap_or(u32::MAX))
        })
    }

    fn outputs(&self, cre: &Cre, after_seq: u64, limit: u32) -> Result<Vec<OutputRow>, StoreFault> {
        self.op(|c| {
            let query = format!(
                "SELECT {OUTPUT} FROM output WHERE cre = ?1 AND seq > ?2 AND acked = 0 ORDER BY seq LIMIT ?3"
            );
            let after = bound(after_seq);
            all(c, &query, params![keys::cre(cre), after, i64::from(limit)], raw_output, |raw| {
                let (seq, cre, key, body, posted, _) = checked_output(raw)?;
                Ok(OutputRow {
                    seq: uint(seq)?,
                    cre: keys::parse_cre(&cre)?,
                    key,
                    body,
                    posted: uint(posted)?,
                })
            })
        })
    }

    fn min_receipt_x_after(&self, h: u64) -> Result<Option<u64>, StoreFault> {
        self.op(|c| {
            let query = "SELECT min(x) FROM receipt WHERE idx > ?1";
            let x: Option<i64> = c.query_row(query, [bound(h)], |row| row.get(0)).map_err(sql)?;
            let Some(x) = x else { return Ok(None) };
            // the row that answers is checked: a damaged `x` or `idx` that made it the least is
            // `Corrupt`, not a floor (§4.7)
            let query = format!("SELECT {RECEIPT} FROM receipt WHERE x = ?1 AND idx > ?2 ORDER BY n LIMIT 1");
            let receipt = one(c, &query, params![x, bound(h)], raw_receipt, checked_receipt)?;
            Ok(receipt.map(|r| r.x))
        })
    }

    fn last_input_id(&self) -> Result<u64, StoreFault> {
        self.op(|c| {
            // AUTOINCREMENT keeps the greatest id ever issued in sqlite_sequence, deletions included
            let query = "SELECT seq FROM sqlite_sequence WHERE name = 'input'";
            let seq: Option<i64> = c.query_row(query, [], |row| row.get(0)).optional().map_err(sql)?;
            seq.map_or(Ok(0), uint)
        })
    }
}

/// Inserts or updates an executor, every column but `has_right` and `right_digest`, which
/// mirror the `right` table (store-sqlite.md §4, §4.9): set from it on insert, untouched on update.
fn put_executor(c: &Connection, e: &ExecutorRow) -> Result<(), StoreFault> {
    let query = format!(
        r#"INSERT INTO executor ({EXECUTOR}, has_right, right_digest)
           VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, EXISTS (SELECT 1 FROM "right" WHERE cre = ?1),
             coalesce((SELECT digest FROM "right" WHERE cre = ?1), zeroblob(32)))
           ON CONFLICT (cre) DO UPDATE SET
             data = excluded.data, decl = excluded.decl, executable = excluded.executable,
             offer_key = excluded.offer_key, not_before = excluded.not_before,
             sched_state = excluded.sched_state, touched = excluded.touched,
             last_acquired = excluded.last_acquired, class = excluded.class"#
    );
    execute(
        c,
        &query,
        params![
            keys::cre(&e.cre),
            e.data,
            e.decl,
            i64::from(e.executable),
            opt_int(e.offer_key)?,
            opt_int(e.not_before)?,
            e.sched_state,
            i64::from(e.touched),
            opt_int(e.last_acquired)?,
            e.class,
        ],
    )?;
    Ok(())
}

fn insert_channel(c: &Connection, ch: &ChannelRow, upsert: bool) -> Result<(), StoreFault> {
    let query = format!(
        "INSERT INTO channel ({CHANNEL}) VALUES (?1, ?2, ?3, ?4, ?5, ?6){}",
        if upsert {
            " ON CONFLICT (name) DO UPDATE SET ref = excluded.ref, plus_owner = excluded.plus_owner,
              plus_h = excluded.plus_h, minus_owner = excluded.minus_owner, minus_h = excluded.minus_h"
        } else {
            ""
        }
    );
    execute(
        c,
        &query,
        params![
            keys::channel(&ch.name),
            ch.identity,
            keys::cre(&ch.plus_owner),
            ch.plus_h,
            keys::cre(&ch.minus_owner),
            ch.minus_h,
        ],
    )?;
    Ok(())
}

fn stored_right_digest(c: &Connection, cre: &str) -> Result<Option<Digest>, StoreFault> {
    one(c, r#"SELECT digest FROM "right" WHERE cre = ?1"#, [cre], |row| row.get(0), Ok)
}

fn stored_exposure_digest(c: &Connection, alias: &str) -> Result<Option<Digest>, StoreFault> {
    one(c, "SELECT digest FROM exposure WHERE alias = ?1", [alias], |row| row.get(0), Ok)
}

fn misuse(message: impl Into<String>) -> StoreFault {
    StoreFault::corrupt(format!("contract violation: {}", message.into()))
}

impl LogicalWrite for SqliteTx<'_> {
    fn put_meta(&mut self, m: &Meta) -> Result<(), StoreFault> {
        self.op(|c| {
            // the `access` row moves with the meta row (§4.9)
            let mut root = self.root(c)?;
            let position = (int(m.generation)?, int(m.journal_length)?, int(m.next_right)?);
            if root.position != position {
                root.position = position;
                self.root.set(Some((root, true)));
            }
            let query = "INSERT INTO meta (id, format, generation, journal_length, next_right, next_seq, m0, classifier,
                           horizon, base_digest, x_floor, input_floor, digest)
                         VALUES (1, ?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12)
                         ON CONFLICT (id) DO UPDATE SET format = excluded.format,
                           generation = excluded.generation, journal_length = excluded.journal_length,
                           next_right = excluded.next_right, next_seq = excluded.next_seq, m0 = excluded.m0,
                           classifier = excluded.classifier, horizon = excluded.horizon,
                           base_digest = excluded.base_digest, x_floor = excluded.x_floor,
                           input_floor = excluded.input_floor, digest = excluded.digest";
            let values = params![
                i64::from(m.format),
                int(m.generation)?,
                int(m.journal_length)?,
                int(m.next_right)?,
                int(m.next_seq)?,
                m.m0,
                m.classifier,
                int(m.horizon)?,
                m.base_digest,
                int(m.x_floor)?,
                int(m.input_floor)?,
                meta_digest(m)
            ];
            execute(c, query, values).map(drop)
        })
    }

    fn put_executor(&mut self, e: &ExecutorRow) -> Result<(), StoreFault> {
        self.op(|c| put_executor(c, e))
    }

    fn delete_executor(&mut self, cre: &Cre) -> Result<(), StoreFault> {
        self.op(|c| execute(c, "DELETE FROM executor WHERE cre = ?1", [keys::cre(cre)]).map(drop))
    }

    fn put_channel(&mut self, ch: &ChannelRow) -> Result<(), StoreFault> {
        self.op(|c| insert_channel(c, ch, true))
    }

    fn delete_channel(&mut self, name: &ChannelName) -> Result<(), StoreFault> {
        self.op(|c| execute(c, "DELETE FROM channel WHERE name = ?1", [keys::channel(name)]).map(drop))
    }

    fn replace_resources(
        &mut self,
        executors: &[ExecutorRow],
        channels: &[ChannelRow],
    ) -> Result<(), StoreFault> {
        self.op(|c| {
            execute(c, "DELETE FROM channel", [])?;
            execute(c, "DELETE FROM executor", [])?;
            for e in executors {
                // Plain insert: a duplicate executor is a contract violation, like a duplicate channel.
                let exists: bool = c
                    .query_row(
                        "SELECT EXISTS (SELECT 1 FROM executor WHERE cre = ?1)",
                        [keys::cre(&e.cre)],
                        |r| r.get(0),
                    )
                    .map_err(sql)?;
                if exists {
                    return Err(misuse(format!("replace_resources: executor {:?} given twice", e.cre)));
                }
                put_executor(c, e)?;
            }
            for ch in channels {
                insert_channel(c, ch, false)?;
            }
            Ok(())
        })
    }

    fn put_right(&mut self, r: &RightRow) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = r#"INSERT INTO "right" (cre, worker, x, n, view, observed_at, lease_expires, credential, digest)
                           VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9)
                           ON CONFLICT (cre) DO UPDATE SET worker = excluded.worker, x = excluded.x,
                             n = excluded.n, view = excluded.view, observed_at = excluded.observed_at,
                             lease_expires = excluded.lease_expires, credential = excluded.credential,
                             digest = excluded.digest"#;
            let fields = (
                keys::cre(&r.cre),
                r.worker.clone(),
                int(r.x)?,
                int(r.n)?,
                r.view.clone(),
                int(r.observed_at)?,
                opt_int(r.lease_expires)?,
                r.credential.clone(),
            );
            let digest = right_digest(&fields);
            let (cre, worker, x, n, view, observed_at, lease_expires, credential) = fields;
            let old = stored_right_digest(c, &cre)?;
            let values = params![cre, worker, x, n, view, observed_at, lease_expires, credential, digest];
            execute(c, query, values)?;
            let query = "UPDATE executor SET has_right = 1, right_digest = ?2 WHERE cre = ?1";
            execute(c, query, params![cre, digest])?;
            self.changed(c, Set::Rights, old.as_ref(), Some(&digest))
        })
    }

    fn delete_right(&mut self, cre: &Cre) -> Result<(), StoreFault> {
        self.op(|c| {
            let cre = keys::cre(cre);
            let Some(old) = stored_right_digest(c, &cre)? else { return Ok(()) };
            execute(c, r#"DELETE FROM "right" WHERE cre = ?1"#, [&cre])?;
            let query = "UPDATE executor SET has_right = 0, right_digest = zeroblob(32) WHERE cre = ?1";
            execute(c, query, [&cre])?;
            self.changed(c, Set::Rights, Some(&old), None)
        })
    }

    fn delete_all_rights(&mut self) -> Result<(), StoreFault> {
        self.op(|c| {
            execute(c, r#"DELETE FROM "right""#, [])?;
            let query = "UPDATE executor SET has_right = 0, right_digest = zeroblob(32) WHERE has_right = 1";
            execute(c, query, [])?;
            let mut root = self.root(c)?;
            root.set(Set::Rights, access::Sum::default());
            self.root.set(Some((root, true)));
            Ok(())
        })
    }

    fn append_record(&mut self, r: &RecordRow) -> Result<(), StoreFault> {
        self.op(|c| {
            // the last record, in `record` or else in an archived segment (§4.3), or else the
            // last forgotten one, the horizon (§4.4)
            let query = "SELECT max(coalesce((SELECT max(idx) FROM record), 0),
                                coalesce((SELECT max(hi) FROM segment WHERE hi >= lo), 0),
                                coalesce((SELECT horizon FROM meta WHERE id = 1), 0))";
            let last: i64 = c.query_row(query, [], |row| row.get(0)).map_err(sql)?;
            if int(r.index)? != last + 1 {
                return Err(misuse(format!("append_record at {} after record {last}", r.index)));
            }
            let actor = keys::cre(&r.actor);
            let digest = segments::digest(&Archived {
                index: r.index,
                generation: r.generation,
                actor: actor.clone(),
                steps: r.steps.clone(),
                decl: r.decl.clone(),
            });
            let (form, steps) = chunks::put(c, &r.steps)?;
            let query = "INSERT INTO record (idx, generation, actor, steps, decl, steps_form, digest)
                         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)";
            let values =
                params![int(r.index)?, int(r.generation)?, actor, steps, r.decl, form, digest.as_slice()];
            execute(c, query, values).map(drop)
        })
    }

    fn truncate_records(&mut self, i: u64) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "SELECT steps_form, steps FROM record WHERE idx > ?1 AND steps_form = 1";
            let raw = |row: &Row<'_>| -> Raw<(i64, Vec<u8>)> { Ok((row.get(0)?, row.get(1)?)) };
            for (form, stored) in all(c, query, [bound(i)], raw, Ok)? {
                chunks::release(c, form, &stored)?;
            }
            execute(c, "DELETE FROM record WHERE idx > ?1", [bound(i)])?;
            // archived records past `i`: their segment's valid end falls; its row and file stay
            let query = "UPDATE segment SET hi = CASE WHEN ?1 < lo THEN lo - 1 ELSE ?1 END WHERE hi > ?1";
            execute(c, query, [bound(i)]).map(drop)
        })
    }

    fn forget_records(&mut self, h: u64) -> Result<(), StoreFault> {
        self.op(|c| {
            let h = bound(h);
            let query = "SELECT steps_form, steps FROM record WHERE idx <= ?1 AND steps_form = 1";
            let raw = |row: &Row<'_>| -> Raw<(i64, Vec<u8>)> { Ok((row.get(0)?, row.get(1)?)) };
            for (form, stored) in all(c, query, [h], raw, Ok)? {
                chunks::release(c, form, &stored)?;
            }
            execute(c, "DELETE FROM record WHERE idx <= ?1", [h])?;
            // §4.4: a segment wholly at or below the horizon, or emptied by a truncation, loses its
            // row (its file is then unreferenced and collected); one that straddles the horizon
            // keeps its file and serves from h + 1
            execute(c, "DELETE FROM segment WHERE hi <= ?1 OR hi < lo", [h])?;
            let query = "UPDATE segment SET kept_from = ?1 + 1 WHERE lo <= ?1 AND (kept_from IS NULL OR kept_from <= ?1)";
            execute(c, query, [h]).map(drop)
        })
    }

    fn put_receipt(&mut self, r: &Receipt) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "INSERT INTO receipt (x, n, idx, generation, digest) VALUES (?1, ?2, ?3, ?4, ?5)";
            let (x, n, idx, generation) = (int(r.x)?, int(r.n)?, int(r.index)?, int(r.generation)?);
            let digest = receipt_digest(x, n, idx, generation);
            execute(c, query, params![x, n, idx, generation, digest]).map(drop)
        })
    }

    fn delete_receipts_below(&mut self, x: u64) -> Result<(), StoreFault> {
        self.op(|c| execute(c, "DELETE FROM receipt WHERE x < ?1", [bound(x)]).map(drop))
    }
}

impl OfferWrite for SqliteTx<'_> {
    fn put_offer(&mut self, executor: &Cre, offer: &OfferMeta) -> Result<(), StoreFault> {
        self.op(|c| {
            let query =
                "UPDATE executor SET offer_key = ?2, not_before = ?3, sched_state = ?4 WHERE cre = ?1";
            let values =
                params![keys::cre(executor), int(offer.key)?, opt_int(offer.not_before)?, offer.state];
            match execute(c, query, values)? {
                1 => Ok(()),
                _ => Err(misuse(format!("put_offer of {executor:?}, which is not live"))),
            }
        })
    }

    fn clear_due_delays(&mut self, now: u64) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "UPDATE executor INDEXED BY executor_delay SET not_before = NULL
                         WHERE not_before IS NOT NULL AND not_before <= ?1";
            execute(c, query, [bound(now)]).map(drop)
        })
    }
}

impl WorkerWrite for SqliteTx<'_> {
    fn put_credential(&mut self, r: &CredentialRow) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "INSERT INTO worker_credential (name, token_sha256, scoped, added, disabled, digest)
                         VALUES (?1, ?2, ?3, ?4, ?5, ?6)
                         ON CONFLICT (name) DO UPDATE SET token_sha256 = excluded.token_sha256,
                           scoped = excluded.scoped, added = excluded.added, disabled = excluded.disabled,
                           digest = excluded.digest";
            let scoped = i64::from(r.classes.is_some());
            let (added, disabled) = (int(r.added)?, opt_int(r.disabled)?);
            let mut classes = r.classes.clone().unwrap_or_default();
            classes.sort();
            classes.dedup();
            let digest = credential_digest(&r.name, &r.token_sha256, scoped, added, disabled, &classes);
            let stored = "SELECT digest FROM worker_credential WHERE name = ?1";
            let old = one(c, stored, [&r.name], |row| row.get::<_, Digest>(0), Ok)?;
            execute(c, query, params![r.name, r.token_sha256, scoped, added, disabled, digest])?;
            execute(c, "DELETE FROM worker_credential_class WHERE name = ?1", [&r.name])?;
            for class in &classes {
                let query = "INSERT INTO worker_credential_class (name, class) VALUES (?1, ?2)";
                execute(c, query, params![r.name, class])?;
            }
            self.changed(c, Set::Credentials, old.as_ref(), Some(&digest))
        })
    }

    fn renew_lease(&mut self, executor: &Cre, x: u64, expires: u64) -> Result<(), StoreFault> {
        self.op(|c| {
            let cre = keys::cre(executor);
            // the row is read and checked, then written with its new end and digest (§4.9)
            let found = one(c, &format!("{RIGHTS} WHERE r.cre = ?1"), [&cre], raw_right, Ok)?;
            let Some(raw) = found.filter(|(fields, ..)| u64::try_from(fields.2) == Ok(x)) else {
                return Err(misuse(format!("renew_lease of the right {x} of {cre}, which is not held")));
            };
            let mut fields = raw.0.clone();
            let (_, old) = right_member(raw)?;
            fields.6 = Some(int(expires)?);
            let digest = right_digest(&fields);
            let query = r#"UPDATE "right" SET lease_expires = ?2, digest = ?3 WHERE cre = ?1"#;
            execute(c, query, params![cre, fields.6, digest])?;
            execute(c, "UPDATE executor SET right_digest = ?2 WHERE cre = ?1", params![cre, digest])?;
            self.changed(c, Set::Rights, Some(&old), Some(&digest))
        })
    }
}

impl ExternalWrite for SqliteTx<'_> {
    fn put_exposure(&mut self, x: &Exposure) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "INSERT INTO exposure (alias, cre, digest) VALUES (?1, ?2, ?3)
                         ON CONFLICT (alias) DO UPDATE SET cre = excluded.cre, digest = excluded.digest";
            let cre = keys::cre(&x.cre);
            let digest = exposure_digest(&x.alias, &cre);
            let old = stored_exposure_digest(c, &x.alias)?;
            execute(c, query, params![x.alias, cre, digest])?;
            self.changed(c, Set::Exposures, old.as_ref(), Some(&digest))
        })
    }

    fn delete_exposure(&mut self, alias: &str) -> Result<(), StoreFault> {
        self.op(|c| {
            let Some(old) = stored_exposure_digest(c, alias)? else { return Ok(()) };
            execute(c, "DELETE FROM exposure WHERE alias = ?1", [alias])?;
            self.changed(c, Set::Exposures, Some(&old), None)
        })
    }

    fn insert_input(&mut self, i: &NewInput) -> Result<u64, StoreFault> {
        self.op(|c| {
            let query = "INSERT INTO input (alias, cre, body, submitted, fence) VALUES (?1, ?2, ?3, ?4, ?5)";
            let fence = i.fence.map(int).transpose()?;
            let (cre, submitted) = (keys::cre(&i.cre), int(i.submitted)?);
            execute(c, query, params![i.alias, cre, i.body, submitted, fence])?;
            // the id is SQLite's; the digest, which covers it, is written once it is known
            let id = c.last_insert_rowid();
            let digest = input_digest((id, &i.alias, &cre, &i.body, submitted, None, None, fence));
            execute(c, "UPDATE input SET digest = ?2 WHERE id = ?1", params![id, digest])?;
            uint(id)
        })
    }

    fn put_input(&mut self, i: &InputRow) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "UPDATE input SET alias = ?2, cre = ?3, body = ?4, submitted = ?5,
                           taken_idx = ?6, taken_generation = ?7, fence = ?8, digest = ?9 WHERE id = ?1";
            let (idx, generation) = match i.taken {
                Some((idx, generation)) => (Some(int(idx)?), Some(int(generation)?)),
                None => (None, None),
            };
            let fence = i.fence.map(int).transpose()?;
            let (id, cre, submitted) = (int(i.id)?, keys::cre(&i.cre), int(i.submitted)?);
            let digest = input_digest((id, &i.alias, &cre, &i.body, submitted, idx, generation, fence));
            let values = params![id, i.alias, cre, i.body, submitted, idx, generation, fence, digest];
            match execute(c, query, values)? {
                1 => Ok(()),
                _ => Err(misuse(format!("put_input of unknown input {}", i.id))),
            }
        })
    }

    fn delete_inputs_taken_through(&mut self, h: u64) -> Result<(), StoreFault> {
        self.op(|c| execute(c, "DELETE FROM input WHERE taken_idx <= ?1", [bound(h)]).map(drop))
    }

    fn insert_output_if_absent(&mut self, o: &NewOutput) -> Result<bool, StoreFault> {
        self.op(|c| {
            let query = "INSERT INTO output (cre, key, body, posted) VALUES (?1, ?2, ?3, ?4)
                         ON CONFLICT (cre, key) DO NOTHING";
            let (cre, posted) = (keys::cre(&o.cre), int(o.posted)?);
            if execute(c, query, params![cre, o.key, o.body, posted])? == 0 {
                return Ok(false);
            }
            // the sequence number is SQLite's; the digest, which covers it, is written once known
            let seq = c.last_insert_rowid();
            let digest = output_digest(seq, &cre, &o.key, &o.body, posted, 0);
            execute(c, "UPDATE output SET digest = ?2 WHERE seq = ?1", params![seq, digest])?;
            Ok(true)
        })
    }

    fn ack_outputs_through(&mut self, cre: &Cre, through: u64) -> Result<u64, StoreFault> {
        self.op(|c| {
            // each row is read and checked, then written acknowledged with its new digest
            let query = format!("SELECT {OUTPUT} FROM output WHERE cre = ?1 AND seq <= ?2 AND acked = 0");
            let rows = all(c, &query, params![keys::cre(cre), bound(through)], raw_output, checked_output)?;
            for (seq, cre, key, _, posted, _) in &rows {
                let query = "UPDATE output SET acked = 1, body = x'', digest = ?2 WHERE seq = ?1";
                execute(c, query, params![seq, output_digest(*seq, cre, key, &[], *posted, 1)])?;
            }
            Ok(rows.len() as u64)
        })
    }
}

impl CheckpointWrite for SqliteTx<'_> {
    fn put_checkpoint(&mut self, cp: &CheckpointRow) -> Result<(), StoreFault> {
        self.op(|c| {
            let query = "INSERT INTO checkpoint (idx, state) VALUES (?1, ?2)
                         ON CONFLICT (idx) DO UPDATE SET state = excluded.state";
            execute(c, query, params![int(cp.index)?, cp.state]).map(drop)
        })
    }

    fn delete_checkpoints_after(&mut self, i: u64) -> Result<(), StoreFault> {
        self.op(|c| execute(c, "DELETE FROM checkpoint WHERE idx > ?1", [bound(i)]).map(drop))
    }

    fn delete_checkpoints_before(&mut self, i: u64) -> Result<(), StoreFault> {
        self.op(|c| execute(c, "DELETE FROM checkpoint WHERE idx < ?1", [bound(i)]).map(drop))
    }
}
