//! The integrity of the rows that decide access (`store-sqlite.md` §4.9): the Worker credentials,
//! the exposures and the held rights. Each row carries a digest, as the rows of §4.7 do. A digest
//! does not show that a row is missing, or that an older row was put back; either could give back
//! access that was taken away. The one row of `access` shows both: for each of the three tables the
//! number of its rows and the sum of their digests, and the journal position it was written at.

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

use entelia_engine::store::StoreFault;
use rusqlite::{Connection, OptionalExtension, params};

use crate::tx::{self, sql};

pub(crate) type Digest = [u8; 32];

/// The digest of no row: `executor.right_digest` of an executor without a right.
pub(crate) const NONE: Digest = [0; 32];

/// A table whose rows decide access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Set {
    Credentials,
    Exposures,
    Rights,
}

impl Set {
    fn name(self) -> &'static str {
        match self {
            Set::Credentials => "Worker credentials",
            Set::Exposures => "exposures",
            Set::Rights => "rights",
        }
    }
}

/// The rows of one table: how many, and the sum of their digests modulo 2^256. The sum changes
/// with one row at a time, whatever the size of the table.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Sum {
    rows: i64,
    sum: Digest,
}

impl Sum {
    pub(crate) fn add(&mut self, digest: &Digest) {
        self.rows += 1;
        self.sum = added(&self.sum, digest);
    }

    fn remove(&mut self, digest: &Digest) {
        self.rows -= 1;
        // minus `d` is plus its two's complement: every bit inverted, plus one
        let mut one = NONE;
        one[0] = 1;
        self.sum = added(&added(&self.sum, &digest.map(|b| !b)), &one);
    }
}

/// `a + b` modulo 2^256, little-endian.
fn added(a: &Digest, b: &Digest) -> Digest {
    let mut out = NONE;
    let mut carry = 0u16;
    for i in 0..32 {
        carry += u16::from(a[i]) + u16::from(b[i]);
        out[i] = carry as u8;
        carry >>= 8;
    }
    out
}

/// Where the journal stands: the meta row's generation, length and next right identity. Every
/// transition moves it, so an `access` row older than the last transition differs from the meta row.
pub(crate) type Position = (i64, i64, i64);

/// The row of `access`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Root {
    pub(crate) position: Position,
    pub(crate) credentials: Sum,
    pub(crate) exposures: Sum,
    pub(crate) rights: Sum,
}

impl Root {
    /// Reads the row and checks it: its own digest, and its position against the meta row's.
    pub(crate) fn read(c: &Connection) -> Result<Root, StoreFault> {
        let query = "SELECT generation, journal_length, next_right, credentials, credential_sum,
                       exposures, exposure_sum, rights, right_sum, digest FROM access WHERE id = 1";
        let found = c
            .prepare_cached(query)
            .map_err(sql)?
            .query_row([], |r| {
                let root = Root {
                    position: (r.get(0)?, r.get(1)?, r.get(2)?),
                    credentials: Sum { rows: r.get(3)?, sum: r.get(4)? },
                    exposures: Sum { rows: r.get(5)?, sum: r.get(6)? },
                    rights: Sum { rows: r.get(7)?, sum: r.get(8)? },
                };
                Ok((root, r.get::<_, Digest>(9)?))
            })
            .optional()
            .map_err(sql)?;
        let Some((root, digest)) = found else {
            return Err(StoreFault::corrupt("the access row is missing"));
        };
        if root.digest() != digest {
            return Err(StoreFault::corrupt("the access row differs from its digest"));
        }
        if root.position != position(c)? {
            tx::checked_meta(c)?; // the meta row's own damage, if it is that
            return Err(StoreFault::corrupt("the access row is not of the meta row's journal position"));
        }
        Ok(root)
    }

    pub(crate) fn write(&self, c: &Connection) -> Result<(), StoreFault> {
        let query = "INSERT INTO access (id, generation, journal_length, next_right, credentials,
                       credential_sum, exposures, exposure_sum, rights, right_sum, digest)
                     VALUES (1, ?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)
                     ON CONFLICT (id) DO UPDATE SET generation = excluded.generation,
                       journal_length = excluded.journal_length, next_right = excluded.next_right,
                       credentials = excluded.credentials, credential_sum = excluded.credential_sum,
                       exposures = excluded.exposures, exposure_sum = excluded.exposure_sum,
                       rights = excluded.rights, right_sum = excluded.right_sum, digest = excluded.digest";
        let (generation, journal_length, next_right) = self.position;
        let values = params![
            generation,
            journal_length,
            next_right,
            self.credentials.rows,
            self.credentials.sum,
            self.exposures.rows,
            self.exposures.sum,
            self.rights.rows,
            self.rights.sum,
            self.digest(),
        ];
        c.prepare_cached(query).map_err(sql)?.execute(values).map_err(sql).map(drop)
    }

    /// The SHA-256 of every other column, in order.
    fn digest(&self) -> Digest {
        use sha2::{Digest as _, Sha256};
        let mut h = Sha256::new();
        h.update(b"access");
        let (generation, journal_length, next_right) = self.position;
        for v in [generation, journal_length, next_right] {
            h.update(v.to_le_bytes());
        }
        for s in [self.credentials, self.exposures, self.rights] {
            h.update(s.rows.to_le_bytes());
            h.update(s.sum);
        }
        h.finalize().into()
    }

    pub(crate) fn of(&self, set: Set) -> Sum {
        match set {
            Set::Credentials => self.credentials,
            Set::Exposures => self.exposures,
            Set::Rights => self.rights,
        }
    }

    pub(crate) fn set(&mut self, set: Set, sum: Sum) {
        match set {
            Set::Credentials => self.credentials = sum,
            Set::Exposures => self.exposures = sum,
            Set::Rights => self.rights = sum,
        }
    }

    /// One row of `set` written: `old` (its digest before, if it was there) becomes `new`.
    pub(crate) fn change(&mut self, set: Set, old: Option<&Digest>, new: Option<&Digest>) {
        let mut sum = self.of(set);
        if let Some(old) = old {
            sum.remove(old);
        }
        if let Some(new) = new {
            sum.add(new);
        }
        self.set(set, sum);
    }
}

/// The meta row's position; zeros before `init`.
pub(crate) fn position(c: &Connection) -> Result<Position, StoreFault> {
    let query = "SELECT generation, journal_length, next_right FROM meta WHERE id = 1";
    let mut statement = c.prepare_cached(query).map_err(sql)?;
    let found = statement.query_row([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)));
    Ok(found.optional().map_err(sql)?.unwrap_or_default())
}

/// One row of a set: its key, its other unique column, its digest (the row checked against it).
/// A credential: name, token digest. An exposure: alias, executor.
pub(crate) struct Member {
    pub(crate) key: String,
    pub(crate) other: Vec<u8>,
    pub(crate) digest: Digest,
}

/// The rows a set has, as the `access` row says.
pub(crate) struct Known {
    by_key: HashMap<String, Digest>,
    others: HashSet<Vec<u8>>,
}

impl Known {
    /// Checks what a lookup by `key` found: the row the set has for it, or no row if it has none.
    pub(crate) fn expect(&self, set: Set, key: &str, found: Option<&Digest>) -> Result<(), StoreFault> {
        match (self.by_key.get(key), found) {
            (None, None) => Ok(()),
            (Some(has), Some(found)) if has == found => Ok(()),
            (Some(_), None) => Err(missing(set, key)),
            _ => Err(StoreFault::corrupt(format!(
                "{}: the row of {key:?} is not the last written",
                set.name()
            ))),
        }
    }

    /// Checks that a lookup by the other unique column that found no row has none to find.
    pub(crate) fn expect_none(&self, set: Set, other: &[u8]) -> Result<(), StoreFault> {
        if self.others.contains(other) { Err(missing(set, "another key")) } else { Ok(()) }
    }

    /// Checks that a list of the whole set has every row (each checked by [`Known::expect`]).
    pub(crate) fn expect_count(&self, set: Set, rows: usize) -> Result<(), StoreFault> {
        if rows == self.by_key.len() { Ok(()) } else { Err(missing(set, "a list")) }
    }
}

fn missing(set: Set, key: &str) -> StoreFault {
    StoreFault::corrupt(format!("{}: a row is missing ({key:?})", set.name()))
}

/// Checks the whole table of `set` against `root`: every row against its digest, their number
/// and the sum of their digests.
fn load(c: &Connection, set: Set, root: &Root) -> Result<Known, StoreFault> {
    let members = tx::members(c, set)?;
    let mut sum = Sum::default();
    for m in &members {
        sum.add(&m.digest);
    }
    if sum != root.of(set) {
        return Err(StoreFault::corrupt(format!(
            "{}: {} rows, not the {} the access row records, or one of them is not the last written",
            set.name(),
            sum.rows,
            root.of(set).rows
        )));
    }
    let mut known = Known { by_key: HashMap::new(), others: HashSet::new() };
    for m in members {
        known.by_key.insert(m.key, m.digest);
        known.others.insert(m.other);
    }
    Ok(known)
}

/// The rows `set` has, by `root`. The whole table is read and checked once for each state of it;
/// the result is remembered by the sum it was checked against, so it can never stand for another
/// state. It is only what to expect: the caller reads the root, and the row it uses, from the store
/// every time, and compares.
pub(crate) fn known(c: &Connection, set: Set, root: &Root) -> Result<Arc<Known>, StoreFault> {
    type Remembered = (Set, Sum, Arc<Known>);
    static LAST: Mutex<Vec<Remembered>> = Mutex::new(Vec::new());
    /// Both sets of a few stores, and a state or two that older readers still see.
    const KEPT: usize = 16;
    let sum = root.of(set);
    let last = || LAST.lock().unwrap_or_else(|p| p.into_inner());
    if let Some((_, _, known)) = last().iter().find(|(s, at, _)| *s == set && *at == sum) {
        return Ok(Arc::clone(known));
    }
    let known = Arc::new(load(c, set, root)?);
    let mut last = last();
    if last.len() >= KEPT {
        last.remove(0);
    }
    last.push((set, sum, Arc::clone(&known)));
    Ok(known)
}

/// Checks every row that decides access, from the store: the `access` row, and the three tables
/// against it. Returns the number of rows.
pub(crate) fn check(c: &Connection) -> Result<u64, StoreFault> {
    let root = Root::read(c)?;
    let mut rows = 0;
    for set in [Set::Credentials, Set::Exposures, Set::Rights] {
        load(c, set, &root)?;
        rows += root.of(set).rows as u64;
    }
    Ok(rows)
}
