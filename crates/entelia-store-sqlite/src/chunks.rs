//! Physical encoding of journal steps (`store-sqlite.md` §4.2): a record's encoded steps are
//! split into content-defined chunks, each stored once in `chunk` and referenced by id, so the
//! repeated parts of an executor's data across steps and records take space once. The encoding
//! is lossless and below the `Store` contract: `records` returns exactly the bytes
//! `append_record` was given.

use rusqlite::{Connection, OptionalExtension, params};

use entelia_engine::store::StoreFault;

use crate::tx::sql;

/// Steps shorter than this are stored as they are (`steps_form = 0`).
pub const INLINE_BELOW: usize = 4096;
const MIN_CHUNK: usize = 1024;
const MAX_CHUNK: usize = 16384;
/// A boundary where the rolling hash has these bits clear: about 4 KiB on average past
/// `MIN_CHUNK`. The high bits: they depend on the last 64 bytes, the low ones on only a few.
const MASK: u64 = ((1 << 12) - 1) << 52;

/// The gear table: 256 fixed pseudo-random words (splitmix64 of the index).
const GEAR: [u64; 256] = {
    let mut table = [0u64; 256];
    let mut i = 0;
    while i < 256 {
        let mut z = (i as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        table[i] = z ^ (z >> 31);
        i += 1;
    }
    table
};

/// Content-defined boundaries: a chunk ends where the gear hash of the bytes since its start
/// has `MASK` clear (after `MIN_CHUNK` bytes), or at `MAX_CHUNK`. An insertion changes only the
/// chunks around it.
pub fn split(bytes: &[u8]) -> Vec<&[u8]> {
    let mut chunks = Vec::new();
    let mut start = 0;
    while start < bytes.len() {
        let rest = &bytes[start..];
        let mut end = rest.len().min(MAX_CHUNK);
        let mut h: u64 = 0;
        for (i, b) in rest.iter().enumerate().take(end) {
            h = (h << 1).wrapping_add(GEAR[*b as usize]);
            if i + 1 >= MIN_CHUNK && h & MASK == 0 {
                end = i + 1;
                break;
            }
        }
        chunks.push(&rest[..end]);
        start += end;
    }
    chunks
}

/// FNV-1a, 64 bits: the index key, and a check of the bytes on every read (any one changed byte
/// changes it); chunks with the same key are told apart by their bytes.
fn key(bytes: &[u8]) -> i64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h = (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3);
    }
    h as i64
}

/// Stores `steps`; returns `(steps_form, stored)`: the bytes themselves, or the manifest of
/// chunk ids (8 bytes each, big-endian), each chunk's reference count raised by one.
pub fn put(c: &Connection, steps: &[u8]) -> Result<(i64, Vec<u8>), StoreFault> {
    if steps.len() < INLINE_BELOW {
        return Ok((0, steps.to_vec()));
    }
    let mut manifest = Vec::new();
    for chunk in split(steps) {
        let k = key(chunk);
        let mut find = c.prepare_cached("SELECT id, bytes FROM chunk WHERE h = ?1").map_err(sql)?;
        let mut rows = find.query([k]).map_err(sql)?;
        let mut found = None;
        while let Some(row) = rows.next().map_err(sql)? {
            let bytes: Vec<u8> = row.get(1).map_err(sql)?;
            if bytes == chunk {
                found = Some(row.get::<_, i64>(0).map_err(sql)?);
                break;
            }
        }
        let id = match found {
            Some(id) => {
                c.execute("UPDATE chunk SET refs = refs + 1 WHERE id = ?1", [id]).map_err(sql)?;
                id
            }
            None => {
                c.execute("INSERT INTO chunk (h, refs, bytes) VALUES (?1, 1, ?2)", params![k, chunk])
                    .map_err(sql)?;
                c.last_insert_rowid()
            }
        };
        manifest.extend_from_slice(&id.to_be_bytes());
    }
    Ok((1, manifest))
}

fn ids(manifest: &[u8]) -> Result<impl Iterator<Item = i64> + '_, StoreFault> {
    if manifest.len() % 8 != 0 {
        return Err(StoreFault::corrupt("a chunk manifest is not a list of ids"));
    }
    Ok(manifest.chunks_exact(8).map(|b| i64::from_be_bytes(b.try_into().unwrap_or_default())))
}

/// The steps a record was stored with.
pub fn get(c: &Connection, form: i64, stored: Vec<u8>) -> Result<Vec<u8>, StoreFault> {
    match form {
        0 => Ok(stored),
        1 => {
            let mut steps = Vec::new();
            let mut read = c.prepare_cached("SELECT h, bytes FROM chunk WHERE id = ?1").map_err(sql)?;
            for id in ids(&stored)? {
                let chunk: Option<(i64, Vec<u8>)> =
                    read.query_row([id], |row| Ok((row.get(0)?, row.get(1)?))).optional().map_err(sql)?;
                let (h, bytes) =
                    chunk.ok_or_else(|| StoreFault::corrupt(format!("chunk {id} is missing")))?;
                // Its key is a hash of its bytes: a changed byte, or a changed key, is found here.
                if key(&bytes) != h {
                    return Err(StoreFault::corrupt(format!("chunk {id} differs from its key")));
                }
                steps.extend(bytes);
            }
            Ok(steps)
        }
        _ => Err(StoreFault::corrupt(format!("steps_form {form}"))),
    }
}

/// Drops a removed record's references; a chunk no record refers to is deleted.
pub fn release(c: &Connection, form: i64, stored: &[u8]) -> Result<(), StoreFault> {
    if form != 1 {
        return Ok(());
    }
    for id in ids(stored)? {
        let refs: Option<i64> = c
            .query_row("SELECT refs FROM chunk WHERE id = ?1", [id], |row| row.get(0))
            .optional()
            .map_err(sql)?;
        match refs {
            Some(1) => c.execute("DELETE FROM chunk WHERE id = ?1", [id]).map_err(sql)?,
            Some(_) => c.execute("UPDATE chunk SET refs = refs - 1 WHERE id = ?1", [id]).map_err(sql)?,
            None => return Err(StoreFault::corrupt(format!("chunk {id} is missing"))),
        };
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chunks_cover_the_bytes_within_their_bounds_and_survive_an_insertion() {
        let bytes: Vec<u8> = (0u32..300_000).map(|i| (i.wrapping_mul(2_654_435_761) >> 13) as u8).collect();
        let chunks = split(&bytes);
        assert_eq!(chunks.concat(), bytes);
        assert!(chunks[..chunks.len() - 1].iter().all(|c| c.len() >= MIN_CHUNK && c.len() <= MAX_CHUNK));
        let mut changed = bytes.clone();
        changed.splice(150_000..150_000, *b"inserted");
        let after = split(&changed);
        let shared = after.iter().filter(|c| chunks.contains(c)).count();
        assert!(shared + 3 >= after.len(), "{shared} of {} chunks shared", after.len());
    }
}
