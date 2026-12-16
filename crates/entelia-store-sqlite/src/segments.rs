//! Archived journal segments (`store-sqlite.md` §4.3; `history-lifecycle.md` §5): consecutive
//! records moved out of the `record` table into an immutable file beside the store, losslessly.
//! `records` reads them back exactly; the Engine and the Store contract do not change.
//!
//! A segment file is written, synced and checked before the transaction that names it in
//! `segment` and deletes its rows, so a crash leaves either the rows or the file named by a row
//! (and perhaps a file named by none, which [`unreferenced`] lists). A truncation inside or below a
//! segment lowers its valid end `hi` and keeps its row; only a forget deletes a row (§4.4), and
//! then a collection removes the file once no read can name it.
//!
//! The records are compressed in blocks of consecutive records, each one zstd frame, so the
//! repetition between successive records (an executor's data, carried whole by each record)
//! compresses, and a read decompresses only the blocks it needs. File layout, integers
//! little-endian:
//! - `MAGIC`;
//! - blocks: each a zstd frame of its records' encodings, one after another: `index u64`,
//!   `generation u64`, `actor` (u32 length, UTF-8), `steps` (u32 length, bytes), `decl` (u8 0 or
//!   1, then u32 length and bytes);
//! - a table, one entry per record: the block's `offset u64` and `length u64` in the file, the
//!   record's `offset u64` and `length u64` in the decompressed block, the SHA-256 of its bytes;
//! - a footer: `lo u64`, `count u64`, `table offset u64`, SHA-256 of every byte before it.

use std::fs::File;
use std::io::{BufWriter, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use entelia_engine::store::StoreFault;
use rusqlite::Connection;
use sha2::{Digest, Sha256};

const MAGIC: &[u8; 8] = b"ENTSEG02";
const ENTRY: u64 = 4 * 8 + 32;
const FOOTER: u64 = 3 * 8 + 32;
/// Records per block, at most; a block also ends once its records reach `BLOCK_BYTES`.
pub const BLOCK_RECORDS: u64 = 64;
pub const BLOCK_BYTES: usize = 32 << 20;
const LEVEL: i32 = 3;

/// One archived record, as the `record` table holds it (steps decoded from chunks).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Archived {
    pub index: u64,
    pub generation: u64,
    pub actor: String,
    pub steps: Vec<u8>,
    pub decl: Option<Vec<u8>>,
}

/// The archive directory of the store this connection opened: `<store>.archive`; none in memory.
pub fn dir(conn: &Connection) -> Option<PathBuf> {
    conn.path().filter(|p| !p.is_empty()).map(|p| PathBuf::from(format!("{p}.archive")))
}

fn corrupt(file: &Path, what: impl std::fmt::Display) -> StoreFault {
    StoreFault::corrupt(format!("archived segment {}: {what}", file.display()))
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend((bytes.len() as u32).to_le_bytes());
    out.extend(bytes);
}

fn encode(r: &Archived, out: &mut Vec<u8>) {
    out.extend(r.index.to_le_bytes());
    out.extend(r.generation.to_le_bytes());
    put_bytes(out, r.actor.as_bytes());
    put_bytes(out, &r.steps);
    match &r.decl {
        None => out.push(0),
        Some(d) => {
            out.push(1);
            put_bytes(out, d);
        }
    }
}

/// The SHA-256 of a record's encoding: the digest its row carries (§4.7), and its hash in the
/// table of a segment that archives it.
pub fn digest(r: &Archived) -> [u8; 32] {
    let mut bytes = Vec::with_capacity(r.steps.len() + r.decl.as_ref().map_or(0, Vec::len) + 64);
    encode(r, &mut bytes);
    Sha256::digest(&bytes).into()
}

/// Creates the archive directory `dir` if absent, its own name synced in its parent: a row may
/// name a file in it only once the directory too survives power loss.
pub fn create_dir(dir: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    match dir.parent().filter(|p| !p.as_os_str().is_empty()) {
        Some(parent) => File::open(parent)?.sync_all(),
        None => File::open(".")?.sync_all(),
    }
}

/// A segment file being written: blocks appended one at a time, then the table and footer.
pub struct Writer {
    out: BufWriter<File>,
    temporary: PathBuf,
    target: PathBuf,
    hasher: Sha256,
    written: u64,
    table: Vec<u8>,
    lo: Option<u64>,
    next: u64,
    count: u64,
}

impl Writer {
    /// Starts the new file `name` in `dir` (written to a temporary file until [`Writer::finish`]).
    pub fn create(dir: &Path, name: &str) -> std::io::Result<Self> {
        create_dir(dir)?;
        let target = dir.join(name);
        if target.exists() {
            return Err(std::io::Error::new(std::io::ErrorKind::AlreadyExists, name.to_string()));
        }
        let temporary = dir.join(format!("{name}.tmp"));
        let file = std::fs::OpenOptions::new().write(true).create_new(true).open(&temporary)?;
        let mut w = Writer {
            out: BufWriter::new(file),
            temporary,
            target,
            hasher: Sha256::new(),
            written: 0,
            table: Vec::new(),
            lo: None,
            next: 0,
            count: 0,
        };
        w.put(MAGIC)?;
        Ok(w)
    }

    fn put(&mut self, bytes: &[u8]) -> std::io::Result<()> {
        self.out.write_all(bytes)?;
        self.hasher.update(bytes);
        self.written += bytes.len() as u64;
        Ok(())
    }

    /// Appends `records` (consecutive, following the previous block's) as one block.
    pub fn block(&mut self, records: &[Archived]) -> std::io::Result<()> {
        let mut plain = Vec::new();
        let mut entries = Vec::with_capacity(records.len());
        for r in records {
            if self.lo.is_some() && r.index != self.next {
                return Err(std::io::Error::other(format!("record {} after {}", r.index, self.next - 1)));
            }
            self.lo.get_or_insert(r.index);
            self.next = r.index + 1;
            let start = plain.len();
            encode(r, &mut plain);
            entries.push((start as u64, (plain.len() - start) as u64, Sha256::digest(&plain[start..])));
        }
        let frame = zstd::bulk::compress(&plain, LEVEL)?;
        let at = self.written;
        self.put(&frame)?;
        for (offset, length, sha) in entries {
            for v in [at, frame.len() as u64, offset, length] {
                self.table.extend(v.to_le_bytes());
            }
            self.table.extend(sha);
            self.count += 1;
        }
        Ok(())
    }

    /// Writes the table and footer, syncs the file, names it, syncs the directory. Returns the
    /// file and its checksum.
    pub fn finish(mut self) -> std::io::Result<(PathBuf, [u8; 32])> {
        let table_offset = self.written;
        let table = std::mem::take(&mut self.table);
        self.put(&table)?;
        let (lo, count) = (self.lo.unwrap_or(0), self.count);
        for v in [lo, count, table_offset] {
            self.put(&v.to_le_bytes())?;
        }
        let whole: [u8; 32] = self.hasher.clone().finalize().into();
        self.out.write_all(&whole)?;
        let file = self.out.into_inner().map_err(|e| e.into_error())?;
        file.sync_all()?;
        drop(file);
        if self.target.exists() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::AlreadyExists,
                self.target.display().to_string(),
            ));
        }
        std::fs::rename(&self.temporary, &self.target)?;
        if let Some(dir) = self.target.parent() {
            File::open(dir)?.sync_all()?;
        }
        Ok((self.target.clone(), whole))
    }

    /// Removes the temporary file of an abandoned write.
    pub fn abandon(self) {
        let _ = std::fs::remove_file(&self.temporary);
    }
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"))
}

/// The segment's `(table offset, count)` from its footer, checked against its row's `lo`.
fn footer(f: &mut File, file: &Path, lo: u64) -> Result<(u64, u64), StoreFault> {
    let size = f.metadata().map_err(|e| corrupt(file, e))?.len();
    if size < MAGIC.len() as u64 + FOOTER {
        return Err(corrupt(file, "too short"));
    }
    let mut footer = vec![0; FOOTER as usize];
    f.seek(SeekFrom::Start(size - FOOTER))
        .and_then(|_| f.read_exact(&mut footer))
        .map_err(|e| corrupt(file, e))?;
    let (first, count, table) = (u64_at(&footer, 0), u64_at(&footer, 8), u64_at(&footer, 16));
    if first != lo || count.checked_mul(ENTRY).and_then(|t| table.checked_add(t)) != Some(size - FOOTER) {
        return Err(corrupt(file, "its footer does not match its row"));
    }
    Ok((table, count))
}

/// Reads the records `from ..= to` of the segment file `file`, checking each against its hash,
/// ending with the first record that brings the bytes read (steps and declaration) to `budget` or
/// more. Besides the records, one block is decoded at a time. `lo` is the segment's first index,
/// as its row names it.
pub fn read(file: &Path, lo: u64, from: u64, to: u64, budget: u64) -> Result<Vec<Archived>, StoreFault> {
    let mut f = File::open(file).map_err(|e| corrupt(file, format!("cannot be opened: {e}")))?;
    let (table, count) = footer(&mut f, file, lo)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let (from, to) = (from.max(lo), to.min(lo + count - 1));
    if from > to {
        return Ok(Vec::new());
    }
    let mut entries = vec![0; ((to - from + 1) * ENTRY) as usize];
    f.seek(SeekFrom::Start(table + (from - lo) * ENTRY))
        .and_then(|_| f.read_exact(&mut entries))
        .map_err(|e| corrupt(file, e))?;
    let mut out = Vec::new();
    let mut read = 0u64;
    let mut block: Option<(u64, Vec<u8>)> = None;
    for (k, entry) in entries.chunks(ENTRY as usize).enumerate() {
        if !out.is_empty() && read >= budget {
            break;
        }
        let index = from + k as u64;
        let (at, length, offset, size) =
            (u64_at(entry, 0), u64_at(entry, 8), u64_at(entry, 16), u64_at(entry, 24));
        if block.as_ref().is_none_or(|(b, _)| *b != at) {
            if at.checked_add(length).is_none_or(|end| end > table) {
                return Err(corrupt(file, "a block outside the file"));
            }
            let mut frame = vec![0; length as usize];
            f.seek(SeekFrom::Start(at))
                .and_then(|_| f.read_exact(&mut frame))
                .map_err(|e| corrupt(file, e))?;
            let plain =
                zstd::stream::decode_all(&frame[..]).map_err(|e| corrupt(file, format!("a block: {e}")))?;
            block = Some((at, plain));
        }
        let plain = &block.as_ref().expect("read above").1;
        let bytes = offset
            .checked_add(size)
            .and_then(|end| plain.get(offset as usize..end as usize))
            .ok_or_else(|| corrupt(file, format!("record {index} outside its block")))?;
        if Sha256::digest(bytes).as_slice() != &entry[32..] {
            return Err(corrupt(file, format!("record {index} differs from its hash")));
        }
        let record =
            decode(bytes).ok_or_else(|| corrupt(file, format!("record {index} cannot be decoded")))?;
        if record.index != index {
            return Err(corrupt(file, format!("record {} is in the place of {index}", record.index)));
        }
        read = read.saturating_add((record.steps.len() + record.decl.as_ref().map_or(0, Vec::len)) as u64);
        out.push(record);
    }
    Ok(out)
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = (self.0.get(..n)?, self.0.get(n..)?);
        self.0 = rest;
        Some(head)
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn field(&mut self) -> Option<Vec<u8>> {
        let n = u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize;
        Some(self.take(n)?.to_vec())
    }
}

fn decode(bytes: &[u8]) -> Option<Archived> {
    let mut c = Cursor(bytes);
    let (index, generation) = (c.u64()?, c.u64()?);
    let actor = String::from_utf8(c.field()?).ok()?;
    let steps = c.field()?;
    let decl = match c.take(1)?[0] {
        0 => None,
        1 => Some(c.field()?),
        _ => return None,
    };
    c.0.is_empty().then_some(Archived { index, generation, actor, steps, decl })
}

/// Checks a whole segment file: its checksum, then every record against its hash, a block at a
/// time. Returns the checksum.
pub fn check(file: &Path, lo: u64) -> Result<[u8; 32], StoreFault> {
    let mut f = File::open(file).map_err(|e| corrupt(file, format!("cannot be opened: {e}")))?;
    let size = f.metadata().map_err(|e| corrupt(file, e))?.len();
    if size < MAGIC.len() as u64 + FOOTER {
        return Err(corrupt(file, "too short"));
    }
    let mut hasher = Sha256::new();
    let mut left = size - 32;
    let mut buffer = vec![0; 1 << 20];
    while left > 0 {
        let n = left.min(buffer.len() as u64) as usize;
        f.read_exact(&mut buffer[..n]).map_err(|e| corrupt(file, e))?;
        hasher.update(&buffer[..n]);
        left -= n as u64;
    }
    let mut recorded = [0u8; 32];
    f.read_exact(&mut recorded).map_err(|e| corrupt(file, e))?;
    let actual: [u8; 32] = hasher.finalize().into();
    if actual != recorded {
        return Err(corrupt(file, "its bytes differ from its checksum"));
    }
    let (_, count) = footer(&mut f, file, lo)?;
    let mut at = lo;
    while at < lo + count {
        // A block's records at most, and about 8 MiB of them: each is checked, then dropped.
        let last = (at + BLOCK_RECORDS - 1).min(lo + count - 1);
        let checked = read(file, lo, at, last, 8 << 20)?;
        at = checked.last().map_or(last, |r| r.index) + 1;
    }
    Ok(actual)
}

/// Files in `dir` that `named` does not contain: segments whose transaction never committed, and
/// temporary files of an interrupted write.
pub fn unreferenced(dir: &Path, named: &[String]) -> std::io::Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let entries = match std::fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(out),
        Err(e) => return Err(e),
    };
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().to_string();
        if name.starts_with("seg-") && !named.contains(&name) {
            out.push(entry.path());
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(index: u64, steps: usize, decl: bool) -> Archived {
        Archived {
            index,
            generation: 1 + index % 3,
            actor: format!("gen:{index}"),
            steps: (0..steps).map(|k| (k * 7 + index as usize) as u8).collect(),
            decl: decl.then(|| vec![index as u8; 5]),
        }
    }

    fn write(
        dir: &Path,
        name: &str,
        records: &[Archived],
        per_block: usize,
    ) -> std::io::Result<(PathBuf, [u8; 32])> {
        let mut w = Writer::create(dir, name)?;
        for block in records.chunks(per_block) {
            w.block(block)?;
        }
        w.finish()
    }

    #[test]
    fn a_segment_reads_back_exactly_and_any_changed_byte_is_found() {
        let dir = tempfile::tempdir().unwrap();
        let records: Vec<_> = (10..30).map(|i| record(i, (i as usize) * 37, i % 2 == 0)).collect();
        let (file, whole) = write(dir.path(), "seg-a", &records, 6).unwrap();
        assert_eq!(check(&file, 10).unwrap(), whole);
        assert_eq!(read(&file, 10, 0, u64::MAX, u64::MAX).unwrap(), records);
        assert_eq!(read(&file, 10, 15, 17, u64::MAX).unwrap(), records[5..8]);
        assert_eq!(read(&file, 10, 16, 23, u64::MAX).unwrap(), records[6..14], "across blocks");
        assert!(read(&file, 10, 30, 40, u64::MAX).unwrap().is_empty());
        let size = |r: &Archived| (r.steps.len() + r.decl.as_ref().map_or(0, Vec::len)) as u64;
        let budget = size(&records[0]) + size(&records[1]) + 1;
        assert_eq!(
            read(&file, 10, 0, u64::MAX, budget).unwrap(),
            records[..3],
            "ends with the record reaching the budget"
        );
        assert_eq!(read(&file, 10, 0, u64::MAX, 1).unwrap(), records[..1], "at least one record");
        assert!(read(&file, 11, 0, u64::MAX, u64::MAX).is_err(), "a row naming another first index");
        let bytes = std::fs::read(&file).unwrap();
        for at in [MAGIC.len() + 3, bytes.len() / 2, bytes.len() - FOOTER as usize - 5, bytes.len() - 1] {
            let mut bad = bytes.clone();
            bad[at] ^= 1;
            std::fs::write(&file, &bad).unwrap();
            assert!(check(&file, 10).is_err(), "byte {at}: the check finds it");
            assert!(
                read(&file, 10, 0, u64::MAX, u64::MAX).is_err() || at >= bytes.len() - 32,
                "byte {at}: a read finds it"
            );
        }
        std::fs::remove_file(&file).unwrap();
        assert!(
            read(&file, 10, 0, u64::MAX, u64::MAX).is_err(),
            "a missing segment is an error, never an empty history"
        );
        assert!(write(dir.path(), "seg-b", &records, 64).is_ok());
        assert!(write(dir.path(), "seg-b", &records, 64).is_err(), "never replaced");
        assert!(
            Writer::create(dir.path(), "seg-c")
                .unwrap()
                .block(&[records[0].clone(), records[2].clone()])
                .is_err()
        );
        let left = unreferenced(dir.path(), &["seg-b".into()]).unwrap();
        assert_eq!(left, vec![dir.path().join("seg-c.tmp")], "an abandoned write is a leftover");
    }

    #[test]
    fn repetition_between_records_compresses() {
        let dir = tempfile::tempdir().unwrap();
        // each record carries the whole, growing data, as a `comp` does
        let records: Vec<_> = (1..=128)
            .map(|i| Archived {
                index: i,
                generation: 1,
                actor: "gen:0".into(),
                steps: (0..i * 400).map(|k| (k * 2654435761 % 251) as u8).collect(),
                decl: None,
            })
            .collect();
        let logical: usize = records.iter().map(|r| r.steps.len()).sum();
        let (file, _) = write(dir.path(), "seg-r", &records, BLOCK_RECORDS as usize).unwrap();
        let stored = std::fs::metadata(&file).unwrap().len() as usize;
        assert!(stored * 20 < logical, "{stored} bytes for {logical}");
        assert_eq!(read(&file, 1, 1, 128, u64::MAX).unwrap(), records);
    }
}
