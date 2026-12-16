# History lifecycle: bounded memory, archival and retention

**Status:** planned 2026-12-14. Part of the Phase I gate (entelia-app
`docs/plans/implementation-directive.md` F.1). It supersedes "Retention (later)" in
[`journal-storage.md`](journal-storage.md).

Constraints:
- No Formal change and no new Engine primitive.
- The Engine keeps program data opaque.
- Every step below changes the physical representation only. The exception is §6, which changes
  the restore contract and waits for approval.

## 1. What grows today (entelia 07d286b, SQLite store)

| Table | Grows by | Removed today |
|---|---|---|
| record (+ chunk) | one per commit | only by a restore's truncation |
| receipt | one per commit | never |
| checkpoint | one per `checkpoint_interval_records` (10,000) | only after a restore point |
| input | one per external input | never (taken ones stay, for their status) |
| output | one per posted output | never |
| exposure | one per alias | with its executor? (to check) |
| chunk | per distinct payload chunk | when its last record goes |

Replay, `verify` and restore read `records(from, to)` into one `Vec`, so memory grows with the
range. A checkpoint encodes the whole state inside the write transaction.

## 2. Bounded-memory reading (no contract change) — implemented

Replay (restore, `state_at`) and `verify` read the journal in batches with
`records_within(from, to, budget)`: at most `RECORD_BATCH` (256) records, and the store stops on
the bytes it has actually read (steps and declaration), ending with the first record that brings
them to `BATCH_BYTES` (8 MiB) or more, never before one record. A batch is therefore at most
8 MiB plus one record, whatever the sizes of the records before it (an estimate from the last
batch, as first built, could be exceeded by a large record after small ones). Live rows are read
one at a time from the statement; archived records one decoded block at a time. All batches are
inside one read transaction, so every batch comes from the same snapshot. They check the indexes are consecutive across batches: a missing record is a
gap, never a shorter history. `verify` keeps only checkpoint indexes and reads each checkpoint
when the replay reaches it. Peak memory is one batch, one checkpoint and the state being rebuilt.

The admin reads are bounded the same way. A `/v1/admin/journal` page is at most `limit` records
and at most `PAGE_BYTES` (16 MiB) plus one record: a page may be shorter than its limit, and the
reader goes on from its last index plus one. `GET /v1/admin/snapshot` without `prefix` carries the
whole journal only up to `SNAPSHOT_BYTES` (64 MiB); beyond it the answer is `413 too_large`,
after reading at most that plus one record, and the journal is read by pages. `Engine::snapshot()`
stays whole for tests and the oracle.

Tests (`entelia-store-sqlite/tests/checkpoints.rs`):
- `replay_across_record_batches_is_the_whole_replay`: restores at and around the batch boundaries
  equal checkpointed restores, and a record removed from the second batch is a gap.
- Still needed: a peak-memory measurement independent of N (§7 harness).

## 3. Checkpoints off the write path (no contract change) — implemented

1. Read the state at index `i` in a read transaction.
2. Encode, compress and checksum it outside any transaction.
3. Install it in a short write transaction. The write checks that the generation is unchanged and
   that `i ≤ journal_length`; otherwise it drops the checkpoint and does not retry it now.

Test: `a_checkpoint_read_before_a_restore_is_never_installed`.

A failed or abandoned checkpoint never delays commits: the existing failure counter stays, with
backoff. Only the checkpoints a supported restore needs are kept: the latest, plus those inside
the restore horizon (§6). Under full history (§5), old ones go to the archive with their segment.

## 4. Encoding (no contract change)

- Chunk deduplication stays. Its I/O is measured per commit:
  - SQL statements;
  - encode and decode time;
  - cache hits;
  - WAL growth;
  - writer wait.
- Block compression (zstd) of chunk bytes, with a format flag per chunk. Adopted only if the
  measured saving and cost justify it.
- Binary delta only if dedup plus compression measurably leave a large share.
- Logical records read back byte-identical (the existing chunk tests, plus compressed variants).

## 5. Lossless archival of sealed segments (no contract change) — implemented in the SQLite store

- The journal is divided into segments of consecutive records.
- **Sealing:** a segment is sealed once it lies wholly below the latest checkpoint.
- **Archival** of a sealed segment, in order:
  1. Write an immutable segment file (header, records, zstd blocks, SHA-256 per block and for
     the whole) to a local directory or an object store. The Engine knows only "put bytes,
     get bytes".
  2. Read it back and verify it against the live records.
  3. In one write transaction, replace the segment's record rows with one `segment` row: range,
     generations, encoding version, checksum, location.
- `records`/`records_batch` over an archived range read the segment file. The logical journal is
  unchanged, so replay, `verify`, export, restore to any prefix, receipts and `outcome()` still
  hold.
- An archived range is never reported `rolled_back` for want of rows. `outcome()` uses the
  segment row's generation range.
- **Truncation** (restore) to a point inside an archived segment marks the segment's valid end;
  the file stays immutable. A later segment starts at the new journal end.
- **Crash safety:** a segment row is written only after its file is durable and verified. A file
  with no row is garbage; it is collected later.
- **Chunk GC:** chunk reference counts drop in the transaction that removes the archived rows.
- Archives are part of backup. `entelia-server backup` copies the store and lists the segments it
  needs; `verify` checks their checksums.

Tests:
- Restore to every prefix of a history whose older half is archived: same states as before.
- `outcome()` of an archived commit.
- Crashes injected between the archival steps.
- A missing or corrupt segment is reported, never read as an empty history.

## 6. Bounded retention (changes the restore contract: needs approval)

Permanently deleting a prefix makes restores before a point impossible. That is a new contract,
specified separately and approved before implementation. It must state:

- the earliest supported restore point, and what restore, `verify` and export answer before it;
- receipts older than the point (`outcome()` there: a distinct "beyond retention" answer, never
  `rolled_back`);
- input and output rows older than the point (status queries answer "beyond retention");
- that right identifiers, generations and identities are never reused or renumbered;
- external artifacts: what a state restorable within the horizon refers to must still exist
  (Workspace retention, package artifacts in the lock).

This is the I0′ line. Until it is approved, the system keeps full history, archived.

## 7. Measurements (before and after each step)

Per workload:
- commit latency p50, p95 and p99, and writer wait;
- bytes per record, active and archived;
- receipt, input and output rows;
- replay and restore time;
- peak memory;
- checkpoint, archive and GC cost.

Harness: `cargo run --release -p entelia-store-sqlite --example measure 6` (history growth: one
executor whose data grows `ENTELIA_MEASURE_TURN_BYTES` each turn, a whole-data `comp` every turn).
First run (2026-12-14; 2,000 turns of 200 B; SQLite with WAL, ext4 SSD; the store size includes
the WAL):

| turns | commit p50 / p99 ms | data | logical journal | store | store per record |
|---|---|---|---|---|---|
| 200 | 1.24 / 3.15 | 39 KiB | 3.8 MiB | 6.4 MiB | 33.5 KB |
| 1,000 | 2.59 / 5.21 | 195 KiB | 95.5 MiB | 15.9 MiB | 16.6 KB |
| 2,000 | 4.41 / 7.47 | 390 KiB | 381.7 MiB | 36.0 MiB | 18.9 KB |

At 2,000 turns:
- `verify` took 600 ms.
- A checkpoint took 3 ms.
- Restore from `M0` to 1,999 took 501 ms, and to 1,000 took 257 ms.
- Peak memory was 33 MiB after `verify`, against 14 MiB before it. With count-only batches it
  was 102 MiB, the case the byte bound was added for.

Read:
- Deduplication keeps the store about 10× below the logical journal. It still grows by about
  18 KB per record for 200 B of new content: the changed chunks (4 KiB average) plus each
  record's list of chunk references for the whole data.
- Commit latency grows with the state's size, since every commit chunks and hashes the whole
  data.
- Both point at the program side as well: bounded working state, with old turns as external
  references, matters more than the encoding.
- Compression, measured on the chunks of that store (1,000 records left after the last restore):
  2,029 chunks, 8.6 MiB, about 2 new chunks per record.
  - Each chunk compressed alone: zlib-6 4.5×, zstd-3 4.1×.
  - All chunks as one zstd stream: 116×. This is the redundancy between chunks that only a delta
    or a shared dictionary removes.
  - The 16-word vocabulary of the synthetic text inflates both figures. The decision waits for the
    same measurement on a real Agent store (the reference deployment's).
- The database file was 32 MiB for 8.6 MiB of chunks: free pages after the restores' truncation
  (no `VACUUM`) plus the 5 MiB WAL. Space reclamation is part of archival and GC (§5).
- Measuring compression (§4) on real stores is next. A periodic filler text (an earlier run) defeats
  content-defined boundaries: 28 KB per record instead of 18.

The workloads are those of directive F.4: 10,000 turns, 10,000 sessions, 1,000,000 records, and
increasing concurrency.

Archival, first run (the same 2,000 turns, everything below the final checkpoint):
- 2 segments were written in 823 ms.
- The segment files took 4.6 MiB, for a live chunked store of 36 MiB and a logical journal of
  381.7 MiB. The synthetic text flatters this.
- `verify` read the archived journal in 983 ms, against 608 ms live: the cost of decompressing.
- Peak memory reached about 100 MiB after `verify`. A 64-record block of large records is
  decompressed for each replay batch that falls in it. Smaller blocks, or a cache of one block,
  would lower it. To measure on real stores.
- Not yet done: the server running archival (configuration and a background task),
  `entelia-server verify` checking the archive whole, and `VACUUM` or incremental vacuum to give
  the freed pages back.

### The history checker on a long history (2026-12-14)

The SEL 200-turn conversation (T0′ and I0′ in place) records 643 MB of history: 4,249 commits,
each step carrying its actor's whole data, and a final snapshot that repeats the journal.

| `oracle-check` change | peak memory | time |
|---|---|---|
| before | over 10 GB (killed) | — |
| the journal as shared chunks: a search clone copies one pointer per 64 records | 5.6 GB | 90 s |
| operations shared, not cloned per search node | 4.8 GB | 92 s |
| the log read line by line; each request moved into its operation | 4.2 GB | 92 s |
| each commit's steps parsed once, when the history is read | 3.9 GB | 92 s |
| the snapshot's journal compared record by record | 3.3 GB | 93 s |

Every row returns the same verdict (pass). The cause was the depth-first search. It is as
deep as the history has operations, and it kept a clone of the oracle's state wherever it had
a choice. Each clone copied the journal, so memory was depth × journal length. The guard on
history size (128 MB, "probably looping") stays the default. A test that records a long history
on purpose declares its size with the marker `oracle_history_mb(n)`, and the 4 GB memory cap
still applies to it.

## 8. Order

1. Bounded reading (§2).
2. Snapshot checkpoints (§3).
3. Metrics and measurement harness (§7).
4. Compression, if justified (§4).
5. Segment archival (§5).
6. The retention specification for approval (§6).
