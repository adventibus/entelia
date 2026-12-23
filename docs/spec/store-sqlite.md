# SQLite store

**Status:** approved (Phase 3, 2026-12-07). The Milestone 1 backend of the Store contract
([`store.md`](store.md)), crate `entelia-store-sqlite`. Everything here is a **product-specific
detail [P]**: nothing in it is visible to `entelia-engine`, and none of it may be assumed by the
Engine or by the contract. Choice and alternatives: `architecture.md` §2.2.

## 1. Library and files

- `rusqlite` with the bundled SQLite (a fixed, tested SQLite version in the binary; no system
  library).
- One database file given by `--state`, with SQLite's `-wal` and `-shm` files beside it.
- `:memory:` databases for unit tests (same schema and code paths, durability tests excluded).

## 2. Connection settings

Applied on every connection:

| Pragma | Value | Why |
|---|---|---|
| `journal_mode` | `WAL` | readers never block the writer and see a committed snapshot |
| `synchronous` | `FULL` | a commit returns after the WAL is synced: durability of §3.3 across power loss |
| `SQLITE_DBCONFIG_ENABLE_QPSG` | on | a kept statement is compiled once. Without it SQLite compiles some again for every new bound value, in case another plan suits it better (a right with its executor's row, a `UNION`, a bound `LIMIT`). So a query names the condition of the partial index it is for, never through a parameter |
| `foreign_keys` | `ON` | the schema's references are checked |
| `busy_timeout` | `5000` ms | read connections wait for checkpoints of the WAL instead of failing |
| `wal_autocheckpoint` | default (1000 pages) | bounds the WAL file |
| `trusted_schema` | `OFF` | no functions from the schema |

`PRAGMA user_version` holds the schema version (`9`). Opening a store of version 1 to 8
upgrades it, one transaction per version (§4.1); any other value is refused.
`PRAGMA application_id` counts decided indeterminate commits (§3) and has no other meaning.
`create` writes the schema to a temporary file beside the store (with a rollback journal, so the
closed file is complete), links it into place and syncs the directory, so a failed or concurrent
create leaves no partial store.
Migrations, when there are any, run in one transaction at `init` or by an explicit command, never
implicitly at `open`.

## 3. Transactions and concurrency

- **One writer connection**, behind a mutex. Write transactions run on it one at a time, in
  real-time order, which gives strict serializability (§3.2 of the contract) directly. SQLite needs
  no retry, so `f` runs exactly once. The in-memory store: lock, `BEGIN IMMEDIATE`, run `f`,
  `COMMIT`; on `Err` from `f`, `ROLLBACK`. The file store groups commits (§3.1).
- **Read connections**, a small pool (default 4). `read(f)`: `BEGIN` (deferred), run `f`, `COMMIT`.
  In WAL mode a read transaction sees the snapshot of the last commit before its first read, which
  includes every write that returned before the read started (one process, one database file).
- **Errors.** `SQLITE_BUSY` after the timeout and I/O errors before `COMMIT` → `Unavailable`
  (rolled back). An I/O error *during* `COMMIT` → `Indeterminate`; the backend never re-runs `f`
  after it. `SQLITE_CORRUPT`, `SQLITE_NOTADB`, a constraint violation (the caller broke the
  contract), or a value that does not decode as stored → `Corrupt`.
- **Deciding an indeterminate commit** (contract §3, guarantee 2). The commit's WAL frames may be
  written without the shared WAL index counting them; readers would not see them, but recovery
  after a crash might. Reopening the writer alone does not decide this: the readers keep the
  database open, so no recovery runs. Instead, before any transaction of the failed batch
  answers, the store is marked *undecided*, for this instance and for every other on the file
  (§3.2), and the writer (reopened) at once tries to commit a *deciding transaction*: one that
  changes only the header's `application_id`, a count of these decisions. **No read or write
  transaction of any instance starts while a commit may be undecided**; it first commits a
  deciding transaction itself. Its frames are written where the undecided
  commit's frames began and differ from them, so the WAL's checksum chain, and with it any later
  recovery, ends at the deciding transaction: the indeterminate commit is durably absent. Until the
  deciding transaction commits, transactions return `Unavailable`. (If `COMMIT` failed after the
  WAL index already counted the frames, the commit is visible and the deciding transaction makes it
  durably present; either outcome is allowed.) After a restart SQLite's recovery decides at
  open. Checked by an independent review with a
  fault-injecting VFS against the bundled SQLite: without the deciding transaction the
  indeterminate commit reappeared after a simulated crash; with it, never. The in-memory store
  cannot reopen its connection: after an indeterminate commit or a failed `ROLLBACK` it refuses
  every transaction (`Unavailable`).
- A read transaction writes nothing: a failed `COMMIT` of one is `Unavailable`, never
  `Indeterminate`.
- A connection that a `ROLLBACK` leaves inside a transaction is replaced (the writer reopened, a
  reader reconnected); a reader is returned to the pool even when `f` panics.
- The single writer is this backend's way to satisfy the contract. The Engine does not know it and
  must not depend on it ([`engine.md`](engine.md) §10).

### 3.1 Group commit (file store) [I]

With `synchronous = FULL` every `COMMIT` waits for an `fsync`, about a millisecond on an ordinary
disk, against tens of microseconds for a transaction's work; one `COMMIT` per transaction bounds
the store near a thousand write transactions a second, however many Workers wait. The file store
therefore lets concurrent transactions share a `COMMIT`:

- **A batch** is one SQLite transaction (`BEGIN IMMEDIATE`) on the writer connection. Each write
  transaction of the batch runs, still one at a time under the writer mutex, inside its own
  savepoint: `RELEASE` when `f` returns `Ok`, `ROLLBACK TO` when it returns `Err` or a statement
  failed, so a refused transaction leaves nothing and the next one sees exactly the batch's
  committed members.
- **Closing.** After its savepoint, a transaction commits the batch unless another thread is
  waiting for the writer and the batch holds fewer than 64 transactions; then the batch is left
  open for that thread. A transaction whose batch is still open after 2 ms, with the writer free,
  commits it itself, so a batch is never left open with no one to close it.
- **Answers after `COMMIT`.** No transaction of a batch returns before the batch's `COMMIT` has
  returned: a transaction that returned is durable and visible to every transaction that starts
  after it, as without grouping (contract §3, guarantees 1 and 3; reads use other connections and
  see only committed batches).
- **A failed batch** fails each of its transactions. Failed `COMMIT`: `Unavailable` when SQLite
  reports it not committed, `Indeterminate` otherwise, for every transaction that returned `Ok`,
  and the store is undecided before any of them returns; the deciding transaction then decides the
  whole batch. A transaction whose `f` returned `Err` answers `Unavailable` when its batch did not
  commit: its refusal may rest on writes that are gone. A panic in `f` or a failed savepoint
  statement rolls the batch back; its transactions answer `Unavailable`.
- **What it is not.** Transactions are not executed in parallel; grouping removes waiting for the
  disk, not the serial section. It changes no contract guarantee, and a single Worker gains nothing
  (there is never a waiting thread). Measured in [`docs/plans/v0.1.2-measurements.md`](../plans/v0.1.2-measurements.md).
- **Tested** by concurrent commits that must share `COMMIT`s with each applied once and its outcome
  `applied` at once (`tests/group_commit.rs`), by a failed `sync` of a shared `COMMIT`
  (`entelia-sqlite-faults`), by one batch of six commits killed and faulted at each call of its
  `COMMIT` (`entelia-sqlite-faults/tests/group_crash.rs`, §5.1), and by the crash and fault
  suites, which run through the same path.

### 3.2 Several processes [I]

Several `SqliteStore` instances, in one process or several on one machine, may use one file (the
several Engines of [`engine.md`](engine.md) §10). SQLite's locks serialize their write
transactions (`BEGIN IMMEDIATE`; a writer waits up to `busy_timeout`, then the transaction is
`Unavailable`); each instance's readers see every commit that returned before they began, whichever
instance made it.

The write lock is not fair between instances. SQLite gives it to whoever asks while it is free; a
waiting writer asks again after at most 100 ms, and the lock is free only for microseconds when
another instance commits one transaction after another. Measured (2 instances, one of them writing
without a pause, 40 s): the other's writes waited 1.8 s in the median, and 5 of 13 were `Unavailable`
after `busy_timeout`; in another run a restore waited 2 131 ms while 1 938 submissions succeeded. This
limits availability, not safety: nothing is lost or applied twice; the caller repeats. Within one instance
writers share its batches (§3.1), so this does not concern the threads of one server.
A disable of a Worker credential through the admin API of a server whose Workers commit without a pause
took 4.7 ms in the median and 12 ms at most with 16 writers, 33 ms and 304 ms with 200; none of 1 200
was refused (`entelia-server/tests/disable_under_load.rs`). Through another Engine (the command
line, a second server) the same disable may be `Unavailable`: then nothing was disabled; repeat it,
or use the admin API of the server that is writing (engine.md §18).

An undecided commit (§3) must be decided before a later transaction of *any* instance: a reader
of another instance writes nothing, so it would read the commit absent while a later recovery
could still count its frames. The failing instance therefore marks it before any member of its
batch answers: a new empty file `<store>.undecided/<d>-<process>-<n>`, `d` being the count of
decisions when the batch began. Every transaction of every instance first checks for the
directory (one `stat`); while it exists, the instance commits a deciding transaction before it
starts, and then removes the marks whose `d` is below the new count (each covered: its batch ended
before that decision began), each by its exact name, so a mark of a later failure is never lost;
then the directory if empty. The failing instance's own immediate decision does the same, so a
mark normally lasts only until then. If the mark cannot be made, no member of the batch may answer;
the process stops (`abort`), as a crash would, the batch unanswered. A later commit of any
instance also decides (its frames are written where the counted WAL ends); the mark makes a
reader decide too, and `backup`, which is one. If this instance has a batch open (§3.1) when it
finds a mark, it commits the batch first, then decides.

A process killed inside `COMMIT` leaves no mark: its frames may be written and not counted, and
its callers were never answered. The commit may then take effect later, at a recovery, as one
still running; transactions need no decision before it. What must not rest on its absence is a
deletion outside SQLite: a collection commits a deciding transaction first (§4.3).

Segment files are written, collected and copied by a backup under one lock across processes,
an exclusive transaction on `<store>.archive-lock` (§4.3). Not supported: network file systems
(SQLite's WAL needs shared memory on one host), and opening a store of version 1 to 6 from several
processes at once (the upgrade, §4.1, runs at the first open; open one process first). From version 7
or 8 it is tested: the first upgrades the store, the others find it upgraded, and every copy taken is
of the old version (`tests/upgrade_9.rs`).

## 4. Schema (version 9)

Keys are stored as text whose byte order is the contract's key order (`ORDER BY` serves the
ordered operations and ties of `offer_candidates`): a variant digit, then each number zero-padded
to 20 digits — identities `gen(k)` → `0:<k>`, `at(η, r, s)` → `1:<η>:<r>:<s>`; channel names
`init(k)` → `0:<k>`, `alloc(x, n, i)` → `1:<x>:<n>:<i>`. (Corrected in implementation: the
earlier `gen:<k>` / `at:…` texts sort `gen:10` before `gen:2` and `at` before `gen`.) Any other
text is `Corrupt`. Engine-encoded values are `BLOB`; integers are SQLite's signed 64 bits, which
holds every contract integer (below `2^63`).

```sql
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
  cre          TEXT    PRIMARY KEY,
  data         BLOB    NOT NULL,
  decl         BLOB,
  executable   INTEGER NOT NULL CHECK (executable IN (0, 1)),
  offer_key     INTEGER,
  not_before    INTEGER,
  sched_state   BLOB    NOT NULL DEFAULT x'',
  touched       INTEGER NOT NULL DEFAULT 0 CHECK (touched IN (0, 1)),
  last_acquired INTEGER,
  has_right    INTEGER NOT NULL DEFAULT 0 CHECK (has_right IN (0, 1)),  -- mirrors "right", kept in the same transaction
  class         TEXT                                                     -- offer class (engine.md §7.1)
) STRICT;
CREATE INDEX executor_offer ON executor (offer_key, cre) WHERE executable = 1 AND has_right = 0 AND not_before IS NULL;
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
  lease_expires INTEGER,
  credential    TEXT                          -- version 9 (§4.8); NULL: the unrestricted token
) STRICT;
CREATE INDEX right_lease ON "right" (lease_expires) WHERE lease_expires IS NOT NULL;
CREATE INDEX right_worker ON "right" (worker);
CREATE INDEX right_credential ON "right" (credential) WHERE credential IS NOT NULL;

CREATE TABLE record (
  idx        INTEGER PRIMARY KEY,           -- 1-based; equals rowid
  generation INTEGER NOT NULL,
  actor      TEXT    NOT NULL,
  steps      BLOB    NOT NULL,
  decl       BLOB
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
  id               INTEGER PRIMARY KEY AUTOINCREMENT,   -- never reused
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
```

The foreign keys from channel and right to executor are deferred because a transition may delete
an executor (`term`) and its right in either order; the executor's channels are gone by then
(`TermCond`). Inputs and outputs keep the identity as text without a foreign key: they outlive
their executor.

**Access paths** (contract §2.3): `channels_of(cre)` is the union of the two owner indexes;
`offer_candidates` merges, by `(offer_key, cre)` and up to `limit`, the scan of `executor_offer` (with
classes: a scan of `executor_offer_class` per class, each up to `limit`) and
the due delayed executors found through `executor_delay` (`not_before ≤ now`, filtered by
`executable = 1 AND has_right = 0`); `clear_due_delays` is an `UPDATE` through `executor_delay`.
`has_right` is written only by `put_right`, `delete_right`, `delete_all_rights` and
`replace_resources` (from the `right` table), `put_offer` writes its three columns only, so the index holds exactly the executors without a
right; `put_executor` is `INSERT … ON CONFLICT (cre) DO UPDATE` of every column except
`has_right`, never `REPLACE`. `outputs` uses `output_by_executor`; `expired_rights` uses `right_lease`;
`checkpoint_at_or_before(i)` is `ORDER BY idx DESC LIMIT 1` on the primary key; `last_checkpoint()`
the same without reading the state. `renew_lease` reads the right and checks its digests, then writes
`lease_expires` and the digests of the right, of its executor's row and of the set (§4.9).


### 4.2 Chunked steps (version 3)

A record's `steps` (the encoded realized steps, engine.md §1.3) are stored physically in one of
two forms, given by `record.steps_form`:

- `0`: the bytes themselves. This is used for steps under 4 KiB and for every record written
  before version 3.
- `1`: a manifest of `chunk` ids, 8 bytes each, big-endian. The bytes are cut into
  content-defined chunks:
  - The cut points come from a gear rolling hash: a chunk ends where the hash's 12 high bits are
    clear.
  - Chunks are at least 1 KiB and at most 16 KiB, about 4 KiB on average.
  - Each distinct chunk is stored once in `chunk (id, h, refs, bytes)`, found through `h` (a
    64-bit FNV-1a, used only as an index key) and then matched on its bytes. `refs` counts the
    manifest entries that use it.

**Why.** Every step that carries data records the actor's whole data (`Comp.data`, `Write.d0`,
`Read.u`). An executor whose data grows therefore makes the journal grow with the square of its
length. Consecutive records share almost all their bytes, and content-defined cut points keep a
change from moving the chunks around it. The space a record takes is then about the size of what
changed.

**Contract.** The form is below the `Store` contract and is lossless: `records` returns exactly the
bytes `append_record` was given. The logical journal does not change, nor do replay, restore, the
`/v1/admin/journal` rendering or `verify`.

**Truncation.** `truncate_records(i)` lowers the `refs` of every chunk a removed record uses,
deleting a chunk at zero, in the same transaction. Backup (`VACUUM INTO`) copies both tables.

**Logical size.** This reduces the store's size, not the logical journal. Readers of
`/v1/admin/journal` still receive every step's whole data.

### 4.3 Archived segments (version 4)

The oldest records may be moved, losslessly, out of `record` into immutable **segment files** in
`<store>.archive/` (history-lifecycle.md §5). `segment (id, lo, hi, written, file, sha256)` names
each one: the records `lo ..= hi` are in `file`. The other tables, receipts included, are
unchanged.

- **Reading.** `records(from, to)` reads the archived part of the range from the files, then the
  rows. Every archived index is below every row's. Each record is checked against its SHA-256 as
  it is read. A missing, short or changed file is `Corrupt`, never a shorter history: `verify`,
  restore and `outcome()` fail rather than read a record as absent (never `rolled_back` for want
  of a file).
- **The file.** Blocks of up to 64 consecutive records, ended by the record that brings a block to
  32 MiB of steps and declarations, each a zstd frame, so
  the repetition between successive records compresses and a read decompresses only its blocks.
  Then a table (each record's block, its place in the block, its SHA-256) and a footer (`lo`, the
  count, the SHA-256 of the whole file). Layout: `segments.rs`.
- **`SqliteStore::archive(upto, max)`.** It moves up to `max` records from the first one still
  in `record`, none past `upto`. The caller passes a sealed bound: at or below its latest
  checkpoint, so restores to recent prefixes do not read files. The steps:
  1. List the range's `(index, generation)` pairs.
  2. Write the file a block at a time. Memory is one block.
  3. Sync it, rename it into place, and sync the directory (whose own entry in its parent was
     synced when it was made).
  4. Check every block against the hashes.
  5. In one write transaction, if the rows are unchanged, insert the segment's row and delete
     the rows, releasing their chunks (§4.2).

  If a truncation came between, the rows have changed: nothing is installed and the file is
  removed. A crash leaves the rows, perhaps with an unreferenced file.
- **Truncation.** `truncate_records(i)` lowers `hi` of each segment past `i`: to `i`, or to
  `lo − 1` (empty) when the segment lies wholly past `i`. A row is never deleted, so a file that
  a row, or a backup's copy of the rows, ever named is removed only after a forget (§4.4). Later records are appended
  after `i` as rows, and archived again later into new files.
- **`check_archive()`** checks every named file whole, inside the read transaction that names
  them. **`collect_archive()`** removes the files no row names: archives interrupted before their
  transaction, and segments a forget released (§4.4).
- **A file is collected only once its row is durably absent.** A collection that finds
  unreferenced files commits a deciding transaction (§3), then lists them again. Otherwise an
  archive killed inside its `COMMIT` (§3.2) could have its file removed and its row, the records'
  only other place, recovered later.
- **A file outlives every read that can name it.** A read transaction that began before a forget
  deleted a segment's row still sees the row, in any process, and reads the file. So a collection,
  having listed the unreferenced files, removes them only once no read transaction sees a state
  older than its listing: SQLite's `wal_checkpoint(FULL)` succeeds only when every reader reads
  the latest state (a reader of an older one holds the WAL frames, or the database pages, it
  reads). Each attempt waits for readers 20 ms, and writers wait for a pending checkpoint only
  that long; after 60 s of attempts the collection removes nothing and reports it.
- **Backup.** `backup` copies the files the copy's rows name into `<dest>.archive/`, synced, while
  the database copy is still `<dest>.partial-…`; only then is it linked to `dest` (§5.1). The copy
  then verifies on its own.
- **One at a time, across processes.** `archive`, `collect_archive` and `backup` (from the rows'
  copy to the last file copied) each hold the archive lock: an exclusive transaction on the SQLite
  file `<store>.archive-lock`, which holds nothing. SQLite's locks exclude every other process and
  connection, and end with the holder, even killed. So no file is collected while another process
  writes one not yet named, or copies one a backup's rows name.
- **Space.** Deleted rows leave free pages in the database file: it does not shrink without
  `VACUUM`. The archive, not the file size, is what bounds the live tables.

### 4.4 The horizon (version 5)

A forget (engine.md §3.7) deletes history in the same write transaction as it moves the horizon.
Version 5 adds `meta.horizon`, `meta.base_digest`, `meta.x_floor`, `meta.input_floor`,
`segment.kept_from`, `output.acked`, and the indexes `input_taken` (inputs by the record that
took them) and `receipt_idx` (receipts by record).

- **`forget_records(h)`.** Deletes the rows `≤ h`, releasing their chunks (§4.2). A segment
  wholly at or below `h`, or emptied by a truncation (`hi < lo`), loses its row; its file is then
  unreferenced, and `collect_archive()` removes it. A segment that straddles `h` keeps its row and
  file, with `kept_from = h + 1`: reads start there. Its file stays whole until a later forget
  passes its end.
- **Appending.** The next index is one more than the last stored record, in `record` or a
  segment, or than `meta.horizon` when none is stored above it.
- **Reclamation.** `delete_receipts_below`, `delete_inputs_taken_through` delete rows;
  `ack_outputs_through` clears an output's body and sets `acked`, keeping its key, so
  `(cre, key)` stays unique. `last_input_id` reads `sqlite_sequence` (the table is
  `AUTOINCREMENT`), which deletions do not lower.
- **Space.** Deleted rows free pages for reuse; the file shrinks only with `VACUUM` (or a backup,
  which is a `VACUUM INTO`).
- **Backups and collection.** A backup copies the rows in one snapshot, then the files they name,
  all under the archive lock (§4.3): a collection waits for it, so a forget never makes a backup
  fail.

### 4.5 Fenced inputs (version 6)

Version 6 adds `input.fence` (`NULL`: unfenced), the generation a fenced input was submitted for
(engine.md §13), and the index `input_offer (cre, fence, id) WHERE taken_idx IS NULL`.
`pending_inputs(cre, g)` and `pending_input_count(cre, g)` read two ranges of it, `fence IS NULL`
and `fence = g`, joined by `UNION ALL` (SQLite does not use the index for their `OR`): inputs fenced
to another generation are neither read nor counted, and the count reads no body.

### 4.6 Sealed checkpoints (version 7)

Version 7 changes no table. A checkpoint's `state` is sealed for its index (engine.md §9):
`[idx, content, sha256(idx ‖ content)]`, and the meta's `base_digest` is the SHA-256 of the sealed
base. Every reader refuses a checkpoint that is not sealed for the index it was read at.

### 4.7 Digests (version 8)

Version 8 adds a `digest` column to `record`, `meta`, `receipt`, `input` and `output`. SQLite
checks no stored value, so these rows carry their own check, and every read of them checks it:

- **A record row**: `digest` is the SHA-256 of the record's encoding (index, generation, actor,
  steps, declaration; `segments.rs`), the same value as the record's hash in the table of a segment
  that archives it (§4.3). `append_record` writes it; every read of a row (`records`, and the
  reads of an archive, which so never seals a damaged row into a segment) computes it again from
  the row and its chunks and answers `Corrupt` if it differs.
- **A chunk** (§4.2): its key `h`, the FNV-1a of its bytes, is checked on every read. Any one
  changed byte changes the key; a changed key differs from the bytes.
- **The meta row**: `digest` is the SHA-256 of every field (`tx.rs` `meta_digest`), `m0` entering
  by its own SHA-256, written by `put_meta` and checked by every read of the row. Every
  transaction reads it, so a changed value (a generation, `next_right`, the horizon, a byte of
  `m0`, …) is `Corrupt` at the next transaction, before any answer rests on it. `m0` is the row's
  largest field (tens of kilobytes for a thousand executors) and never changes after `init`, so
  each thread remembers the last `m0` it hashed and its SHA-256, and hashes again only bytes that
  differ from it (a damaged `m0` does). Hashing the whole of `m0` at every read and write of the
  row, as first built, cost 16 Workers a fifth of their throughput in the serial section
  (1 540 activations/s against 1 900–1 970), which the performance check (§8) caught.
- **A receipt, an input, an output row**: `digest` is the SHA-256 of the table's name and every
  column of the row as stored (`tx.rs` `row_digest`: integers little-endian, an absent value
  marked, bytes and text after their length). Every write of the row writes it (`put_receipt`;
  `insert_input` and `insert_output_if_absent` once SQLite has given the row its id; `put_input`
  when an input is taken; `ack_outputs_through`, which reads and checks each row it acknowledges
  first). Every read of a row checks it: `receipt` (so `outcome` and a commit sent again),
  `min_receipt_x_after` (the row that answers), `input`, `pending_inputs`, `outputs`. A count
  (`pending_input_count`) reads no row and checks nothing. `SqliteStore::check_rows` reads and
  checks every such row; `entelia-server verify` runs it (§5.2).

Opening a version-7 store does, in one `BEGIN IMMEDIATE` transaction: read the version again (a
process that upgraded meanwhile leaves nothing to do), add the five columns, compute every record
row's digest from the row and its chunks (a chunk that differs from its key refuses the upgrade: the
store stays at version 7, unchanged), compute the digest of every receipt, input and output row and
of the meta row, set `user_version = 8`. `tests/upgrade_8.rs` checks that the upgraded rows are as
before and their digests the very ones this build writes, and the refusal. The digests seal the rows
as they are: the upgrade rewrites every record row, so its time and its WAL grow with the record
table. Run `entelia-server verify` on the old build before upgrading; the pre-upgrade copy is kept
(§4.1).

### 4.8 Worker credentials (version 9)

Version 9 adds the Worker credentials (engine.md §18) and the credential of each right:

```sql
CREATE TABLE worker_credential (
  name         TEXT    PRIMARY KEY,
  token_sha256 BLOB    NOT NULL UNIQUE CHECK (length(token_sha256) = 32),
  scoped       INTEGER NOT NULL CHECK (scoped IN (0, 1)),   -- 1: classes listed below
  added        INTEGER NOT NULL,
  disabled     INTEGER,                                    -- NULL: enabled
  digest       BLOB    NOT NULL                            -- of the row and its classes (§4.9)
) STRICT;
CREATE TABLE worker_credential_class (
  name  TEXT NOT NULL REFERENCES worker_credential (name),
  class TEXT NOT NULL,
  PRIMARY KEY (name, class)
) STRICT, WITHOUT ROWID;
ALTER TABLE "right" ADD COLUMN credential TEXT;
CREATE INDEX right_credential ON "right" (credential) WHERE credential IS NOT NULL;
```

No row is ever deleted from `worker_credential`, and the `UNIQUE` token digest makes a token
usable by one credential, ever. Restore, `replace_resources` and `delete_all_rights` do not touch
either table. A backup (`VACUUM INTO`, §5) copies them like every table; putting a backup back
therefore brings back the credentials as of the backup, which is why the recovery step of
engine.md §18 disables them all.

### 4.9 Integrity of the rows that decide access (version 9)

Damage must never authenticate or authorize anyone. The rows that decide it are:

- `worker_credential` and `worker_credential_class`: whose token, which classes, disabled or not;
- `right`: which Worker may commit, under which credential, until when;
- `exposure`: which executor the holder of an alias's token reaches;
- `executor.class`: what a credential limited to classes may acquire.

**Digests.** A credential (its row and its classes), a right and an exposure each carry a `digest`
of every column, made as in §4.7, written with the row and checked whenever the row is read.

A digest does not show that a row is **missing**, or that an **older row was put back** (a lost
write, a page restored from elsewhere), which has the valid digest it had then. Either would give
back access that was taken away:

| What happens | What it would allow | What shows it |
|---|---|---|
| a disabled credential's older row (not disabled) comes back | its token works again | the `access` row, at the next read of that credential or of the list |
| a disabled credential's row is gone | its name and token are free: the initial set of `worker_credentials_file`, or an administrator, adds it again, enabled | the same |
| a revoked or released right comes back | its old holder commits on a past view, perhaps beside a new holder | the executor's `right_digest`, at the next read of the right |
| a held right is gone | a second Worker acquires the executor | the same |
| an exposure comes back, or is gone | an alias reaches an executor it was unbound from; the alias or the executor is free for another | the `access` row, at the next read of that exposure or of the list |

```sql
ALTER TABLE "right"   ADD COLUMN digest BLOB NOT NULL;
ALTER TABLE exposure  ADD COLUMN digest BLOB NOT NULL;
ALTER TABLE executor  ADD COLUMN right_digest BLOB NOT NULL; -- its right's digest; 32 zeros: none
CREATE TABLE access (
  id             INTEGER PRIMARY KEY CHECK (id = 1),
  generation     INTEGER NOT NULL,   -- these three: the meta row's, as of the last change
  journal_length INTEGER NOT NULL,
  next_right     INTEGER NOT NULL,
  credentials    INTEGER NOT NULL,   -- the number of rows
  credential_sum BLOB    NOT NULL,   -- the sum of their digests modulo 2^256
  exposures      INTEGER NOT NULL,
  exposure_sum   BLOB    NOT NULL,
  rights         INTEGER NOT NULL,
  right_sum      BLOB    NOT NULL,
  digest         BLOB    NOT NULL    -- of the other columns
) STRICT;
```

- **The `access` row** says which rows there are. A transaction that writes or deletes a credential,
  a right or an exposure takes the old digest from the sum and adds the new one, whatever the
  size of the table, and writes the row once, at its end. Each read of it checks its digest, and
  that its three counters are the meta row's. Every transition moves one of them or a right, so an
  older `access` row that came back, alone or with the rows it agrees with, is refused if any
  transition came between.
- **Credentials and exposures** are few and change seldom. A read of one reads the `access` row and
  compares the row it found (or did not find) with the rows the whole table had when it was last
  checked against that sum (`access.rs` `known`). The table is read whole once for each state
  of it and remembered in the process **by its sum**: only as what to expect. The row and the
  `access` row are read from the store in the request's transaction every time, so neither a change
  by another Engine nor damage is hidden, and a state remembered never stands for another.
- **Rights** change at every transition. Their executor's row holds the digest of its right
  (`right_digest`, written by the `UPDATE` that sets `has_right`), so each read of a right, and each read that finds
  none, is checked by one lookup. The whole table is checked against the `access` row at open and by
  `check_rows`.
- **An executor's class** is derived from its data (engine.md §7.1). The Engine computes it
  again when a credential limited to classes acquires, named or offered, and in `verify`; a
  stored class that is not its data's is `Corrupt`.

**When.** `SqliteStore::open` checks the `access` row and the three tables whole, so no server,
and no command, starts on a store that fails. `check_rows` does too, and also that every executor's
`has_right` and `right_digest` agree with the rights; `entelia-server verify` and the check of a new
backup run it. Between, every read checks what it reads. Anything found is `Corrupt`: the
transaction writes nothing, the request answers `outcome_unknown`, the server stops (§5.2).

**The server's memory.** The server keeps the credentials it has seen by token digest (name, classes,
and that one is disabled, which is permanent), so a token is not looked up at every request.
It decides nothing by itself: every Worker operation reads the credential's row in its own
transaction (engine.md §18), checked as above. A token it remembers as disabled stays refused.

**Not detected**, or not at once:

- An older `access` row that came back alone, with no transition between: a credential whose own row
  is the last written goes on, as it may; the one that changed is refused at its next read, and the
  next list, open, `verify` or backup refuses the store.
- A whole transaction undone, every row it wrote as it was before it, with no transition between. That
  is the store before it, as an older backup is (`access.rs`
  `a_whole_transaction_undone_is_the_store_before_it` pins this); the recovery step of
  engine.md §18 is for that.
- An older right that came back together with its executor's older row, in a store that is open:
  each read of the right finds them in agreement. The next open, `verify` or backup refuses it.
- These are checks against damage, not against someone who can write the store file: whoever can
  computes the digests as well. The file's permissions protect it.

`tests/access.rs` damages, deletes and puts back each kind of row under an Engine that has already used
it, and asserts each refusal by the check that makes it; `entelia-server/tests/faults.rs` does it
to a serving server, `tests/cli.rs` to every command.

### 4.1 Upgrade from versions 1 to 8

Version 9 adds the Worker credentials (§4.8) and the integrity of the rows that decide access (§4.9).
Opening a version-8 store, after the copy taken before every upgrade (`<store>.v8-<seconds>`), does,
in one `BEGIN IMMEDIATE` transaction:
1. read the version again (a process that upgraded meanwhile leaves nothing to do);
2. create the two credential tables, empty; add `right.credential`, `NULL` on every existing row, so
   every right held at the upgrade was acquired under the unrestricted token and stays usable
   by it alone; add the columns and the table of §4.9;
3. refuse, if the old rows cannot be what the old build wrote: the meta row differs from its
   digest, an executor's `has_right` disagrees with the rights, or a right was never issued
   (`x ≥ next_right`). The transaction is rolled back; the store stays at version 8, unchanged;
4. compute the digest of every right and exposure from the rows as they are, each executor's
   `right_digest`, and the `access` row;
5. set `user_version = 9`.

Nothing logical changes. A version-8 build refuses the upgraded store (SQ-3). A version-7 store
goes 7 → 8 → 9, never past the digests of 8.

`tests/upgrade_9.rs` opens `tests/fixtures/develop-v8.db`, a store written by the version-8 build
(`develop` at `b18ac76`): every row is as before, its version-8 digests included, the store verifies,
and its held right goes on as the unrestricted token's. It also checks that a store of this build
taken back to version 8 upgrades to the very rows this build writes, each refusal, and several
processes opening a version-7 or version-8 store for the first time at once.
`tests/credentials.rs` and `tests/upgrade_8.rs` do it from the version-7 build's own store
(`develop-v7.db`), and `operations.rs` kills and faults the upgrade at each `write` and `sync`.

Version 8 adds the digests of record, meta, receipt, input and output rows (§4.7); opening a
version-7 store computes them in one transaction.

Version 7 seals checkpoints (§4.6). Opening a version-6 store does, in one `BEGIN IMMEDIATE`
transaction:
1. if the horizon is above 0, read the base checkpoint at the horizon. If it is missing, or it does
   not match `base_digest`, the upgrade is refused (`OpenError` naming the reason), the transaction
   is rolled back and the store stays a version-6 store, unchanged;
2. seal the base for the horizon (a base already sealed, written by a development build of
   version 6, is kept as it is) and set `base_digest` to the digest of the sealed bytes;
3. delete every other checkpoint. Checkpoints are derived data (engine.md §9). The ones above the
   base were never checked against anything when the old build wrote them, so none is carried
   over; commits write new ones at the configured interval, and until then a restore replays from
   the base;
4. set `user_version = 7`.

Before trusting the old base, the upgrade checks only its digest, which the old build's forget set
after replaying and verifying it. `tests/pre_e02.rs` opens a store written by the build before this
version (`tests/fixtures/`), with a horizon and three checkpoints. The new build verifies it, the
old build's own checkpoints equal the new build's replay, and a missing or changed base is refused
without changing the file.

Version 6 adds `input.fence` and the index `input_offer` (§4.5); opening a version-5 store adds
them in one `BEGIN IMMEDIATE` transaction: every existing input is unfenced.

Version 5 adds the horizon (§4.4); opening a version-4 store adds its columns and indexes in one
`BEGIN IMMEDIATE` transaction: nothing forgotten, no output acknowledged.

Version 4 adds the `segment` table (§4.3); opening a version-3 store adds it in one `BEGIN
IMMEDIATE` transaction, nothing archived. Version 3 adds `record.steps_form` (default `0`) and the `chunk` table (§4.2). Opening a version-2
store adds them in one `BEGIN IMMEDIATE` transaction; existing records keep their bytes, and new
records are chunked. The copy taken before an upgrade is named `<store>.v<old>-<seconds>`.

Version 2 (from version 1, below):

Version 2 adds offer classes (engine.md §7.1): `meta.classifier`, `executor.class` and the index
`executor_offer_class`. Opening a version-1 store adds them in one `BEGIN IMMEDIATE` transaction
and sets `user_version = 2`; the Engine then classifies every executor when it opens the store
(`meta.classifier` is empty). Nothing logical changes: no journal record, right, receipt or
generation is touched.

- **Copy first.** Before upgrading, the store copies itself (`VACUUM INTO`, synced) to
  `<store>.v1-<seconds>` next to it (`-<n>` added if an earlier attempt took the name; written as
  `.partial-…` and named only when whole, §5.1), at the one moment a copy can be put back safely: nothing
  has used the upgraded store yet. If the copy fails, the store is not opened and not changed.
  The copy is kept; an operator removes it once the new version is accepted.
- **Downgrade.** A version-1 build refuses a version-2 store (SQ-3); nothing converts back. The
  only way back is to stop the server and put the pre-upgrade copy in place of the store, which
  discards everything done since the upgrade. By §5, that is safe only if no Worker or client
  used the upgraded store, or if all of them are reset with it (their rights, keys and outcomes
  refer to the lost store). Otherwise stay on version 2.
- **Servers.** Take an `entelia-server backup` before deploying the new build, as for any
  release; the automatic copy is a second line, not a replacement.
- **Desktop.** The app's store upgrades on the first open by the new engine; the copy sits next
  to it in the app's data directory. Release notes must say so.

## 5. Durability and recovery

- A write transaction's `COMMIT` returns after SQLite has written and synced the WAL
  (`synchronous=FULL`). That is the durability point of contract §3.3; the Engine replies to a
  request only after it.
- Crash recovery is SQLite's: on the next open, the WAL is replayed up to its last committed
  transaction. The Engine then opens normally ([`engine.md`](engine.md) §11).
- **Backup** while serving: SQLite's online backup API or `VACUUM INTO`, exposed as
  `entelia-server backup <file>`; the copy is a consistent snapshot.
- **Putting a backup back is not supported, and it is not a restore.** Replacing the store with an
  older copy also rolls back what the formal model never rolls back: issued right identities
  (`next_right`, D6 `Issued`), the generation, receipts and the rights table. Right identities
  could then be issued twice, and ended rights would be held again. The logical way back to an
  earlier state is restore (E6), which keeps all of these. A backup serves disaster recovery only
  if no Worker or client used the lost store after the copy was taken. Milestone 1 does not
  check that, and a fenced recovery procedure is deferred (audit B′1, Q7).
- **Restore trusts checkpoints.** A restore starts from the latest checkpoint at or before the
  prefix, and does not check that checkpoint against the journal first. `verify` checks every
  checkpoint; run it after any suspected storage fault (audit B′2).
- WAL checkpoints (SQLite's merge of the WAL into the database file) are automatic and unrelated to
  Engine checkpoints ([`engine.md`](engine.md) §9).

### 5.1 Faults: crashes, a full disk, failed writes

What the tests show (`crates/entelia-sqlite-faults`: `crash.rs`, `vfs_faults.rs`, `instances.rs`,
`inputs.rs`, `operations.rs`, `group_crash.rs`, `power_loss.rs`; the server: `crates/entelia-server/tests/faults.rs`). Every write path
of the store is killed (`SIGKILL`) at each `write` and `sync` call SQLite makes: the transitions of
the crash workload (acquires, commits with their checkpoints, heartbeats, releases, revokes, lease
expiries, restores, forgets), and each of: an input submitted, fenced or not; a commit that takes an
input; an output posted, outputs acknowledged; an exposure set; a Worker credential added, and one
disabled with the right held under it; a checkpoint; a forget; a restore;
an archive; a collection; a backup; the upgrades 8 → 9, 6 → 9 and 4 → 9; the deciding transaction of an
indeterminate commit; a group-commit batch of several commits (§3.1). The segment files, which
the store writes itself, are killed at a file-size limit. In a process that goes on, each `write`
from each call on fails with `SQLITE_FULL` (a full disk, until it is freed), each `write` and each
`sync` fails once, and a segment file's write fails (`EFBIG`).

- **Whole or absent.** After each, the store opens and `verify`, `check_archive` and `check_rows`
  pass, and every
  table is as before the operation or as after it: in the store, and in a copy taken at the fault
  and opened (what a crash then leaves). An upgrade, killed or failed, completes at the next open.
- **The answer agrees.** `Ok`: present. `store_unavailable`: absent. `outcome_unknown`: either,
  decided before any later transaction (§3). The store's own operations (`archive`,
  `collect_archive`, `backup`, an upgrade at `open`) answer their error and install nothing.
- **A full disk.** Every write transaction is refused (`store_unavailable`, or `outcome_unknown`
  for a commit whose `COMMIT` failed), and so is every read while such a commit is undecided (its
  deciding transaction cannot be written); nothing changes. The server answers `503` and keeps
  serving. Once space is back, the next transaction decides, the store continues, and a refused
  operation sent again applies.
- **Copies are whole or absent.** A backup, and the copy taken before an upgrade, is written as
  `<dest>.partial-<process>-<n>` (a backup with its segment files) and linked to its name only once
  whole and synced: never a partial file under the name. A process killed meanwhile leaves the
  `.partial` file, which may be removed; a backup killed or failed while copying segment files also
  leaves `<dest>.archive/` with the files copied so far, which no store names (a later backup to
  `dest` overwrites them; the directory may be removed). The name is a hard link, which never
  replaces a file: the destination's file system must support hard links.
- **A batch is whole or absent** (`group_crash.rs`). Six Workers commit at once and their
  commits run as one batch: another connection holds SQLite's write lock until all of them wait,
  so the batch is made, not hoped for (a fault hook reads the batch's members at the fault, and a
  run whose batch was split, which the takeover of §3.1 allows, is checked as it is and repeated).
  Killed at each of the 19 `write` and `sync` calls of its `COMMIT`, faulted at each `write` (17)
  and `sync` (2) once, and the disk full from each `write` on: every commit of the batch is
  applied or none is (every table as before the batch or after it, up to the order the members
  ran in, which `verify` checks); no member answers before the `COMMIT` returned (a kill leaves
  all unanswered); the members' answers are alike, `Ok` only if applied, and `outcome(x, n)` tells
  each the truth (`applied` for all, or `not_applied` for all); a crash copy at the fault and after
  the decision agrees; the store verifies, and every commit not applied, sent again, applies.
  Checked against a mutant that commits the first member on its own: each of the three tests
  fails (a store holding one commit of six).
- **A collection** then leaves exactly the segment files that rows name: an archive killed before
  its transaction leaves its file unnamed, and it is collected.
- **A power loss** (`power_loss.rs`) loses every write not yet synced. The VFS wrapper keeps each
  file of the store as of its last `sync`, and at each `sync` call SQLite makes writes what a power
  loss just then leaves: the database file and the WAL as last synced, and as last synced with the
  first half of each file's unsynced writes (written in order, some reaching the disk); the WAL
  index is never kept (SQLite rebuilds it). A workload of acquires, commits (in chunks and inline),
  releases, inputs, outputs posted and acknowledged, Engine checkpoints, a restore, and SQLite
  checkpoints that move the WAL into the database file and truncate it (59 `sync`s, 117 images):
  each image opens and verifies, holds exactly the state after one operation, and holds every
  operation acknowledged before the loss. Checked against `synchronous = NORMAL` (the WAL not
  synced at each commit): acknowledged operations are lost and the test fails.
- Not simulated: a file's directory entry lost by a power loss (the store's files exist and are
  synced before it is used); writes within a file reaching the disk out of order; `ENOSPC` when the
  mark of an indeterminate commit cannot be made (the process stops, §3.2).

### 5.2 Corruption: what is detected

`entelia-server verify` opens the store and runs `verify`, `check_archive` and `check_rows`.
`tests/corruption.rs` damages a closed store one byte, or one value, at a time; each of these is
reported, those a digest covers by their digest:

- a record row: a byte of its steps, its generation, its actor, its declaration (§4.7);
- a chunk of a record's steps (§4.7);
- an archived segment file (§4.3);
- the meta row: each field, a byte of `m0` (§4.7);
- a receipt: its right, its commit number, its index, its generation (§4.7);
- an input: a byte of its body, its alias, its fence, its time, taken (§4.7);
- an output: a byte of its body, its key, its executor, acknowledged or not (§4.7);
- a Worker credential, a right, an exposure, the `access` row: any column; a row that is missing; an
  older row put back (§4.9, `tests/access.rs`);
- an executor's class that is not its data's (§4.9);
- the materialized state: an executor's data (`verify` replays the journal and compares);
- the database file truncated.

The same checks run on every read, so a server that reads a damaged record, meta, receipt, input
or output row, or one that decides access, answers that request `outcome_unknown` and stops serving (`Corrupt`), its process
exiting with a failure, rather than answering from the damage; requests that read nothing damaged
are served until then (`crates/entelia-server/tests/faults.rs`). An acknowledgement of outputs
that meets a damaged one changes nothing (`corruption.rs`).

A damaged or cut WAL (`tests/wal.rs`). SQLite checks the WAL's checksums at recovery, which ends
the WAL at the last whole, valid commit before the damage. The WAL of a crashed store, cut inside
its header, at each frame's end and inside each frame, or with one byte changed in its header, in
each frame's page number, salt, checksum and data, and in values the last commits wrote: each opens
at exactly the state after one of the commits (a longer cut keeps no fewer), never a state between
commits or one no commit made. Checked against WAL checksums recomputed after the damage (what
SQLite cannot see): the digests then refuse some of the damaged stores; with the digest checks also
removed, stores open in states no commit made and the test fails.

Not detected:

- columns that no digest covers and `verify` does not derive: the executors' scheduling columns
  (`damage_to_scheduling_columns_is_not_reported` pins this). Page checksums (SQLite's
  `cksumvfs`) would cover every page; they are not used.
- receipts, inputs and outputs that are missing, or older ones put back: their digests show neither.
  For the rows that decide access, the two limits of §4.9.
- the commits a damaged WAL loses. Recovery ends the WAL before the damage: the transactions from
  it on are lost and the store opens at the earlier committed state, which verifies. Nothing in the
  store remembers the lost commits; a Worker holding their answers sees them `not_applied`.

## 6. Backend-specific tests

Besides the conformance suite (contract §4):

| ID | Test |
|---|---|
| SQ-1 | Kill the process (`SIGKILL`) at random points of a stream of transitions, reopen, run `verify`: every transition acknowledged before the kill is present, and nothing partial is. Implemented in `crates/entelia-sqlite-faults/tests/crash.rs`: a child process runs a workload of acquires (named and offered, with and without a lease), commits (some empty), heartbeats, releases, revokes, lease expiries and restores, and kills itself inside every write transaction (after its function, before its commit), after every commit (before the response), and at every `write` and `sync` call SQLite makes (through the VFS wrapper of SQ-2: inside `COMMIT`, between its writes, before and after its `fsync`); the parent also kills it at random times while it runs. Each transition's intent is written before it runs and its result once it returns. After each kill: `open` and `verify` pass; the store equals the test oracle's state after every acknowledged transition, with the unacknowledged last one either applied or not (the full logical snapshot, rights included, and every right's lease); killed inside the transition's first write transaction it was not applied, after it or inside a later one it was; every commit of that history has its outcome (applied, or rolled back by a later restore; an unapplied pending one has none); a new Worker continues. A store without transactions is caught by the kills at `write` and `sync` calls
| SQ-2 | Fault injection with a SQLite VFS wrapper that fails a chosen `write`, `sync` or `truncate` call: the transaction is rolled back or `Indeterminate`; after an `Indeterminate`, the next transaction (a read included) sees the commit absent, and so does a reopen after a simulated crash; after reopen the store is a committed state. Implemented in `crates/entelia-sqlite-faults` (test only; the one crate allowed `unsafe`): every `write` and `sync` call of an Engine commit fails in turn (an even sample of 40 for a 6 MB commit); the simulated crash is a copy of the database and WAL files taken while the store is open, both right at the fault (a committed state: present if applied, absent if rolled back, either if indeterminate) and after the next transaction (the same decision as the store's). A commit that fits in the page cache writes only at `COMMIT`, so its faults are indeterminate; one that spills pages writes them before `COMMIT` (those faults roll back), and faults in the WAL checkpoint after a commit leave it applied. A fault in the deciding transaction makes it `Unavailable`, and the next one decides. An indeterminate commit is always decided absent: §3 allows present only when the WAL index already counted the frames, which a failed `write` or `sync` never leaves. A commit never calls `truncate`
| SQ-3 | Opening or backing up a database of a newer or unknown `user_version` fails, naming both versions, and leaves the file and its WAL byte for byte (`tests/sqlite.rs`); one of another `format` fails without changing it. An upgrade that fails at any step rolls that step back whole (§4.1) |
| SQ-4 | Concurrent readers during writes see only committed snapshots (WAL) |
| SQ-5 | Backup taken under load restores to a store that passes `verify` |
| SQ-6 | Every write path killed at each `write` and `sync`, its segment files at a file-size limit, and faulted (a full disk from each `write` on, each `write` and `sync` failing once, a segment file failing): whole before or after, the answer agreeing, copies whole or absent, the store continuing (§5.1; `crates/entelia-sqlite-faults/tests/operations.rs`; the server on a full disk, `crates/entelia-server/tests/faults.rs`) |
| SQ-7 | Damage at rest reported by `verify`, `check_archive` and `check_rows`, and a server reading it stops; what is not detected pinned; a damaged or cut WAL opens at a commit or is refused (§5.2; `crates/entelia-store-sqlite/tests/corruption.rs`, `tests/wal.rs`, `crates/entelia-server/tests/faults.rs`) |
| SQ-8 | A group-commit batch of several commits killed at each `write` and `sync` of its `COMMIT`, each failing once, and the disk full from each `write`: all or nothing, no answer before the `COMMIT`, answers alike and agreeing with `outcome`, the store verifying and continuing (§5.1; `crates/entelia-sqlite-faults/tests/group_crash.rs`) |
| SQ-9 | A power loss at each `sync`, unsynced writes lost or half kept: every acknowledged operation kept, the state one after an operation, the store verifying (§5.1; `crates/entelia-sqlite-faults/tests/power_loss.rs`) |
| SQ-10 | Damage to a row that decides access, one missing, or an older one put back never authenticates or authorizes: every read that meets it is `Corrupt` and writes nothing, a server stops although it remembers the credential, the store no longer opens, and no backup of it is kept (§4.9; `crates/entelia-store-sqlite/tests/access.rs`, `crates/entelia-server/tests/faults.rs`, `tests/cli.rs`) |

## 7. Limits

SQLite's own limits apply (a `BLOB` up to 1 GB by default; one writer). Payload and view size
limits are decided after measurement (`architecture.md` §5); the server enforces a request-size
limit before the Engine is called.

## 8. Performance check [I]

Directive gate G1, E-08: `scripts/perf-check.sh` runs the measurement example's `check` mode
(`crates/entelia-store-sqlite/examples/measure.rs`, the workloads of its sections 1 and 2) in a
release build: 1 Worker over 100 executors (5 000 activations a run); 4 and 16 Workers over 1 000
(2 000); 16 Workers through 3 Engines over one file (2 000). An activation is an offered acquire,
a commit and a release, three write transactions. Each configuration runs five times on a new
store, which must `verify` after its run; the check takes the median of the runs' activations per
second and of their p95 activation latency, and compares them with the committed baseline
`crates/entelia-store-sqlite/examples/perf-baseline.txt`:

- the median rate must reach the minimum, 90 % of the v0.1.2 figure
  ([`docs/plans/v0.1.2-measurements.md`](../plans/v0.1.2-measurements.md)): 273, 857, 1 701 and
  986 activations/s;
- the median p95 may exceed the baseline's by at most 20 %; the baseline p95 was measured with the
  check itself on the v0.1.2 build on the development machine.

It exits 1 on a regression. The figures compare only on the same machine and workload; run it on
an otherwise idle machine. It is not part of `cargo test` (it takes about two minutes and needs a
quiet machine).

Run on the development machine, 2026-12-16 (16 cores, load average about 3 from other work),
after the `m0` fix of §4.7: medians 282, 948, 2 182 and 1 143 activations/s against the minimums
273, 857, 1 701 and 986; median p95 4.88, 4.81, 8.44 and 5.09 ms against the limits 6.14, 5.75,
11.30 and 6.48: no regression. The 1-Worker figures sit close to their floor and vary between
runs (260–301 activations/s, p95 3.6 or 5.5 ms): `fsync` bound, they move with the disk.
After the digests of receipt, input and output rows (§4.7), 2026-12-16 (load average 3.5–5.2 from
other work during the run): medians 294, 980, 2 103 and 1 128 activations/s; median p95 4.79, 5.19,
9.14 and 5.80 ms: no regression. One run of 4 Workers and one of 16 through 3 Engines were slow
(602 and 1 010 activations/s, p95 14.1 and 13.0 ms), which the median absorbs.
