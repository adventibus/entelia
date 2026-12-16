# G1 review: Engine store qualification (`feature/g1-qualification`)

Scope: the whole diff of `feature/g1-qualification` against `origin/develop` (`72f87bd`). That is
`fc2aafe`, `a3e1d8c`, `83d2372` and `e0b593a`, plus the commit that closes the open store items
and the blocking findings below. Two reads went into this review:

- an independent read of `72f87bd..e0b593a`, made from the git objects without building anything;
- a check of each of its claims against the code, and the findings that came up while closing the
  store items.

Line numbers are those of the final branch.

Severity: **blocking** (wrong state, lost acknowledged data, or a gate requirement unmet);
**major**; **minor**; **nit**.

## Findings

### Blocking (fixed in this branch)

**B1. Damage to receipts, inputs and outputs was not detected.** `crates/entelia-store-sqlite/src/tx.rs`,
receipt, input and output reads; `docs/spec/store-sqlite.md` §5.2 at `e0b593a`.

- No digest covered these rows, and `verify` does not derive them.
- `damage_to_receipts_and_inputs_is_not_reported` pinned the gap:
  - a changed receipt made `outcome(x, n)` name another record;
  - a changed input body or output was served as written.
- Gate G1 requires that such damage is detected and that the store stops safely.

Fixed:

- Schema 8 adds a `digest` column to `receipt`, `input` and `output` (`schema.rs` `DIGEST`).
  The digest is a SHA-256 of the table name and every column as stored (`tx.rs:444` `row_digest`).
- Every write of these rows writes the digest:
  - `put_receipt`;
  - `insert_input` and `insert_output_if_absent`, after SQLite has assigned the id;
  - `put_input`;
  - `ack_outputs_through` (`tx.rs:1167`), which first reads and checks each row it acknowledges.
- Every read checks the digest: `receipt`, `min_receipt_x_after` (for the row that answers,
  `tx.rs:900`), `input`, `pending_inputs` and `outputs`.
- The new `SqliteStore::check_rows` (`lib.rs:324`) checks every such row.
  - `entelia-server verify` runs it.
  - So does the check of a new backup (`crates/entelia-server/src/main.rs`).
- The upgrade 7 → 8 computes these digests (`schema.rs:130` `seal_rows`).

Tests:

- `corruption.rs` `every_damage_is_reported` covers 14 new damages:
  - a receipt's right, commit number, index and generation;
  - an input's body byte, alias, fence, time, and its taken state;
  - an output's body byte, key and executor, acknowledged and not.
  - Each must be reported by its digest; the test now asserts the message.
- `an_engine_reading_a_damaged_receipt_input_or_output_answers_corrupt` checks that the Engine
  reports `Corrupt`, and that an acknowledgement resting on a damaged output changes nothing.
- `entelia-server/tests/faults.rs` covers a damaged receipt, input and output. Each stops the
  server at the first read: `503 outcome_unknown`, the serving loop ends.

Mutation checks. With each digest check removed, its tests fail:

- `every_damage_is_reported` and the Engine test, for each of the three checks;
- the three server tests, for the three checks together.

**B2. The upgrade 7 → 8 had no test on a store written by the version-7 build**, and none of its
refusal. Independent review, finding 8.

Fixed by `tests/upgrade_8.rs`:

- The old build's own store `fixtures/develop-v7.db` (1 753 records and receipts) is upgraded,
  every row is unchanged, the store verifies, and `check_rows` checks every receipt.
  - The fixture is byte-identical to E-10's and was made by the same script.
- A version-7 store with rows in every digested table is upgraded. Every row is as before, every
  digest is the one this build writes, and the pre-upgrade copy is the version-7 store.
- A chunk that differs from its key refuses the upgrade, and the store stays at version 7,
  unchanged.

Mutation checks:

- without `seal_rows`, the first test fails;
- with the upgrade skipped, both fail.

### Minor (fixed in this branch)

**m1. A concurrent first open could run an upgrade twice.** `schema.rs:89`, `schema.rs:173`.

- `upgrade` reads `user_version` outside the upgrade's transaction.
- A second process that opens a version-6 or version-7 store at the same moment waits on
  `BEGIN IMMEDIATE`, then runs the step again:
  - on a version-8 store, `upgrade_6` would set `user_version = 7`;
  - the next open's `ALTER TABLE … ADD COLUMN digest` would then fail with "duplicate column", and
    the store would no longer open.
- §3.2 does not support opening an old store from several processes at once, so this is robustness.
- Fix: both steps read the version again inside the transaction and do nothing if it moved on.

**m2. Error paths of the upgrades.** `schema.rs:86`–`124`.

- An `ALTER` that failed inside `execute_batch("BEGIN IMMEDIATE; …")` left the transaction open.
- A failed `ROLLBACK` replaced the refusal as the error.
- Fix: `BEGIN IMMEDIATE` runs alone. The `ALTER`s run inside the guarded closure. A rollback error
  is dropped, and the connection's close rolls back.

**m3. The refusal message was false after a chained upgrade.** `schema.rs:95`.

- "nothing was changed" is false when 6 → 7 has already committed.
- Fix: "the store stays at version 7, unchanged".

**m4. `every_damage_is_reported` accepted any error.** Independent review, finding 9.

- Fix: damage that a digest covers must be reported by that digest ("differs from its digest" /
  "differs from its key").

**m5. Docs.**

- `operations.rs` header still named the upgrades 6 → 7 and 4 → 7.
- §4.1 had a double blank line.
- §5.1 had a line over the width.
- Fixed.

### Minor (no code change; documented)

**m6. A failed backup can leave `<dest>.archive/`.** `lib.rs:201`. Independent review, finding 4.

- Segment files are copied into `<dest>.archive/` before `dest` is linked. A backup killed or
  failed while copying them leaves that directory, which no store names.
- It is never read. A later backup to `dest` overwrites its files.
- Now documented in §5.1.
- Possible later change: copy into `<partial>.archive` and rename it after the link.

**m7. A backup now needs hard links on the destination's file system.** `lib.rs:854`.
Independent review, finding 3.

- `VACUUM INTO dest` worked on FAT, exFAT and some FUSE and SMB mounts. A hard link does not.
- The link is what makes "never a partial file under the name" hold without replacing a file.
- Documented in §5.1. No action.

**m8. Two processes with the same pid** (separate PID namespaces sharing a volume) could pick the
same `.partial-<pid>-<n>` name. `lib.rs:845`. Independent review, finding 2.

- The cleanup of one would then remove the other's copy.
- That backup then fails at `hard_link` (ENOENT). Nothing is corrupted.
- No action now. Reserving the name with `create_new`, or adding a random suffix, would close it.

### Checked, no action

- **Backup leftovers** (independent review, finding 1). The concern: the read-only open of the
  `.partial` copy might leave `-wal` and `-shm` beside it.
  - Checked: `VACUUM INTO` writes a rollback-journal database (header bytes 18–19 are `1, 1`).
  - Opening it read-only creates neither file.
  - No leftover. No action.
- **Digest coverage of record and meta writes.**
  - Every SQL statement that writes `record` or `meta` writes the digest, or only deletes rows.
  - Upgrades 1–6 run before the columns exist.
  - `put_meta` writes the digest in its conflict branch too.
- **`group_crash.rs` and the new digests.** A receipt's digest covers its record index, which
  depends on the order the batch's members ran in. The test's dump already left out that index,
  so it now also leaves out the receipt's digest. `check_rows` is run wherever the test runs
  `verify`, so the digest is still checked.
- **The `m0` cache** (`tx.rs:329`).
  - It compares the full bytes, never a hash or a pointer, so it cannot return another `m0`'s
    digest.
  - Another store on the same thread only misses the cache.
- **Copy, sync, link.**
  - The `.partial` file is synced before the link, and the directory after it.
  - `hard_link` never replaces a file.
  - A kill at any step leaves either no `dest`, or a whole, synced `dest` and a `.partial`.
  - The pre-upgrade copy is taken before the first upgrade step.
- **Version refusal.** A version-8 store opened by a version-7 build is refused by
  `check_version` (SQ-3). Nothing converts back. The pre-upgrade copy is the way back.
- **`group_crash.rs`** is not vacuous: each kill point needs at least one run whose six commits
  formed one batch.
- **API behaviour.** No signature or error variant changed.
  - New: `SqliteStore::group_now` and `SqliteStore::check_rows`.
  - The `entelia-server verify` line also counts the rows checked.
  - Copy errors name the `.partial` path.
  - A failed backup leaves no partial `dest`, which is an improvement.
  - A `Corrupt` read still answers `503 outcome_unknown` and stops the server. The only difference
    is that it now also happens for receipts, inputs and outputs.
  - Cost: an input submit and an output post each write their row and then its digest, two
    statements in one transaction. Commits are unaffected, apart from one 32-byte SHA-256 for the
    receipt. See the performance check.

### Nit (no action)

- `append_record` (`tx.rs:1074`) clones `steps` and `decl` to build the record it hashes: one
  extra copy of the payload per commit. It could be removed by encoding from borrowed fields. The
  performance check passes with it.
- §4.7 precedes §4.1 in `store-sqlite.md`. The upgrade section was already placed after §4.6 on
  `develop`.

## What gate G1 required of the store, and where it is shown

| Item | Test | Mutation |
|---|---|---|
| receipt damage detected, the store stops safely | `corruption.rs` (`every_damage_is_reported`, `an_engine_reading_…`), `entelia-server/tests/faults.rs` `a_damaged_receipt_…` | receipt digest check removed: both `corruption.rs` tests fail (4 damages not reported); with the three checks removed, the three server tests fail |
| input and output damage detected | the same, `a_damaged_input_…`, `a_damaged_output_…` | input check removed: 5 damages not reported, the Engine test fails; output check removed: 5 damages not reported, the Engine test fails |
| a damaged or cut WAL: a committed prefix or refused, never a wrong state | `wal.rs` `a_cut_or_damaged_wal_opens_at_a_commit_or_is_refused` (170 frames; 1 372 variants) | WAL checksums recomputed after the damage (SQLite blind): the digests refuse 9 variants, the test passes. With the digest checks also removed, 2 variants open in a state no commit made, and the test fails |
| power loss: no acknowledged commit lost, the store verifies | `entelia-sqlite-faults/tests/power_loss.rs` (59 sync points, 117 images: unsynced writes lost, or the first half kept) | `synchronous = NORMAL`: 8 of 23 images lose acknowledged operations, and the test fails |

The power-loss model is new in `entelia-sqlite-faults` (`power_track`). For each tracked file it
keeps the content as of the last `sync`, plus the `write` and `truncate` calls made since. At each
`sync` it writes the images of a loss at that moment. Two things are not modelled:

- directory entries (the store's files exist before the workload starts);
- writes reaching the disk out of order within one file.

## Merge preparation

### Rebase on `origin/develop`

The branch is based on `72f87bd`, which is `origin/develop`. `git merge-tree` against
`origin/develop` reports no conflict, so a rebase is a no-op.

### What E-10 (`feature/e10-credentials`, `557509b`) must do after G1 is merged

E-10 was written on `72f87bd` and also takes the schema from 7 to 8: Worker credentials,
`worker_credential`, `worker_credential_class`, `right.credential`. G1 merges first and keeps
version 8. After rebasing, E-10 is version 9.

`git merge-tree` of the two branches conflicts in:

- `schema.rs`
- `tx.rs`
- `tests/chunks.rs`
- `tests/classes.rs`
- `tests/forget.rs`
- `docs/spec/store-sqlite.md`

1. **Schema.**
   - `VERSION = 9`.
   - `create` writes `{SCHEMA} {CHUNK} {SEGMENT} {HORIZON} {FENCE} {DIGEST} {CREDENTIALS}`, then
     `user_version = 9`.
   - In `upgrade`, after G1's `if version == 7 { upgrade_7 }`, add
     `if version == 8 { upgrade_8 }`. `upgrade_8` adds the credentials and sets
     `user_version = 9`. It runs `BEGIN IMMEDIATE` alone, reads the version again inside the
     transaction (as `upgrade_6` and `upgrade_7` now do), and returns if the version is no
     longer 8.
   - The chain is 1 → … → 7 → 8 → 9. Never 7 → 9 directly: the digests of 8 must be computed.
   - The module header becomes "schema version 9 … the upgrades from 1–8".
2. **Digests for the new rows.** G1 gives no digest to `right`, so `right.credential` is not
   covered. Neither are `worker_credential` and `worker_credential_class`.
   - These are access control. A damaged `disabled`, `scoped` or class row silently widens a
     Worker's access.
   - Either give them digests checked at every read, in the way of §4.7 (`row_digest`), and add
     them to `check_rows` and to `corruption.rs`'s damages;
   - or add them to the pinned limit `damage_to_rights_and_exposures_is_not_reported` and to
     §5.2's "Not detected". The first is recommended.
3. **Tests that take a store back to an older version.**
   - These SQL sequences are in `tests/chunks.rs`, `classes.rs`, `forget.rs` (2),
     `entelia-sqlite-faults/tests/operations.rs` (the version-4 store), and E-10's
     `credentials.rs`.
   - Each must drop both G1's five digest columns (`record`, `meta`, `receipt`, `input`,
     `output`) and E-10's credential tables and column.
   - Assertions of `user_version == 8` after an upgrade become `9`.
   - The "future version" refusal in `credentials.rs` (`user_version = 9`) becomes `10`, and its
     "current version" (`8`) becomes `9`.
4. **Upgrade tests.**
   - E-10's `credentials.rs` opens `develop-v7.db`, which now upgrades 7 → 8 → 9. Assert both.
   - G1's `upgrade_8.rs` builds a version-7 store by dropping the five digest columns from a
     current store. It must also drop the credentials, so that the store is version 7, not 8 + 9.
   - `the_old_builds_version_7_store_is_upgraded_and_verifies` must expect version 9.
   - Add a test of 8 → 9: a G1 version-8 store, upgraded, with its digests and rows unchanged.
     A fixture made by a G1 build would be best.
   - `operations.rs` `UpgradeFrom6` and `UpgradeFrom4` then cover 6 → 9 and 4 → 9. Update their
     names in the header and in §5.1.
5. **Fixtures.**
   - `develop-v7.db` and `make-develop-v7.sh` are already in G1, byte-identical to E-10's.
   - E-10's `fixtures/README.md` paragraph applies as it is. Its last sentence should name the
     upgrade "to versions 8 and 9", and both `tests/upgrade_8.rs` and `tests/credentials.rs`.
6. **Docs** (`store-sqlite.md`).
   - E-10's "§4.7 Worker credentials (version 8)" becomes "§4.8 Worker credentials (version 9)".
   - The schema heading becomes "## 4. Schema (version 9)".
   - The `credential` column comment becomes "version 9 (§4.8)".
   - §4.1 becomes "Upgrade from versions 1 to 8", with a paragraph for 8 → 9.
   - In `store.md` and `engine.md`, every "version 8" or "§4.7" that E-10 wrote for credentials
     becomes "version 9" or "§4.8".
7. **Server.** `main.rs` merges without conflict (G1 adds `check_rows` to `verify` and to the
   backup's check). Keep both changes.

After the rebase, E-10 must pass the same gates as G1:

- `corruption.rs`, `wal.rs`, `upgrade_8.rs`, `power_loss.rs`, `operations.rs`, `group_crash.rs`;
- `scripts/perf-check.sh`, since credentials add a read to every acquire.

## Gates on the final code

Run one at a time, each capped with `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0`,
on the branch head:

- `cargo fmt --all -- --check`: clean.
- `cargo clippy --workspace --all-targets --locked -- -D warnings`: clean.
- `cargo test --workspace --locked --no-fail-fast`: 343 passed, 0 failed, across 54 test binaries.
- `sdk/python/tests`: 330 passed.
- `scripts/perf-check.sh`: no regression.
  - Medians: 294, 980, 2 103 and 1 128 activations/s, against the minimums 273, 857, 1 701
    and 986.
  - Median p95: 4.79, 5.19, 9.14 and 5.80 ms, against the limits 6.14, 5.75, 11.30 and 6.48.
  - The machine was not idle: on 16 cores, the load average was 3.5–5.2 during the run, from SEL
    tests by other agents.
  - The baseline was taken at a load of about 3, so the comparison is fair as an indication. It is
    not an idle-machine measurement.
  - Two single runs were slow and the medians absorbed them: 4 Workers at 602 activations/s, and
    16 Workers through 3 Engines with p95 13.0 ms.
  - The tightest margin is the p95 of 4 Workers: 5.19 against a limit of 5.75.
