# Proposal: bounded journal retention (a restore horizon)

**Status:** realized in the specifications on 2026-12-16 ([`../spec/engine.md`](../spec/engine.md)
§3.7, against `entelia-formal` 0.1.2, D13), with the changes of §11; proposed 2026-12-14;
**approved 2026-12-15** by the production directive F.6
(`entelia-app` `docs/plans/implementation-directive.md`), with the conditions of §10. It changes
the restore, `verify`, `state_at`, `outcome()` and input/output status contracts. It extends
[`history-lifecycle.md`](history-lifecycle.md) §6. Until it is approved, the system keeps full
history, archived ([`../spec/store-sqlite.md`](../spec/store-sqlite.md) §4.3).

## 1. What it is

An operator sets a **horizon** `H`, a journal index. It never decreases. From then on:

- The records `1 ..= H` are deleted permanently: their rows, and their segment files.
- The **base**, the checkpoint at `H`, replaces `M0` as the start of every replay.
- A restore to `i < H` is impossible.

Lossless archival stays the default. Retention is a separate, explicit operation, never
automatic.

## 2. What stays the same

- **Indexes.** Record indexes are never renumbered. The journal is `H+1 ..= journal_length`;
  `journal_length` keeps counting from 1.
- **Identities.** Generations, right numbers `x` and identities `at(η, r, s)` are never reused or
  renumbered. `next_right` and the generation counter are untouched.
- **Above the horizon.** Replay, restore, `state_at`, `verify` and receipts are unchanged for
  `i ≥ H`.
- **Program state.** It is not affected: retention removes history, not state.

## 3. What changes, operation by operation

| Operation | Today | With horizon `H` |
|---|---|---|
| `restore(i)`, `state_at(i)` | any `0 ≤ i ≤ journal_length` | `i < H`: refused `beyond_retention`, nothing changes |
| replay (restore, `verify`) | from `M0` or a checkpoint | from the base (the checkpoint at `H`) or a later checkpoint |
| `verify` | replays from `M0`, checks every checkpoint | replays from the base and checks the base against its recorded digest (§4); history before `H` is no longer checked |
| `records(from, to)`, `/v1/admin/journal` | every record | records `≤ H` are absent; a read starting at `≤ H` answers `beyond_retention` with `H` |
| `outcome(x, n)` | `applied`, `rolled_back`, `not_applied` | as today when a receipt remains; for a right below the receipt floor (§5): `beyond_retention`, **never** `rolled_back` or `not_applied` |
| input status | `taken`/`rolled_back` from the input row | inputs taken at `≤ H` are deleted; their status answers `beyond_retention` |
| snapshot | `M0` plus the journal | the base plus the journal above `H` |

`beyond_retention` is a new answer in the API (`api.md`) and the SDKs. A client must treat it as
"known once; no longer answerable". It is never a sign that an effect did not happen.

## 4. Trusting the base

The base was produced by a replay from `M0` (or from an earlier, verified base). Before records
are deleted, the full replay checks it, and its SHA-256 is stored in `meta` (`base_index`,
`base_digest`). After that, `verify` can only check that the base is the one recorded and that
everything after it replays. A corruption of history before `H` can no longer be detected:
that is the price of deletion, and it is stated here so that it is accepted knowingly.

## 5. Receipts, inputs and outputs

- **Receipts.** A right older than every live right, whose commits are all at or below `H`, is
  no longer asked about by any Worker: rights end with their lease. Retention deletes the
  receipts of rights `x < x_floor`, where `x_floor` is the smallest `x` with a commit above `H`
  or still held, and records `x_floor` in `meta`. `outcome(x, n)` with `x < x_floor` answers
  `beyond_retention`. Receipts of `x ≥ x_floor` stay.
- **Inputs.** Rows taken by records at or below `H` are deleted. Pending inputs are never
  deleted.
- **Outputs.** Outputs have no acknowledgement in the Engine API. The proposal is
  `output_retention_ms`: outputs older than that, and posted at or below `H`, are deleted. A
  reader after a deleted `seq` gets a gap marker with the oldest kept `seq`. The alternative,
  keeping outputs until an explicit acknowledgement, is an API addition.

## 6. External artifacts and packages

A state that can be restored, at or above `H`, may refer to Workspace artifacts and needs the
package versions its generation's lock names. Retention therefore:

- **Packages.** Releases nothing that a generation at or above `H` locks. The SEL's artifact
  pruning (`entelia-sel` `state-lifecycle.md`, "Retiring a package") reads the horizon to know
  which locks still matter.
- **Workspace.** Does not delete Workspace data. The Workspace's own retention (versions,
  trash) is specified apart, and must keep what states at or above `H` refer to.
- **Backups.** A backup taken before retention keeps its own full history and segment files
  (backup copies them, §4.3). Retention does not reach into backups; deleting old backups is an
  operator policy.

## 7. The operation

`entelia-server retain --before H`, with the server stopped (or as an admin operation that holds
the writer):

1. Refuse if `H` is not a checkpoint index, if `H ≤` the current horizon, or if `H` is above
   the latest checkpoint.
2. Run `verify`, and take and verify a backup unless `--no-backup` is given.
3. In one write transaction:
   - set `meta.horizon`, `base_index`, `base_digest` and `x_floor`;
   - delete the record rows `≤ H`, releasing their chunks;
   - delete the checkpoints `< H`, the receipts of `x < x_floor`, and the inputs taken at
     `≤ H`;
   - delete the segment rows whose records all lie at or below `H`. A segment that straddles
     `H` is kept whole.
4. After the commit, delete the files of the deleted segment rows. A crash in between leaves
   unreferenced files, which `collect_archive` removes.

The schema change is to `meta`: `horizon`, `base_index`, `base_digest` and `x_floor`, plus a
store-format version.

## 8. Open questions for approval

1. **Formal (read 2026-12-14).** E6 (`entelia-formal` `lean/Entelia/Execution/Commit.lean`,
   `Restore`) is a relation: `restore i` *may* be taken for any `i ≤ |J|`, as
   `replay M0 (J.take i)`. No law obliges the machine to offer every `i`.
   - An Engine that refuses `restore` below `H` realizes a subset of the EM's transitions, and
     every run it produces is still an EM run. The logical `J`, `M0` and the generations are
     unchanged; only the physical storage of `J≤H` goes.
   - So retention needs no Formal change. What it gives up is operational: the ability to take
     those restores, and to re-check `J≤H` (§4).
   - To confirm: no SEL or Core argument relies on restoring below a horizon. The SEL recovery
     arguments restore to recent prefixes.
2. **Outputs.** Time-based retention (§5) or an explicit acknowledgement?
3. **Default horizon policy.** Never automatic (as proposed), or an optional "keep the last N
   records or D days" applied by the server?
4. **The oracle.** The test oracle replays from `M0`. With a base, its histories must start from
   a base state, which needs a small oracle change.

## 9. Tests (when approved)

- Restore and `state_at` below `H` are refused and change nothing; at or above `H` they equal
  the same history unretained.
- `verify` after retention passes; a changed base is found.
- `outcome()` below `x_floor` answers `beyond_retention`, never `rolled_back`.
- A crash at each step of §7 leaves the store either before or after it (the files collected).
- A backup taken before retention restores the full history.
- Identities, generations and `x` stay monotone across retention and a later restore.

## 10. Decisions (2026-12-15) and the conditions they add

1. **Approved, with an explicit restore-horizon and verification contract.** Lossless archival
   stays the default. The contract:
   - **Abstraction.** Retention is stated as a refinement, not only as a subset of transitions.
     The abstract state keeps the whole `(M0, J, η)`. The retained store
     `(B_H, J>H, η, H, base_digest)` is related to it by
     `B_H = Replay(M0, J≤H) ∧ J>H = drop H J`. Every operation the Engine still offers, at or
     above `H`, gives the answer it gives on the abstract state. Every operation below `H` answers
     `beyond_retention`, an answer the abstract machine never gives, so it is visible and never
     mistaken for another.
   - **Horizon guard.** `H ≤ min j_r` over the live rights `r`, where `j_r` is the journal
     position the right's activation observed (its `observed_at`). The arrivals of D4 for a
     live activation are then all above `H`. With no live right, the bound is the latest
     checkpoint.
   - **The base** holds what a checkpoint holds: the executors and their data, the channels
     with their owners and payloads, the last declarations, the generation, the absolute index
     `H`, `next_right` and the allocation counters. Identities are never reused across it.
2. **Outputs:** kept until an explicit acknowledgement by their reader (an API addition). A
   time-to-live is allowed only for outputs a deployment declares non-authoritative (streams).
3. **Automatic retention** is an operator-enabled policy ("keep the last N records or D days").
   It may be enabled only after the retention checkpoint, receipts, inputs and outputs,
   artifact dependencies, backups and crash-safe reclamation are verified (§9). Until then the
   operation is manual only.
4. **The oracle** is extended to start from a base: its histories carry the base state and
   index, and it checks the retained journal from there.
5. **Clients.** `beyond_retention` from `outcome()` never makes a Worker or client resend the
   commit as new: the SDK treats it as "the activation is over". It ends the activation, and the
   Engine re-offers the executor from its committed state.

## 11. Realization against Formal 0.1.2 (2026-12-16)

Formal 0.1.2 (DEM D13) has the operation this proposal describes as a transition: `forget(i)`
removes a restorable point, a restore to a forgotten point is refused, and the horizon (D-R5) with
its base representation (D-R6) is a proved realization. The Engine follows it; differences from
§1–§10:

- **The operation is `forget(before H)`**, an Engine transition (admin API and
  `entelia-server forget`), one write transaction, not a stopped-server procedure. `H` need not be
  a checkpoint index: the base is written in the same transaction. `verify` and a backup are
  the operator's steps before it, not part of it.
- **No horizon guard.** §10.1 asked for `H ≤ min observed_at`, so that D4's arrivals of a live
  activation stay computable. The Engine never computes arrivals (reads by cancellation, K2.1),
  and Formal D-R2 on views shows a held right needs only its view and the accumulated arrivals at
  it, which the actual payloads already contain. The guard limited only the oracle's literal
  `Arr`; the oracle keeps the full journal instead (§10.4 is met by the oracle tracking forgotten
  points, not by a base start).
- **Receipts of held rights** whose record is at or below `H` answer `applied`: a held right
  has seen no restore since its acquire. Other answers that need deleted rows are
  `beyond_retention`, as proposed.
- **Outputs** are deleted only by acknowledgement (`POST /v1/external/{alias}/outputs/ack`),
  decision §10.2; no time-to-live is implemented.
- **No automatic policy** (§10.3): forget only on an explicit request.
