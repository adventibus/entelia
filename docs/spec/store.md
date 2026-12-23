# Store contract

**Status:** approved (Phase 3, 2026-12-07). The contract between `entelia-engine` and any
storage backend. It is defined in `entelia-engine` and names no product. The SQLite backend is
specified separately in [`store-sqlite.md`](store-sqlite.md). Architecture: §2.2, §3.12.

Labels as in [`engine.md`](engine.md): **[F]** formal requirement, **[I]** implementation decision.
Nothing in this document is product-specific; a statement that only holds for one product belongs
in that backend's document.

## 1. Division of responsibility

| | Engine | Store |
|---|---|---|
| execution semantics (premises, legality, realization, Executable, restore) | **all** | none |
| what a transition reads and writes | decides | executes |
| atomicity, isolation, durability of a transaction | relies on | **guarantees** |
| concurrency control (locks, MVCC, single writer, retries) | assumes only §3 | **chooses** |
| encoding of values | encodes and decodes | stores bytes as given |
| indexes and query plans | states the queries it needs (§2.3) | **chooses** |

A backend implements the operations of §2 with the guarantees of §3. It adds no rule, inspects no
encoded value, and exposes no product concept (connections, SQL, isolation-level names, locks,
pages, write-ahead logs) through the contract.

[F] The formal basis is D7: the DEM state is the Store's content; every transition is one atomic
change of it; a concrete Store must make each transition atomic and durable, and how is not
specified.

## 2. Logical data model

Entities, keys and fields, independent of representation. "Bytes" are opaque values encoded by
the Engine ([`engine.md`](engine.md) §1.3); a backend stores and returns them exactly.

### 2.1 Entities

| Entity | Key | Fields | Kind |
|---|---|---|---|
| **Meta** (one) | — | `format: u32`, `generation: u64`, `journal_length: u64`, `next_right: u64`, `next_seq: u64`, `m0: bytes`, `horizon: u64`, `base_digest: bytes`, `x_floor: u64`, `input_floor: u64` | EM/DEM state and physical counters; the horizon and its bookkeeping ([`engine.md`](engine.md) §3.7) |
| **Executor** | `cre: Cre` | `data: bytes`, `decl: bytes?`, `executable: bool`, `offer_key: u64?` (set for every executable executor; §2.1 invariants), `not_before: u64?`, `sched_state: bytes`, `touched: bool`, `last_acquired: u64?`, `class: text?` (engine.md §7.1) | data: EM; decl, executable: derived; rest: physical (offer metadata, [`scheduler.md`](scheduler.md)) |
| **Channel** | `name: ChannelName` | `ref: bytes`, `plus_owner: Cre`, `plus_h: bytes`, `minus_owner: Cre`, `minus_h: bytes` | EM |
| **Right** | `cre: Cre` | `worker: text`, `x: u64` (unique), `n: u64`, `view: bytes`, `observed_at: u64`, `lease_expires: u64?`, `credential: text?` | DEM; lease and credential (the Worker credential it was acquired under, [`engine.md`](engine.md) §18) physical |
| **Record** | `index: u64` | `generation: u64`, `actor: Cre`, `steps: bytes`, `decl: bytes?` | EM journal |
| **Receipt** | `(x, n)` | `index: u64`, `generation: u64` | physical |
| **Checkpoint** | `index: u64` | `state: bytes` | physical, derived |
| **Exposure** | `alias: text` | `cre: Cre` (unique) | physical |
| **Input** | `id: u64` | `alias: text`, `cre: Cre`, `body: bytes`, `submitted: u64`, `taken: (index, generation)?` | physical |
| **Output** | `(cre, key: text)` | `seq: u64` (unique, increasing), `body: bytes`, `posted: u64`, `acked: bool` | physical |
| **Credential** | `name: text` | `token_sha256: bytes` (unique), `classes: [text]?` (a sorted set), `added: u64`, `disabled: u64?` | access control ([`engine.md`](engine.md) §18), outside the logical state: no restore or resource replacement touches it |

`Cre` and `ChannelName` are structured keys ([`engine.md`](engine.md) §1.1); a backend may store
them in any injective form.

Invariants the Engine maintains and a backend need not check (it may, as constraints):
records are `horizon+1..journal_length` (`1..journal_length` while `horizon = 0`); a right's
`cre` is an executor; output `seq` values are unique; every executable executor has an `offer_key`.
Offer keys may repeat; ties are ordered by `cre`.

### 2.2 Operations inside a transaction

Read operations (available in read and write transactions):

| Operation | Returns |
|---|---|
| `meta()` | Meta |
| `executor(cre)` | Executor or none |
| `channel(name)` | Channel or none |
| `channels_of(cre)` | every Channel with `plus_owner = cre` or `minus_owner = cre` |
| `right(cre)` / `right_by_x(x)` | Right or none |
| `rights_of_worker(worker)` | every Right with that worker |
| `rights_of_credential(name)` | every Right with that credential, ascending by `cre` |
| `credential(name)`, `credential_by_token(digest)` | Credential or none |
| `credentials()` | every Credential, ascending by `name` |
| `expired_rights(now)` | `(cre, x)` of every Right with `lease_expires ≤ now` |
| `records(from, to)` | Records with `from ≤ index ≤ to`, ascending |
| `receipt(x, n)` | Receipt or none |
| `checkpoint_at_or_before(i)` | the Checkpoint with the greatest `index ≤ i`, or none |
| `last_checkpoint()` | the greatest `index` of a Checkpoint, or none, without reading any state |
| `offer_candidates(now, limit, classes?)` | up to `limit` executors with `executable`, no Right, and `not_before` absent or `≤ now`, ascending by `(offer_key, cre)`; with `classes`, only those whose `class` is one of them |
| `executable_executors()` | every `cre` with `executable` |
| `all_executors()`, `all_channels()`, `all_rights()` | everything, in key order |
| `exposure(alias)`, `exposure_of(cre)`, `exposed_count()` | Exposure lookups |
| `exposures()` | every Exposure, ascending by `alias` |
| `input(id)`, `pending_inputs(cre, g)`, `pending_input_count(cre, g)` | Input; the pending inputs of `cre` offered at generation `g` (unfenced, or fenced to `g`), ascending by `id`; their number, without reading bodies |
| `last_input_id()` | the greatest input id ever issued, `0` if none |
| `min_receipt_x_after(h)` | the least `x` of a Receipt with `index > h`, or none |
| `outputs(cre, after_seq, limit)` | Outputs ascending by `seq` |

Write operations (write transactions only), in one trait for each duty; `WriteTx` is all five. A part
of the Engine is given the trait of its duty, so one that tries to change the logical state does
not compile:

| Operation | Effect |
|---|---|
| **`LogicalWrite`** | *the logical state and its history: the kernel and execution* |
| `put_meta(m)` | replace Meta |
| `put_executor(e)`, `delete_executor(cre)` | upsert, delete |
| `put_channel(c)`, `delete_channel(name)` | upsert, delete |
| `replace_resources(executors, channels)` | delete every Executor and Channel, insert the given ones |
| `put_right(r)`, `delete_right(cre)`, `delete_all_rights()` | upsert, delete |
| `append_record(r)` | insert at `index = journal_length + 1`, which is the last stored record plus one, or `horizon + 1` (Meta) when none is stored above the horizon; fails otherwise |
| `truncate_records(i)` | delete Records with `index > i` |
| `forget_records(h)` | delete Records with `index ≤ h`; `records(from, to)` then returns none of them. The Engine writes `horizon = h` in Meta in the same transaction |
| `put_receipt(x, n, r)` | insert; fails if `(x, n)` exists |
| `delete_receipts_below(x)` | delete Receipts with `x' < x` |
| **`OfferWrite`** | *the scheduling policy's metadata: what calls the Scheduler* |
| `put_offer(cre, offer)` | replace `offer_key`, `not_before` and `sched_state` of a live Executor and nothing else of it; fails if it is not live |
| `clear_due_delays(now)` | `not_before := none` for every Executor with `not_before ≤ now` |
| **`WorkerWrite`** | *Workers: credentials, and the end of a lease* |
| `put_credential(c)` | upsert by `name`; fails if another Credential has the same `token_sha256` |
| `renew_lease(cre, x, expires)` | set `lease_expires` of the Right `x` of `cre` and nothing else of it; fails if that is not its Right |
| **`ExternalWrite`** | *the external boundary: exposures, inputs, outputs* |
| `put_exposure(alias, cre)`, `delete_exposure(alias)` | upsert by `alias`; fails if another alias already names `cre`; delete |
| `insert_input(i)`, `put_input(i)` | insert with a new increasing `id`; update |
| `delete_inputs_taken_through(h)` | delete Inputs taken by a record `≤ h` |
| `insert_output_if_absent(o)` | insert unless `(cre, key)` exists; reports which |
| `ack_outputs_through(cre, seq)` | acknowledge Outputs of `cre` with `seq' ≤ seq`: bodies deleted, no longer listed by `outputs`; the keys stay, so `insert_output_if_absent` still keeps the first per key; returns how many were newly acknowledged |
| **`CheckpointWrite`** | *checkpoints* |
| `put_checkpoint(c)`, `delete_checkpoints_after(i)`, `delete_checkpoints_before(i)` | insert; delete those with `index > i`, `index < i` |

Reads inside a write transaction see that transaction's earlier writes. Integer arguments that no
stored value can have (`2^63` or more, §2.1 and [`engine.md`](engine.md) §2) are never a failure:
a lookup by one finds nothing, and a bound (`now`, an upper index) of one covers every stored value.

### 2.3 Required access paths

The contract states the queries, not the indexes. A conforming backend serves each in time
proportional to its result (plus a logarithmic factor) on any size of store, except the `all_*`
operations and `exposures()`, which are linear: `executor`, `channel`, `right`, `right_by_x`,
`receipt`, `input`, `exposure`, `channels_of`, `expired_rights`, `offer_candidates`, `records(from, to)`,
`checkpoint_at_or_before`, `last_checkpoint`, `put_offer`, `renew_lease`, `pending_inputs`, `pending_input_count`, `outputs`, `clear_due_delays`,
`credential`, `credential_by_token`, `rights_of_credential`.
Inputs fenced to another generation are not part of a `pending_inputs` or `pending_input_count`
result, so they are not read either. For
`offer_candidates` the result is the page plus the executors whose `not_before` has passed and not
yet been cleared; the Engine clears them in every offered acquire (`engine.md` §3.1), so each delay
is paid once. The conformance suite measures none of this; Phase 5 benchmarks do.

## 3. Transactions

```rust
pub trait Store: Send + Sync {
    type Read<'a>: ReadTx where Self: 'a;
    type Write<'a>: WriteTx where Self: 'a;

    fn read<T, E: From<StoreFault>>(&self, f: impl FnMut(&Self::Read<'_>) -> Result<T, E>) -> Result<T, TxError<E>>;
    fn write<T, E: From<StoreFault>>(&self, f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>) -> Result<T, TxError<E>>;
}

pub enum TxError<E> {
    Aborted(E),            // f returned Err: nothing was written
    Unavailable(String),   // the transaction did not commit; nothing was written
    Indeterminate(String), // the commit may or may not have happened
    Corrupt(String),       // stored content violates the format, or the caller broke the contract; the Engine stops
}

pub struct StoreFault { pub kind: FaultKind /* Unavailable | Corrupt */, pub message: String }
```

`E` is the caller's error (the Engine's premise failures); every operation of §2.2 returns
`Result<_, StoreFault>`, which `?` turns into `E`. **A failed operation poisons the transaction:**
whatever `f` then returns, `read`/`write` report the fault (`Unavailable` or `Corrupt` by its
kind) and nothing is written. An operation that "fails" in §2.2 (a duplicate receipt, a second
right with the same `x`, an append at the wrong index, a second alias for one executor) is a
contract violation by the caller — an Engine defect — and fails with `Corrupt`. `Corrupt` thus
covers both stored content that violates the format and a caller that broke the contract; the
Engine stops on either. The Engine checks what a request can legitimately get wrong (an alias in
use, for example) before the operation, so no request reaches a `Corrupt` failure.

**Guarantees a backend gives.**

1. **Atomicity.** A write transaction's writes become visible and durable all together when
   `write` returns `Ok`, and none of them otherwise — except `Indeterminate`, after which they are
   either all present or all absent.
2. **Strict serializability.** Committed write transactions have the effect of a serial order
   that respects real time: a transaction that starts after another returned `Ok` is ordered after
   it. Every write transaction observes the state produced by all transactions before it. A read
   transaction observes the state after a prefix of that order that includes every transaction
   which returned `Ok` before the read started; it never sees part of a transaction. An
   `Indeterminate` transaction is decided (present or absent) before any transaction that starts
   after `write` returned is ordered. Without this, `outcome` could answer from an old snapshot
   and call a commit that was applied `not_applied` ([`engine.md`](engine.md) §8).
3. **Durability.** After `write` returns `Ok`, the transaction survives a crash of the process and
   of the machine, provided the storage device keeps data it has acknowledged as durable.
4. **Re-execution only after a definite abort.** A backend may run `f` again for one call only
   when the previous run **certainly did not commit** (for example a serialization conflict
   reported before commit). It never re-runs `f` after a commit whose result is unknown; it reports
   `Indeterminate` instead. Only the last run's writes take effect. The Engine's `f` has no effect
   outside the transaction (no notification, no I/O; [`engine.md`](engine.md) §15), so a re-run is
   invisible to it.
5. **Exact values.** Bytes and integers are returned exactly as written.
6. **Thread safety.** `read` and `write` may be called concurrently from several threads.

**Three outcomes, handled differently.**

| Outcome | `write` returns | Meaning | Engine | Caller |
|---|---|---|---|---|
| committed | `Ok` | all writes durable | returns the result, then notifies | — |
| aborted | `Aborted` (a premise failed) or `Unavailable` (the store did not commit) | nothing written | returns the error (`store_unavailable` for the latter) | may retry |
| indeterminate | `Indeterminate` | all or nothing, unknown which | **does not retry**; returns `outcome_unknown` | settles first, per operation ([`api.md`](api.md) §1): `outcome` for commits ([`engine.md`](engine.md) §8), the worker's rights listing for an acquire, the generation for a restore; release and heartbeat may be repeated |

Receipts are written inside the commit's own transaction precisely so that an indeterminate commit
can be settled. `Corrupt` stops the Engine.

**What the contract does not say.** How a backend achieves 1–3 (one writer, locks, MVCC with
conflict detection), whether transactions wait or fail fast under contention, and how often it
retries. A backend that retries must eventually return (`Unavailable` after its bound).

## 4. Conformance suite

Feature `store-conformance` of `entelia-engine`: a test module any backend's test crate
instantiates with a factory `fn() -> impl Store` (fresh empty store) and, for reopen tests, a
factory that reopens the same storage. Every Milestone 1 backend passes all of it; then the
Engine-level differential and property tests ([`verification.md`](verification.md)) run once
per backend.

| ID | Test |
|---|---|
| SC-1 | Round trip: every entity written is read back field for field; byte values exactly, including empty and large (1 MiB) values |
| SC-2 | Read-your-writes inside one write transaction, for every operation |
| SC-3 | Atomicity: `f` returns `Err` after `k` writes, for every `k` up to the transaction's length — the store equals its state before |
| SC-4 | Atomicity on a failed operation: after `k` writes an operation fails (a duplicate receipt), `f` ignores it, writes on and returns `Ok`; the outcome is `Corrupt` and the store equals its state before. `Unavailable` faults need injection inside the backend and are its own tests |
| SC-5 | Durability across reopen: committed transactions are present after reopen; an unfinished one (`f` panicked) is absent and the store still works. A process killed while `f` runs is the backend's own test |
| SC-6 | Serializability: `T` threads each run `N` transactions that read a counter and two rows and write them back incremented; final values equal `T × N` and no read observes a half-applied transaction |
| SC-7 | Snapshot reads: a read transaction running across concurrent writes returns values from one committed state |
| SC-7a | Real-time order: a read or write transaction started after a write returned `Ok` sees that write, from every thread |
| SC-8 | Re-execution: a backend that retries `f` leaves only the last run's writes (checked with a wrapper that forces one retry) |
| SC-9 | Journal: `append_record` only at `journal_length + 1` (otherwise `Corrupt`); `records(from, to)` ranges; `truncate_records(i)` then appends from `i + 1` |
| SC-10 | Checkpoints: `checkpoint_at_or_before` picks the greatest `≤ i`, `last_checkpoint` the greatest; `delete_checkpoints_after` |
| SC-11 | Offer candidates: only `executable`, without right (also after the row of an executor holding a right is rewritten, or deleted and written again in one transaction), `not_before` absent or `≤ now`, with or without a preceding `clear_due_delays`; ascending `(offer_key, cre)`; `limit` respected; cost independent of the number of executable and of delayed executors beyond the page and the due-but-uncleared ones |
| SC-12 | `channels_of` returns channels owned at either end, both ends at once included; `right_by_x`; `expired_rights`; arguments of `2^63` or more find nothing or bound everything, never fail |
| SC-13 | Uniqueness: duplicate receipt `(x, n)`, duplicate right `x` and a second alias for one executor fail with `Corrupt`; `insert_output_if_absent` keeps the first |
| SC-14 | `replace_resources` replaces all executors and channels and leaves rights, records, receipts, inputs and outputs untouched |
| SC-15 | Input ids and output `seq` increase across transactions and across reopen, deletions included; `last_input_id` |
| SC-16 | Forgetting: `forget_records(h)` removes exactly `≤ h`, appends continue at `journal_length + 1`, `truncate_records(i ≥ h)` works after it; `delete_checkpoints_before`, `delete_receipts_below`, `delete_inputs_taken_through` (pending inputs stay) delete exactly their ranges; `ack_outputs_through` hides exactly its range and a repeated key is still refused; `min_receipt_x_after` |
| SC-17 | Credentials: `put_credential` upserts by name, a second name with the same `token_sha256` fails with `Corrupt`; `credential`, `credential_by_token`, `credentials` (by name); `rights_of_credential` finds exactly the rights written with that credential; `replace_resources` and `delete_all_rights` leave credentials untouched |
| SC-18 | Narrow writes: `put_offer` changes the three fields of the policy and nothing else, `renew_lease` the lease's end and nothing else, whatever the rows hold; `put_offer` of an executor not live, and `renew_lease` of a right not held or of another `x`, fail with `Corrupt` and change nothing |

Process-kill and power-loss tests are backend-specific (they need the backend's files); each
backend document states its own ([`store-sqlite.md`](store-sqlite.md) §6).

## 5. Adding a backend

A new backend (for example PostgreSQL) is a new crate implementing `Store`, passing §4, then the
Engine-level suites. It changes nothing in `entelia-engine`. If a backend cannot provide a
guarantee of §3, it is not a backend for this contract; the contract is not weakened for it.
