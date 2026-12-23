# Engine specification

**Status:** approved (Phase 3, 2026-12-07). Implements `entelia-formal` `v0.1.2` (`b43a0f2`)
in the crate `entelia-engine`. Decisions it applies: [`../architecture.md`](../architecture.md) §3.
Store contract: [`store.md`](store.md). API binding: [`api.md`](api.md).

Every rule below is labelled:

- **[F]** fixed by the formal specification (section cited; nothing added);
- **[I]** an implementation decision the formal specification leaves open (alternatives in
  `architecture.md` or here);
- **[P]** a product-specific detail. The Engine has none: products appear only in
  [`store-sqlite.md`](store-sqlite.md) and the server.

The Engine is one library. Its state is the Store's content; it keeps no semantic state in memory
between calls, so any number of calls may run concurrently and a restart loses nothing (D7).

---

## 1. Values

### 1.1 Logical values [F]

| Value | Definition | Formal |
|---|---|---|
| message | a byte string; equal iff the bytes are equal; never decoded | K2.1, K4 |
| payload | a finite multiset of messages; `+` is multiset union, `0` is empty | K2.1 |
| channel name | `init(k)`, `k ∈ ℕ`, for a channel of `M0`; `alloc(x, n, i)` for an allocation | K3.1 |
| endpoint | `(chan, sign)`, `sign ∈ {+, −}`; `p̄` flips the sign | M4 |
| executor identity (`Cre`) | `gen(k)` for executor `k` of `M0`; `at(η, i, s)` for the executor spawned at step `s` of record `i` in generation `η` | E4.1 |
| channel identity (`Cre_E`) | `gen(k)` for `init(k)`; `at(η, i, s)` for the channel allocated at step `s` of record `i` | E4.1 |
| context | `(d, O, (h(p̄))_{p ∈ O})`: data, owned endpoints, incoming payloads | E12, Def. 5.2 |
| view | a context together with the right that holds it; only `O` and the incoming payloads of `O` are meaningful | D2 |
| local step | `comp`, `write`, `read`, `spawn`, `dup`, `xfer`, `close`, `term` on local names | D3 |
| realized step | `comp(a, d')`, `write(p, d0, v)`, `read(q, u, v)`, `spawn(a, c, v, e, σ)`, `dup(a, c, q, f, σ)`, `xfer(p, q, c)`, `redc(e)`, `rede(a)` on actual names | D5, Foundation |
| record | `(η, actor, steps, decl)`: generation, actor identity, realized steps, and the declared context iff `steps = []` | E3, E12.3 |

`h(p)` is the payload written **through** `p` and not yet read: a write on `p` adds to `h(p)`
(Rule 4.9), and the owner of `p̄` reads it as the incoming payload of `p̄` (Rule 4.10). A realized
`read(q, u, v)` names `q`, the endpoint whose payload is read, which is the dual of the reader's
endpoint (D5 table).

**Executor labels.** The Foundation's executor labels are free choices (fresh labels, D5). The
Engine uses the identity as the label: `gen(k)` for `M0`'s executor `k`, and the child's
`at(η, |J| + 1, s)` at a spawn. Identities are never reused (generations separate restored
branches, E6), so they are fresh labels. [I]

### 1.2 Canonical forms and orders [I]

Needed so that equal values have equal bytes (the context comparison of §6 compares bytes) and so
that API output is deterministic.

- **Message order:** lexicographic on bytes; a proper prefix comes first.
- **Payload:** a list of `(message, count)` sorted by message, distinct messages, `count ≥ 1`.
  Inputs in any order, with repeated messages, are normalized by summing.
- **Channel-name order:** every `init(k)` before every `alloc(…)`; `init` by `k`; `alloc` by
  `(x, n, i)` lexicographically.
- **Endpoint order:** by channel name, then `+` before `−`.
- **Identity order:** every `gen(k)` before every `at(…)`; `gen` by `k`; `at` by `(η, i, s)`.
- **Context and view:** the data payload, then the owned endpoints in endpoint order, each with its
  incoming payload.

### 1.3 Stored encoding [I]

The Engine encodes the values it stores (data, payloads, views, declared contexts, realized steps,
`M0`, checkpoints) with its own encoder, a subset of CBOR (RFC 8949): definite-length arrays,
unsigned integers in shortest form, byte strings, text strings; no maps, tags or floats.
Structures are positional arrays in the canonical orders of §1.2, so encoding is deterministic by
construction. The encoder lives in `entelia-engine` (about two hundred lines, no dependency).

| Value | Encoding |
|---|---|
| payload | `[[msg, count], …]` |
| channel name | `[0, k]` / `[1, x, n, i]` |
| endpoint | `[chan, 0]` for `+`, `[chan, 1]` for `−` |
| identity | `[0, k]` / `[1, η, i, s]` |
| context, view | `[data, [[endpoint, incoming], …]]` |
| realized step | `[tag, fields…]`: tags `0 comp, 1 write, 2 read, 3 spawn, 4 dup, 5 xfer, 6 redc, 7 rede`, fields in the order of §1.1 |
| record | `[η, actor, [steps…], decl or null]` |
| state (`M0`) | `[[[cre, data]…], [[name, identity, + owner, + h, − owner, − h]…]]`, in key order |
| checkpoint | `[state, [[cre, decl]…]]`, the declared contexts in identity order (§9) |

This is the **Engine-values** encoding, one of four kept apart (`architecture.md` §3.13): it is
not the wire encoding (JSON, [`api.md`](api.md)), not the program-data encoding (the SDK's), and
not a backend's physical layout. A backend stores these bytes opaquely and never decodes them; its
keys are typed contract values, not these bytes. A format number in the Store's meta
(`format = 1`) guards it; the Engine refuses to open a store of another format.

**Why an own encoder.** Product independence does not exclude libraries; the reason is that the
structures are few and fixed and their canonical form must hold by construction (§6.1). The
encoder supports exactly the table above, nothing more. Its output is ordinary CBOR, so
`tests/vectors/engine/values.json` — produced by an independent CBOR library from the same
structures — checks it byte for byte, in both directions. *Alternatives:* a CBOR crate with a
canonical mode (acceptable if Phase 4 shows the own encoder is not simpler; the vectors bind either
way); JSON (not canonical without extra rules, larger).

---

## 2. What the Engine keeps

The logical data model and its operations are the Store contract's ([`store.md`](store.md) §2).
The Engine's view of it:

| Part | Content | Kind |
|---|---|---|
| meta | generation `η`, `next_right`, `next_seq`, journal length, `M0`, format; horizon `H`, base digest, `x_floor`, `input_floor` | `η`, `M0`: EM state [F]; `next_right` realizes `Issued` [I]; `H` realizes the forgotten points `F = {f < H}` (D13, D-R5) [F, policy I]; the rest physical |
| executors | per live executor: identity, data; `decl` (declared context or none), `executable`; offer metadata (Scheduler-owned key, `not_before`, policy state) and `touched`, `last_acquired` | data: EM state [F]; `decl`, `executable`: derived from the journal [F, E12.3]; offer fields: physical [I] |
| channels | per live channel: name, identity, and for each end its owner and `h` | EM state [F] |
| rights | per executor with a right: worker, `x`, `n`, view, `j`; lease expiry; the Worker credential it was acquired under (§18) | DEM state [F]; lease, credential: physical [I] |
| journal | records `H+1..|J|` (all of them while `H = 0`) | EM state [F]; records `≤ H` are not kept (§3.7, D-R6) |
| receipts | `(x, n) → (record index, generation)` | physical [I] |
| checkpoints | the resource state and `decl`s at a journal index; the one at `H` is the **base** | physical, derived [I]; the base is D-R6's base summary [F] |
| exposure, inbox, outbox | External API bookkeeping (§13) | physical [I] |
| Worker credentials | name, token digest, classes, added, disabled (§18) | access control, outside the logical state [I] |

**`Issued` [I].** Right identities are issued in order `0, 1, 2, …`; `next_right` is the next one.
Then `Issued = {0, …, next_right − 1}`, `x ∉ Issued ⇔ x ≥ next_right`. Reading `next_right`,
issuing `x` and writing `next_right + 1` happen in the acquire's own transaction, so an identity is
issued once or not at all. Restore keeps `next_right` (D6) and a restart reads it from the Store, so
no identity is reused. When `next_right` reaches `2^63 − 1` (the largest value every API binding
represents), acquire fails with `rights_exhausted` and issues nothing — never a wraparound. The same
rule holds for the physical counter `next_seq`. This is one admissible choice of fresh `x`; the formal concrete CEM run issues
rights in the same order, so its records compare literally.

**Materialized state [I].** The executor and channel tables hold `Replay(M0, J)` at all times
(E5); every transition updates them in the same transaction as the journal. `decl` and
`executable` are kept equal to their definitions over the journal (§6). Tests check both against a
replay (§14, [`verification.md`](verification.md)).

---

## 3. Transitions

Each transition is **one Store write transaction** (D7): all its reads, checks and writes happen in
it, and it either commits whole or changes nothing. The Store may run the transaction function
more than once (serialization retry, [`store.md`](store.md) §3); the functions below have no effect
outside the transaction, so a retry is invisible. After the transaction commits, the Engine calls
the Notifier (§15).

Premises are checked in the order given; the first that fails decides the error, and nothing is
written.

**Where each part is** (`crates/entelia-engine/src`). The kernel runs the cycle; only it opens
a write transaction. It calls the other modules, which are functions over that transaction, each
given the write trait of its duty ([`store.md`](store.md) §2.2).

| Module | What it decides | Writes |
|---|---|---|
| `kernel/dispatch`, `kernel/commit` | acquire (§3.1), commit (§3.2, §3.3) | all, through the others |
| `kernel/rights` | when a right ends, and that its executor is then offered: one function for release, revoke, expiry and a disabled credential (§3.4, §3.5) | logical, offers |
| `kernel/execution_state` | `Executable` (§6) | logical |
| `kernel/history` | restore, forget, outcome, replay (§3.6, §3.7, §5.4, §8) | all but credentials |
| `execution/` | legality, realization (§4, §5): what a commit means | logical |
| `scheduler/` | the order and the time of offers (§7) | offers |
| `workers/` | credentials (§18), leases (§3.5) | credentials, the lease's end |
| `external/` | exposures, inputs, outputs (§13) | its own |
| `maintenance/` | checkpoints (§9), `verify` (§11) | checkpoints |
| `inspection` | reads (§14) | nothing |

### 3.1 Acquire — `acquire(worker, executor?, lease_ms?)`

**D6 acquire [F]:** `Right(cre) = ⊥`; `Live(cre)`; `cre ∈ Executable_EM` (D12); `x ∉ Issued`. Effect:
`Right(cre) := (w, x, 0, Observe(k, a), |J|)`; `Issued += x`.

*Named* (`executor` given):

1. the executor is live — else `not_live`;
2. it holds no right — else `right_held`;
3. `executable` — else `not_executable`.

*Offered* (`executor` absent): first `clear_due_delays(now)` (physical: a `not_before` that has
passed is removed, which changes no listing), then select `cre` through the Scheduler (§7) inside
the same transaction.
No candidate → the result is `none` (the server long-polls, [`api.md`](api.md) §3.1). The
selected executor meets 1–3 by construction.

Then, for both:

4. If `next_right` is at its bound (§2): fail with `rights_exhausted`, writing nothing. Else
   `x := next_right`; `next_right := x + 1`, in this transaction.
5. `Λ := Observe(cre)`: the executor's data; every endpoint it owns (channel rows where it owns an
   end); for each owned `p`, `incoming(p) := h(p̄)` read from the same channel row. [F, D2]
6. `j := |J|`.
7. Write the right `(worker, x, 0, Λ, j)` with `lease_expires := now + lease_ms` if `lease_ms`
   is given (else no lease). [I, §3.5]
8. Offer metadata [I]: `last_acquired := now`, `touched := false`; Scheduler event `Acquired` (§7).

Result: `(cre, x, n = 0, Λ, observed_at = j)`.

### 3.2 Commit — `commit(executor, worker, x, n, steps, inputs)`

**D6 commit [F]:** premises 1 `Right(cre) = (w, x, n, Λ, j)`; 2 `a = Live(cre)`; 3
`LExec_n(Λ, ŵ, Λ')`; 4 `Realize(k, a, cre, j, ŵ, w, ρ)`. Effect: the EM commit, then the right
advances to `(w, x, n + 1, Λ'', j)` with `Upd^ρ(Λ', Λ'')`, or ends if `Λ' = ⊥`.

1. **Right.** The request's credential is enabled (§18). The executor has a right
   `(worker, x, n)` — else `stale_right`. Premise 2 follows: a right exists only for a live
   executor (a `term` ends it). [F]
2. **Expired lease [I].** If that right's lease has `lease_expires ≤ now`, the commit's
   transaction applies `expire(cre, x)`'s effect (§3.5) and nothing else, and the result is
   `stale_right`. The lease is never a premise of commit; it only decides that the right ends
   before the commit is considered.
3. **Empty commit.** If `steps = []`, §3.3 takes the place of 4–8.
4. **Legality.** `LExec_n` on the right's view, by the algorithm of §4. It reads nothing from the
   Store. Failure → `illegal_step` with the step index and the failed premise. A legal execution
   that reaches a view with a count above `2^64 − 1` → `limit_exceeded` (§4). [F, D3]
5. **Realization.** By the algorithm of §5 on the actual state, producing the realized steps, the
   new resource state, `ρ`, and the set of touched executors. A `write` to an end whose dual is
   outside the view, beyond `2^64 − 1` there → `limit_exceeded` (§4). A failed defensive check → `realization_failed`, an
   Engine defect, never a conflict (D-T at the DEM). [F, D5]
6. **Record.** Append record `|J| + 1 = (η, cre, realized steps, none)`. [F, E3]
7. **Right.** If the execution ends with `term`: delete the right. Else write
   `(worker, x, n + 1, Λ'', j)` with `Λ'' = Upd^ρ(Λ')` (§5.3). The lease is unchanged. [F]
8. **Executable** for the actor and the touched executors (§6.2). [F, E12.3]
9. **Inputs.** Mark each listed input that is pending for this executor as taken by
    `(|J| + 1, η)`; return the others in `inputs_ignored` (§13). [I]
10. **Offers.** The Scheduler is told of the children and the touched executors, in order (§7). [I]
11. **Receipt** `(x, n) → (|J| + 1, η)`. [I, `architecture.md` §3.8]

After the transaction: the answer, the notice (§15), and, if the journal has grown by the
checkpoint interval, the notice that a checkpoint is due (§9). No answer waits for a checkpoint.

Result: `(record index, generation, n + 1, Λ'')`, or `(record index, generation, ended)`, with
`inputs_ignored`.

The commit is **never** checked against `executable` (E12.3, D12), and there is no other premise:
a legal `LExec_n` under the held right is applied whatever others committed since `j` (D-T at the
DEM).

### 3.3 Empty commit — `steps = []`

**D6 empty commit [F]:** premises 1–2 above; record `(a, (), V)` with `V` the right's view restricted
to its endpoints (`Rep(Λ, V)`); the right becomes `(w, x, n + 1, Λ, j)`, view unchanged.

1. `decl := Λ` as a context (its data, its endpoints, their incoming payloads; §1.2). The stored
   view is already in actual names (§5.3), so no renaming applies. [F, D12]
2. Append record `(η, cre, [], decl)`.
3. Right `(worker, x, n + 1, Λ, j)`.
4. Executor: `decl := decl`; `executable := (ctx(cre) ≠ decl)` (§6). The actual context is not
   checked against anything else. [F]
5. Receipt `(x, n) → (|J| + 1, η)`.
6. Inputs listed with an empty commit are not marked; they are all returned in `inputs_ignored`:
   an empty execution takes nothing in. [I]

### 3.4 Release — `release(executor, worker, x, retry_after_ms?)`

**D6 release [F]:** premise `Right(cre) = (w, x, ·, ·, ·)`; effect `Right(cre) := ⊥`.

1. The executor has a right with worker `worker` and identity `x` — else `stale_right`.
2. Delete the right.
3. Offer metadata [I]: if `executable`, Scheduler event `Offerable { Released { retry_after_ms } }`
   (§7). `retry_after_ms` is a **hint** to the scheduling policy, not part of the transition: the
   release is D6 release with or without it; it never changes `Executable` (E-X2) and is never
   journaled. The default policy honours it up to a configured bound ([`scheduler.md`](scheduler.md) §4).

### 3.5 Revoke — `revoke(executor)`; lease expiry

**D6 revoke [F]:** no premise; `Right(cre) := ⊥`.

1. Delete the right if any. Revoking an executor without a right changes nothing and succeeds.
   With the guard `right = x` [I] (`revoke_if`), only a right of identity `x` is deleted; another
   is kept, so a repeated revoke never ends a newer right.
2. Offer metadata: if `executable`, Scheduler event `Offerable { Revoked }` (or `LeaseExpired`).

**Leases [I].** `expire(cre, x)` is a revoke guarded by the lease, in its own transaction: if the
executor's right still has identity `x` and `lease_expires ≤ now`, it is the revoke above (event
`LeaseExpired`); otherwise it changes nothing. So an expiry never ends a right issued after the
expired one was seen. `expire_leases()` lists `expired_rights(now)` and runs `expire(cre, x)` for
each; the server calls it every `lease.reaper_interval_ms` (the reaper). Commit, output and pending
inputs apply the same rule to the right they hold: in their own write transaction, an expired
right is ended (the revoke above, event `LeaseExpired`), nothing else is written, and the answer
is `stale_right`. Pending inputs read first; when the right looks expired, a write transaction
decides again. A refusal for expiry and the end of the right are therefore one transaction,
whatever the wall clock does. (A `stale_right` for another reason, such as a wrong `n`, leaves the
right as it is.) The lease is never a premise of commit. A commit and an expiry
of one right are ordered by their transactions — the commit is applied and the right then ends, or
the right ends and the commit is refused (D-2); never both, never part.

`heartbeat(worker, [(executor, x)…], lease_ms)` renews, in one transaction, each listed right that
is held by `worker` with identity `x` and whose lease has not expired; a listed unleased right is
reported held and stays unleased. The others are returned as ended; an expired one is ended in
the same transaction (the revoke above). Renewal is physical: it changes no DEM state.

**Unleased rights** (no `lease_ms`) are accepted only if the server allows them
(`lease.allow_unleased`, for tests and trusted setups). They have no automatic failure recovery:
only release, `term`, revoke or restore ends them (and the start rule of §11). That includes an
unleased right issued by an acquire whose answer was lost (`worker.md` §4.2a).

### 3.6 Restore — `restore(i)`

**D6 restore [F], E6, D13:** premises `i ≤ |J|` and `i` restorable, that is `i ≥ H` (§3.7). Effect: `k := (Replay(M0, J≤i), J≤i, η + 1)`; every
right ends (D-5); `Issued` is unchanged.

0. With `expected_generation`: the generation is that one — else `generation_changed`, with the
   current generation; nothing happened. A repeated guarded restore therefore applies at most once.
1. `i ≤ journal_length` — else `bad_prefix`; `i ≥ H` — else `beyond_retention {horizon}`: a
   forgotten point (D13), nothing happened.
2. **Rebuild** [F, E5]. Start from `checkpoint_at_or_before(i)` at index `c` (with `H > 0` there is
   always one, the base at `H`), or from `M0` with `c = 0`; apply records `c + 1 … i` with `apply` (§5.4). Track, per executor, its last record
   since its allocation, so that `decl` is that record's context if it is empty and none otherwise
   (none for an executor without a record). Result: executors with data and `decl`, channels with
   identities, owners and payloads.
3. **Previous order** [I]. Read the current `offer_key` of every executor that is live both before
   and after (step 7 uses it). This read precedes step 5.
4. `delete_all_rights()`. [F, D-5]
5. `replace_resources(executors, channels)`: each executor with its `decl` and
   `executable := decl = none ∨ enc(ctx) ≠ decl` (§6.1); offer fields empty (`touched := false`,
   no `last_acquired`, no `not_before`).
6. `truncate_records(i)`; `delete_checkpoints_after(i)`; meta `generation := η + 1`,
   `journal_length := i`; `next_right` and `next_seq` unchanged. [F, E6; D6 keeps `Issued`]
7. **Offers** [I]. Scheduler event `Offerable { Restored }` for every executable executor, in
   ascending order of its previous `offer_key` (step 3), then those without one by `cre`. Events
   take increasing `seq`, so a policy that orders by arrival keeps the earlier relative order.
8. **Unchanged** [I]: receipts (a removed record's receipt now answers `rolled_back`, §8), inputs
   and outputs (an input taken by a removed record stays `rolled_back`, §13), and exposures. An
   alias bound to an executor the restore removed stays bound, as for a terminated executor (§13):
   the executor is not live, so it is never offered, and its inputs wait until an operator unbinds
   the alias. A removed identity never becomes live again: new allocations carry generation
   `η + 1` (E-D3).

Result: `(generation = η + 1, journal_length = i)`. After the transaction the Engine notifies
(§15). The restore is one write transaction, ordered against every other transition (§10); its
duration is proportional to the records replayed since the checkpoint and the size of the state.
Replay reads the records in batches of `RECORD_BATCH` inside the transaction, so its memory is a
batch and the state, whatever the number of records (`verify` likewise, one checkpoint at a time).

### 3.7 Forget — `forget(before H')`: the horizon [F, D13, D-R5, D-R6; I]

**Formal.** D13 adds `forget(i)`, which removes `i` from the restorable points `R`; it changes no
EM state, right or issued identity (D-R1, an EM stutter). A restore requires a restorable point.
Which points are forgotten is not a model concern.

**Policy [I].** The Engine forgets only by moving a **horizon** `H` (D-R5): the forgotten points are
exactly `{f < H}`, `0 ≤ H ≤ |J|`, and `H` never decreases. `forget(before H')` with
`H < H' ≤ |J|` is the path of `forget(H)`, …, `forget(H' − 1)` (`horizon_advance`); with `H' ≤ H`
it changes nothing and succeeds; with `H' > |J|`, `bad_prefix`. So the current point `|J|` is never
forgotten, and the restorable points are `{H, …, |J|}` (`restorable_horizon`). A restore keeps the
horizon (`horizon_step`). D13's other forget sets are not offered: a subset of D13's transitions,
every run of which is a DEM run.

**The history meant [I].** `forget` names the generation in which `H'` was chosen
(`expected_generation`, required). At any other it is `generation_changed`, and nothing happened: a
restore since then makes the same index a point of another history, and the deletion is for good.
This is checked in the replay's read and again in the transaction that deletes.

**Representation [F, D-R6].** Under `H` the Engine keeps the base `Σ(M0, J≤H)` (a checkpoint at
`H`: executors with data, channels with identities, owners and payloads, the declarations; §9) and
the records `H+1..|J|`, beside the current state, `η`, the rights and `next_right`. The state at a
restorable point `i` is the replay of records `H+1..i` from the base (`horizon_saved`); records read
from `a > H` are the journal's (`horizon_records`). Records `≤ H` are not determined by the base
and cannot be served.

**Arrivals [F, D-R2 on views; I].** A held right's realization depends on its view and the
arrivals at the endpoints of its view (`realizationWalk_congr`), never on records before its
observation as such. The Engine never computes arrivals: a read's residual is obtained by
cancellation from the actual payload (§5, K2.1). So forgetting is independent of the rights:
**no horizon guard** (`H ≤` every right's `observed_at`) is required, and a right observed below
`H` commits after the forget exactly as before (D-R1, `representationOnViews_complete`). The
oracle, which computes `Arr` literally, keeps the full journal ([`verification.md`](verification.md) §4).

**The base is verified before anything is deleted** [I]. A read transaction first replays the
new base: from the current base, checked against its digest (or `M0` while `H = 0`), through every
record up to `H'`. Every checkpoint on the way, the one at `H'` included, must equal the replay at
its index. A digest that differs, a record that does not replay, or a checkpoint that differs is
`Corrupt`, and nothing is deleted. The replay holds no write lock: commits go on meanwhile.

**Transaction** (one write transaction, after the replay):

1. The generation is the expected one — else `generation_changed`. `H' ≤ |J|` — else
   `bad_prefix`; `H' ≤ H` — nothing to do, `Ok` with the current horizon.
2. `H` is still the one replayed from. Otherwise another forget came first, and the replay is done
   again from its base (up to 8 times, then `store_unavailable`, nothing changed). With step 1 the
   history is the one replayed: records `≤ H'` change only by a restore, which increments `η`, or
   by a forget.
3. The base at `H'`: the replayed one, written as the checkpoint at `H'`; or the checkpoint already
   there (written meanwhile), which must equal it (else `Corrupt`). Its digest (SHA-256 of its
   stored bytes) goes to meta.
4. `forget_records(H')`: records `≤ H'` deleted, with their stored steps and archived segments
   that lie wholly at or below `H'` (store.md §2.2). `delete_checkpoints_before(H')`.
5. **Receipts** [I]. `x_floor :=` the least `x` that is held or has a receipt above `H'`
   (`min_receipt_x_after`), or `next_right` if none, and never below the current `x_floor`; `delete_receipts_below(x_floor)`. Receipts of `x ≥ x_floor` stay.
6. **Inputs** [I]. `input_floor := last_input_id() + 1`; `delete_inputs_taken_through(H')`.
   Pending inputs, and inputs taken above `H'`, stay.
7. meta: `horizon := H'`, `base_digest`, `x_floor`, `input_floor`. `η`, `|J|`, `next_right`,
   rights, executors and channels unchanged (D-R1). No offer event: executability is unchanged.

Result: `(horizon, generation, journal_length)`. Segment files of deleted segment rows are
removed after the transaction by the store's collection, once no read transaction can still name
them (store-sqlite.md §4.3).

**The base is trusted only as its digest says.** `verify` (§11), `restore` and `state_at` start
from the base only after checking it against `base_digest`; a base that differs is `Corrupt` (for
`verify`, `verify_failed`), and nothing changes.

**Answers below the horizon.** A question whose answer needs a record `≤ H` answers
`beyond_retention {horizon}` (or the status `beyond_retention`), an answer the abstract machine
never gives, and which is never a sign that an effect did not happen:

| Operation | Below the horizon |
|---|---|
| `restore(i)`, `state_at(i)`, `i < H` | `beyond_retention {horizon}`; nothing changes |
| `journal(from)`, `from ≤ H`, `H > 0` | `beyond_retention {horizon}` |
| `outcome(x, n)` | §8 |
| `input_status(alias, id)` | §13 |

**Not reversible.** Forgetting deletes history permanently: before `H` a corruption is no longer
detectable (`verify` checks the base against its digest, §11), and only a backup taken before it
holds the forgotten records. Lossless archival stays the default: the Engine forgets only on an
explicit request (`entelia-server forget`, the admin API); no automatic policy is enabled.

---

## 4. Local legality — `LExec_n` [F, D3]

A pure function of the right's view `Λ`, its number `n` and the steps. It reads nothing else.

```
check(Λ, n, steps):
  closed0 := every p in Λ.O has p̄ in Λ.O          # the right's view, before any step
  V := copy of Λ   (data d, endpoint map O: endpoint → incoming payload)
  for t at position i = 1..m:
    if a previous step was term: fail(i, "term must be last")
    case t of
      comp(d'):            V.d := d'                                   # ℓ unrestricted (K2.2)
      write(p, d0, v):     require p ∈ O; require V.d = d0 + v
                           V.d := d0; if p̄ ∈ O: V.O[p̄] += v
      read(p, u, v):       require p ∈ O; require V.O[p] = u + v
                           V.O[p] := u; V.d := V.d + v
      spawn(v, e, σ):      require v ⊆ V.d; require e⁺ ∉ O and e⁻ ∉ O
                           V.O[e^σ] := 0                               # data unchanged (Rule 5.4)
      dup(q, f, σ):        require q ∈ O; require f⁺ ∉ O and f⁻ ∉ O
                           V.O[f^σ] := 0; if q̄ ∈ O: V.O[f^−σ] := 0
      xfer(p, q):          require p ∈ O; require q ∈ O
                           if q̄ ∉ O: remove p from O
      close(e):            require e⁺ ∈ O, e⁻ ∈ O, V.O[e⁺] = 0, V.O[e⁻] = 0
                           remove e⁺, e⁻ from O
      term:                require O = ∅; require n = 0 and closed0
                           V := ⊥
  return V   (Λ', or ⊥ after term)
```

- `d = d0 + v` is multiset equality of the sum; `v ⊆ d` is the multiset order. Both are linear in
  the payload sizes with the canonical form of §1.2.
- The view's `O` is a map keyed by endpoint; a removed endpoint's payload is dropped (D2: values
  outside `O` have no meaning).
- A name in a step is a local name. Fresh-name premises refer to the view reached so far, so a
  local name may be reused after its channel left the view (D5: it then denotes the new
  allocation).
- Error result: `(index i, premise)`, where premise is one of `endpoint_not_owned`,
  `data_mismatch`, `payload_mismatch`, `not_contained`, `name_in_use`, `close_nonempty`,
  `term_not_empty`, `term_not_first_commit`, `term_view_not_closed`, `step_after_term`.
- `check` requires at least one step (D3, `m ≥ 1`); a commit routes `[]` to the empty commit
  (§3.3), so the internal `empty_execution` never reaches the API.
- **Representation limit [I].** Counts are `u64`; D3's are unbounded. The check counts exactly,
  so a premise never fails because a sum is large, and every step is checked. A legal execution
  that reaches a view with a count above `2^64 − 1` is refused with
  `limit_exceeded {index, limit: count}`, where `index` is the first step after which a count is
  beyond the range. Nothing is applied. It is not a premise; an execution with any illegal step
  is `illegal_step`, wherever the count went beyond.

  On the actual state, realization (§5) can meet one more case: `write` through `p` when `p̄` is
  outside the view, so the view does not show `h(p)`. There `h(p) + v` beyond the range is
  `limit_exceeded` too. `h(p)` holds what the actor wrote through `p`, before the observation or
  earlier in this execution: only the owner of `p` writes there, and others' commits only read
  from it. So another executor's commit since the observation can remove such a refusal, never
  cause it. Every other sum of realization is fixed by the legal execution on the view (the
  actor's data, a read payload), so its overflow is a failed defensive check
  (`realization_failed`).

The SDK runs the same algorithm before sending ([`sdk.md`](sdk.md) §3); the Engine never trusts it.

---

## 5. Realization [F, D5; subtraction: `architecture.md` §3.1]

Runs only after §4 succeeded, inside the commit transaction. Inputs: the actor `a = cre`, the
right `(x, n)`, the generation `η`, the next record index `r = |J| + 1`, the steps, and the actual
state read through the Store.

### 5.1 Walk

```
ρ := identity on channel names                 # local name → actual name
touched := {}
defensive: Γ(a) = Λ.d                          # Rel clause 1
for t at position i = 1..m:
  case t of
    comp(d'):        emit comp(a, d');                       Γ(a) := d'
    write(p, d0, v): P := ρ(p)
                     defensive: owner(P) = a; Γ(a) = d0 + v
                     emit write(P, d0, v);                   Γ(a) := d0; h(P) += v
                     touched += owner(P̄)
    read(p, u, v):   P := ρ(p); Q := P̄                       # the payload read is h(P̄)
                     defensive: owner(P) = a; v ⊆ h(Q)       # Rel clause 3: h(Q) = (u + v) + α(p)
                     u' := h(Q) − v                          # = u + α(p), by cancellation (K2.1)
                     emit read(Q, u', v);                    h(Q) := u'; Γ(a) := Γ(a) + v
    spawn(v, e, σ):  e' := alloc(x, n, i); c := at(η, r, i)
                     emit spawn(a, c, v, e', σ)
                     create executor c with data v; create channel e' (identity at(η, r, i)),
                       owner(e'^σ) := a, owner(e'^−σ) := c, h := 0 on both
                     ρ(e) := e';  touched += c
    dup(q, f, σ):    Q := ρ(q); defensive: owner(Q) = a
                     f' := alloc(x, n, i); c := owner(Q̄)     # current owner, possibly a
                     emit dup(a, c, Q, f', σ)
                     create channel f' (identity at(η, r, i)), owner(f'^σ) := a,
                       owner(f'^−σ) := c, h := 0 on both
                     ρ(f) := f';  touched += c
    xfer(p, q):      P := ρ(p); Q := ρ(q); defensive: owner(P) = a, owner(Q) = a
                     c := owner(Q̄)
                     emit xfer(P, Q, c);                     owner(P) := c;  touched += c
    close(e):        E := ρ(e)
                     defensive: owner(E⁺) = owner(E⁻) = a; h(E⁺) = h(E⁻) = 0   # Rel clause 4
                     emit redc(E);                           delete channel E
    term:            defensive: a owns no endpoint           # TermCond, from D-I
                     emit rede(a);                           delete executor a
```

- **Read residual by subtraction.** D5 sets the realized residual to `u + α(p)`, with `α` the
  recorded arrivals. In the free monoid of K2.1, `h(Q) = (u + v) + α(p)` (Rel clause 3) gives
  `h(Q) − v = u + α(p)` exactly. So `Arr` and `α` are never computed, and the observation position
  `j` is not read by any step (`architecture.md` §3.1). The oracle computes `u + α(p)` literally,
  and the differential tests compare the two (§14).
- **Targets.** `dup` and `xfer` go to the *current* owner of the dual, possibly `a` itself (Rules
  5.5, 5.6 with option 3 of D12). The view update (§5.3) follows the view, not the target.
- **Names.** The allocation at step `i` is `alloc(x, n, i)` whatever local name the Worker used
  (K3.1); it is fresh because `x` is never reissued and `(x, n)` is applied at most once (D-3).
  Under canonical names (K3.2) `ρ` is the identity on the allocated names.
- **Defensive checks** restate what D-4, D-I and the premises guarantee for every reachable state.
  A failure means an Engine or Store defect: the transaction is aborted, the error
  `realization_failed` is returned and logged with the right, the step and the check. They cost
  only lookups already needed by the walk.

### 5.2 Touched executors

`touched` collects every executor whose context the commit may change besides the actor: owners
of endpoints written toward, targets of `dup` and `xfer`, and children. By E-E1/E-C (E12.3,
"Others' executions") no other executor's context changes: a read changes only the actor's
incoming payload; a transfer away from `a` does not change the context of the owner of the dual.
§6.2 uses it.

### 5.3 The updated view `Upd^ρ` [F, D5, D-V2]

`Λ''` is the **local** result `Λ'` of §4 with every endpoint renamed by `ρ` (its channel name
mapped, sign kept) and the same payloads. Nothing is read from the actual state: no arrival and no
hidden endpoint enters it. `ρ` is injective on the channels of `O^{Λ'}` (D5), so the renaming is
well defined. The stored view, and every view the Engine returns, is therefore in actual names.

### 5.4 Replay

`apply(state, actor, realized step)` performs the state changes of the walk above for a recorded
step of the record's actor, with names and targets taken from the record. Its defensive checks are
the premises of the step's Foundation rule (ownership by the actor, the consumed data and payloads,
fresh allocated names, no owned endpoint at `term`); a failed check changes nothing. Restore
(§3.6), checkpoints (§9) and `verify` (§11) use it, so a journal that is not a legal history fails
to replay instead of producing a wrong state; the walk of §5.1 uses the same state changes, so
realization and replay cannot diverge. A walk that fails part-way leaves the state partly changed:
the commit's transaction is aborted, so a refused commit has no effect.

---

## 6. Executable [F, E12.3; maintenance: I]

`Executable_EM(k) = { a live | decl(a) = ⊥ ∨ ctx(a) ≠ decl(a) }`, where `decl(a)` is the context
in `a`'s last record since its allocation if that record is empty, and `⊥` otherwise.
`Executable_DEM = Executable_EM ∖ {executors with a right}` (D12).

### 6.1 Representation

Each executor row keeps `decl` (encoded context or none) and `executable` (a boolean). Invariant,
checked by tests after every transition: `executable(a) ⇔ decl(a) = none ∨ enc(ctx(a)) ≠ decl(a)`,
and `decl(a)` equals its definition over the journal.

`ctx(a)` is computed from `a`'s data and the channel rows where `a` owns an end, in the canonical
form of §1.2. Contexts compare by encoded bytes (no digest, no hash equality), and the comparison is
exact:

`V₁ = V₂ (equal contexts, E12.3; D2's ~ on views)  ⇔  enc(V₁) = enc(V₂)`

- *⇐*: the encoding is injective — definite-length CBOR arrays of fixed shape, each field
  self-delimiting, so the bytes determine the structure and every field.
- *⇒*: equal contexts have one canonical form — a payload is a multiset, normalized to distinct
  messages in byte order with summed positive counts, whatever order or repetition it was built
  with; the endpoint set is listed in endpoint order whatever order the store returns rows in; an
  owned endpoint with an empty incoming payload is listed with `[]`, never omitted.

Tests: property tests build equal contexts in random orders and with split counts and check equal
bytes; build contexts that differ in one message, one count, one endpoint or one sign and check
different bytes. Channel names are never reused in a CEM run (K3.1), so comparing by
names is comparing the same channels.

### 6.2 Maintenance per transition

| Transition | Update | Formal |
|---|---|---|
| non-empty commit by `a` | `a` (if live): `decl := none`, `executable := true`; children: `decl := none`, `executable := true`; every other touched `b` with `decl(b) ≠ none`: `executable := ctx(b) ≠ decl(b)` | E-X1 |
| empty commit by `a` | `decl(a) := Λ`; `executable(a) := ctx(a) ≠ Λ` | E-X1 |
| acquire, release, revoke, lease expiry | none | E-X2 |
| restore | recomputed for every live executor from the replayed journal | E12.3 |

Only touched executors are recomputed: no other context changes (§5.2). An untouched executor's
`executable` stays correct because neither its context nor its last record changed. A touched
executor with `decl = none` stays executable with no computation.

**Cost.** One context encoding per touched executor that has declared `[]`, proportional to its
number of endpoints and their payload sizes; nothing for the others.

**Executable is a premise of acquire only.** Commit never reads it (§3.2).

---

## 7. Offers and the Scheduler [I, [`scheduler.md`](scheduler.md)]

The Engine owns the mechanism, a **Scheduler** owns the policy.

- **Engine (fixed):** which executors are candidates (`Executable_DEM`), the acquire transition
  and its premises, and keeping the Scheduler's metadata in the same transaction as the event that
  caused it.
- **Scheduler (replaceable, configured):** the order of candidates (a sort key), delays
  (`not_before`), its own opaque state, and the choice among a short page of candidates.

Events the Engine reports to the Scheduler, inside the transition's transaction:

| Transition | Event |
|---|---|
| commit (§3.2) | children: `Offerable { Created }`; touched executors that became executable: `Offerable { BecameExecutable }`; every touched executor: `Touched` (and `touched := true`) |
| empty commit (§3.3) | none (the executor holds a right) |
| acquire (§3.1) | `Acquired` |
| release, revoke, lease expiry (§3.4, §3.5) | `Offerable { Released { hint } \| Revoked \| LeaseExpired }` if executable |
| restore (§3.6) | `Offerable { Restored }` for every executable executor |
| `submit_input` (§13) | `InputPending` |
| `set_exposure`, `claim_exposure` (§13); opening a store (§11) | `Exposure` for each executor that is or is no longer exposed; on opening, for each exposed executor acquired before |

With each event the Scheduler is given the facts about the executor after it: exposed, pending
inputs, touched, last acquired. An event whose metadata come out unchanged writes none.

An offered acquire lists at most `page_size` candidates with `Store::offer_candidates(now,
page_size)` (executable, no right, `not_before` passed, ascending key) and acquires the one the
Scheduler selects, with every premise of §3.1 checked again. Any Scheduler yields valid states;
fairness is the policy's property (the default `fair`: [`scheduler.md`](scheduler.md) §5).
Scheduler metadata is physical: no premise and no definition of the model reads it, and it is
never journaled.

### 7.1 Offer classes (type-aware acquire)

An offered acquire may name **classes**: only executors whose offer class is one of them are
listed (`Store::offer_candidates(now, page_size, classes)`); a named acquire ignores them. A
Worker uses this to be offered only executors whose program types it hosts (api.md §3.1).

- An executor's class is derived from its data by a **classifier** chosen by configuration
  (`architecture.md` §6), like the Scheduler. The Engine knows no program encoding
  (`architecture.md` §3.7); the classifier does. The server's `typed-state` classifier reads the
  program type from the SDK's typed state `{"type": τ, "state": s}` (its encoded prefix only);
  `none` gives no classes.
- The class is computed whenever the executor's data is written (creation, commit, spawn,
  restore). It is physical offer metadata, like the Scheduler's: it narrows which candidates a
  filtered acquire lists and nothing else. It never changes `Executable`, no premise reads it, and
  it is not journaled.
- The store records which classifier computed its classes (`Meta.classifier`); when the Engine
  opens a store classified by another one (`init` classifies with `none`; an upgraded store has no classifier yet), it
  reclassifies every executor in one transaction before serving.
- Classes are a scheduling hint. A Worker that names a class is not thereby allowed to run its
  executors; which executors a credential may run is a separate matter
  (`docs/plans/platform-design.md` §8).
- Waiting acquires share the offer notices (§15): a filtered waiter that takes a notice and finds
  nothing waits again, so a waiter of another class may see a new executor only at its next
  re-check (`acquire.recheck_ms`).

---

## 8. Journal, identities, receipts

**Records [F, E3].** One record per commit, empty included, appended at index `|J| + 1`
(1-based). Indices count empty records (E-SP 4). A record stores `(η, actor, realized steps,
decl)`.

**Identities [F, E4].** A spawn at step `s` of record `r` gives the child `at(η, r, s)` and the
channel `alloc(x, n, s)` the identity `at(η, r, s)`; a `dup` gives its channel the identity
`at(η, r, s)`. `M0`'s executors and channels are `gen(k)`. Steps are numbered from 1 (K3.1, Lean
`CEM/ChannelNames.lean`).

**Receipts [I, `architecture.md` §3.8].** Every commit, empty or not, writes `(x, n) → (r, η)` in
its own transaction. Receipts are never changed, by restore or otherwise, and deleted only by a
forget, for rights below `x_floor` (§3.7).

`outcome(x, n)` in **one read transaction**:

1. a receipt `(r, g)` exists:
   - `r > H` and the journal has a record at `r` with generation `g` → `applied (r, g)`;
   - `r > H` otherwise → `rolled_back (r, g)`: a restore removed it;
   - `r ≤ H` and a right `x` is held → `applied (r, g)`: a restore ends every right, so no restore
     came after the right's acquire, and each of its commits is still in the journal;
   - `r ≤ H` otherwise → `beyond_retention`.
2. no receipt and `x < x_floor` → `beyond_retention` (its receipts were reclaimed, §3.7);
3. no receipt otherwise: `not_applied`, with `possible :=` a right with identity `x` is held with
   number `≤ n`.

A record at index `r` with generation `g` exists after a restore only if `r ≤` the restore's prefix,
and records keep their generation, so the test is exact above `H`. A forget deletes no receipt of
`x ≥ x_floor`, and every right with a commit above `H` or still held has `x ≥ x_floor`, so
`not_applied` is still exact: `beyond_retention` replaces only answers that need deleted records.
A client treats `beyond_retention` as "known once, no longer answerable", never as "not applied":
it does not resend the commit as new; it ends the activation (the SDK, `worker.md`). `not_applied` with `possible = false` is
final: either `x` is not held, and it is never held again (D-2: never reissued), or it is held at a
number above `n`, which it reached only by applying `(x, n)` — impossible without a receipt. The
read sees every transaction acknowledged before it (Store guarantee 2), so no receipt can be missed.

---

## 9. Checkpoints [I]

A checkpoint at index `c` holds `Replay(M0, J≤c)`: executors with data, channels with identities,
owners and payloads, and each executor's `decl`. It is derived data, valid while records `1..c`
are retained. Since a restore keeps the prefix it restores to, a checkpoint at `c ≤ i` survives
`restore(i)`; checkpoints after `i` are dropped (§3.6).

`checkpoint()` writes one of the materialized state at the current journal length (none at length
0, where `M0` serves, and none where one exists). It reads the state in a read transaction, encodes
it outside any transaction, and installs it in a short write transaction only if the generation is
the one it read and the journal still reaches that index; otherwise (a restore came between) it
writes nothing, which is not a failure.

One is due when `|J|` has grown by `checkpoint_interval_records` (`EngineConfig`, §16; default
10 000, from the Phase 5 measurements) records since the last checkpoint; `0` means never, and
restore and `verify` replay from `M0`. **A commit only reports it:** it reads the last
checkpoint's index in its transaction and, if one is due, sends the notice `CheckpointDue` after
its answer is decided. `checkpoint_if_due()` writes it, for any number of notices once. In the
server one task calls it, at start and at each notice, so no request waits for a checkpoint and
none runs twice at a time; several Engines may each try, and the second finds it written.

A checkpoint that fails for want of the store (`store_unavailable`, `outcome_unknown`) stays due:
`checkpoint_failures()` counts the failures since the last checkpoint written, the server logs each
with that count and tries again after a second. `Corrupt` stops the Engine
([`store.md`](store.md) §3): the server stops serving. The commits that made the checkpoint due
are applied and answered whatever happens to it. The Engine keeps no stop flag of its own; stopping on `Corrupt` is its caller's duty
(the server stops serving, §17).

**Integrity (E-02).** A checkpoint is stored as `[c, content, sha256(c ‖ content)]`, `content` the
encoded state and `decl`s. Every reader (restore, `state_at`, `verify`, forget) passes the index of
the row it read: a checkpoint whose bytes are damaged, or that sits at another index than the one
it was written for, is `Corrupt`, and the operation changes nothing; it is never installed. A
checkpoint that is well-formed and wrong (a defect computed a wrong state) is found by `verify`,
which compares every checkpoint with the replay. The base at the horizon is checked as well against
`base_digest` (§3.7). A store written before this format is upgraded when opened (store-sqlite.md
§4.1): its base is checked against its digest and sealed, and its other checkpoints are dropped.

**The base.** With `H > 0` the checkpoint at `H` is the base (§3.7): it is never deleted while
`H` stays, and checkpoints below it are deleted by the forget. A restore to `i ≥ H` keeps it.

Restore starts from `checkpoint_at_or_before(i)` (§3.6). `verify` replays from `M0` (from the base
when `H > 0`, after checking it against `base_digest`) and
compares every retained checkpoint with the replay at its index; a checkpoint beyond the journal
is a failure. A checkpoint is encoded `[state, [[cre, decl]…]]`: `state` as `M0`'s, then the
declared context of each live executor that has one, in identity order (§1.3).

---

## 10. Concurrency [I]

- **Unit of isolation.** Every transition is one serializable Store transaction (§3). The Engine
  relies on nothing else: no in-process lock, no single-writer assumption, no in-memory state
  shared between calls. Two concurrent acquires never obtain the same executor; a commit and a
  revoke of the same right are ordered; a restore is ordered against every transition.
- **Serialization retries** are the Store's: the transaction function may run several times
  ([`store.md`](store.md) §3). The functions read the Clock once at the start of each run.
- **Workers compute concurrently**; only their transitions are serialized, and a commit is never
  rejected because of others' commits (D-T at the DEM, up to the limits listed in §17). The DEM's concurrency lies between
  commits, never inside one (D6).
- **Legality before the transaction.** `check(view, n, steps)` (§3.3, LExec) depends only on the
  right's view, its number and the steps. A commit reads the right and checks first, outside the
  write transaction; the transaction uses that result only if the right it holds has the same
  `x`, `n` and view, after the same premises in the same order (held, number, lease), and checks
  again otherwise. The answer is the one a check inside would give; the serialized section keeps
  only the realization, which reads the actual state.
- **Notifications** are sent after commit, outside the transaction (§15).
- **Several Engines, one logical CEM** [F, CEM K4; I; O]. Any number of Engine instances, in one
  process or several (several `entelia-server` processes over one store), realize one CEM: the
  Store's serializable transactions are the only order, and no Engine keeps semantic state in
  memory (only waiters, counters and its configuration). Therefore, with no further mechanism:
  - one history: every record is appended by one transaction, at `|J| + 1` read in it;
  - exclusive rights and fresh identities: `RightHeld` and `next_right`/`next_spawn` are read and
    written in the acquiring transaction, whichever Engine runs it;
  - at most one application per `(x, n)`: the receipt and the right's number are in the commit's
    transaction; a commit sent to one Engine and retried at another finds the receipt;
  - durability is the Store's; a commit's answer comes after its transaction commits, and an
    indeterminate one is decided before a later transaction of any Engine, a read included
    (store-sqlite.md §3.2);
  - restore, revoke and forget by any Engine fence every other: a later transaction of any Engine
    reads the new generation, the ended rights and the horizon (a stale Worker is refused
    `stale_right`; an Engine has no state to become stale);
  - replacing a Worker or an Engine: a Worker's right is held in the Store, not by the Engine it
    talked to, so it continues through any Engine; an Engine that stops loses only its long-poll
    waiters.
  Notices reach only the waiters of the Engine that committed; the others find the change at their
  next re-check (`acquire.recheck_ms`, §15). Background work (lease reaper, checkpoints,
  archiving, collection) runs in every Engine and is idempotent: each is a transaction that
  re-reads what it acts on. [O] With several servers, unleased rights should stay disallowed
  (`lease.allow_unleased = false`, the default) or kept at start (`unleased_on_start = "keep"`):
  otherwise a server that starts revokes the unleased rights Workers hold through the others.
  **Safety, not write scalability**: one shared serializing Store bounds the transition rate
  whatever the number of Engines; more Engines add availability of the HTTP front and spread
  request handling, not commit throughput. Checked by the concurrent workload through three servers
  over one store, against the history checker (`sdk/python/tests/test_concurrent.py`), and by
  Engines in one process (`entelia-store-sqlite/tests/engines.rs`), and, for an indeterminate
  commit read by another instance or process and a segment collected under another's read, by
  `entelia-sqlite-faults/tests/instances.rs` and `entelia-store-sqlite/tests/forget.rs`.

---

## 11. Restart, recovery and verification [F, D7; I]

- **Open.** `Engine::open` checks the format and that `M0` is present. Nothing else is rebuilt:
  the materialized state, `decl`/`executable`, rights and offer fields are durable. The offer
  classes are computed again under another classifier (§7.1), and the Scheduler is told of the
  exposed executors that were acquired before, for another policy or interval (§7).
- **Rights survive a restart** (D7: a Worker that fails keeps its right until released or
  revoked). [I] *Leased* rights keep their absolute expiry; those that expired while the Engine
  was down are revoked by the first reaper pass; there is no grace period. *Unleased* rights are,
  by default, revoked at start, one revoke transaction each, before the server accepts requests
  (`lease.unleased_on_start = "revoke"`); with `"keep"` they stay held until released, ended or
  revoked by an operator. Either way the change is a D6 revoke.
- **Long-poll waits** are in the server's memory; a restart ends them, and Workers retry.
- **Store outcomes** ([`store.md`](store.md) §3) are kept apart. *Committed*: the result is
  returned. *Aborted* (a premise failed, or the store did not commit): nothing happened; the error
  is returned (`store_unavailable` when the store failed), and the caller may retry. *Indeterminate*:
  the Engine does **not** retry; it returns `outcome_unknown`. A Worker then settles a commit with
  `outcome` (§8) before anything else, never by resubmitting blindly; an acquired right it never
  learned of is found with `rights_of(worker)`, once its other acquires have returned, and released
  (or, if leased, expires); an indeterminate release or heartbeat is simply repeated (both
  are safe to repeat: a second release is `stale_right`).
- **`verify()`** replays the journal from `M0`, or with `H > 0` from the base after checking its
  digest (never from another checkpoint: it checks them, §9), and compares the result, `decl` and `executable` with the materialized state. Used by tests and by the server command
  `entelia-server verify`.

---

## 12. Initial configuration [F, K5, E3]

`init(M0)` creates a store with `k0 = (M0, [], 0)`, no right, `next_right = 0`, and writes `M0`
for replay. `M0` is validated:

1. executors `gen(k)` with distinct `k`, each with a data payload;
2. channels `init(k)` with distinct `k`, each end with an owner among the executors and a payload
   (initial payloads are not restricted, K5);
3. Foundation validity (`Valid4`): every end owned by exactly one live executor, both ends present.

Types are not checked: whether executors are typed with initial states (K5 item 1) is a
hypothesis of the guarantees that name them, not an Engine condition. Every `M0` executor starts
executable (no record). [I] `init` reports `Offerable { Created }` for each `M0` executor in
ascending `cre` order, so every executable executor has an offer key from the start.

---

## 13. External boundary bookkeeping [I, `architecture.md` §3.9; K4]

Physical metadata, kept in the Store so that its changes are atomic with transitions. No
transition premise reads it, and no definition of the model refers to it.

| Operation | Effect |
|---|---|
| `set_exposure(alias, cre?)` | bind or unbind an alias; one alias per executor |
| `submit_input(alias, bytes, γ?)` | new input id, `pending` for the exposed executor; notify (§15). With `γ` the input is *fenced* to generation `γ`: if `γ ≠ η` in the same write transaction, `generation_changed {η}` and nothing is stored |
| `pending_inputs(cre, worker, x)` | the pending inputs, oldest first, except those fenced to a generation other than `η`; requires the right `(worker, x)` held (read transaction) |
| commit with `inputs` | marks pending ids as taken by the new record `(r, η)`; others — taken already, another executor's, or fenced to a generation other than `η` — in `inputs_ignored` (§3.2 step 9) |
| `input_status(alias, id)` | `pending`; `fenced (γ)` if pending and fenced to `γ ≠ η`; `committed (r, g)` if the journal holds `(r, g)`; `rolled_back (r, g)` otherwise — the receipt rule of §8; `beyond_retention` if `r ≤ H`, or if the input was reclaimed by a forget (`id < input_floor`, no row) |
| `post_output(cre, worker, x, key, bytes)` | one write transaction: checks the right `(worker, x)` held and records the output, keeping the first per `(cre, key)` |
| `outputs(alias, after, limit)` | outputs of the exposed executor in posting order |
| `ack_outputs(alias, through)` | the reader acknowledges every output of the exposed executor with `seq ≤ through`: their bodies are deleted and they are listed no more; their keys stay, so a repeated post of an acknowledged key is still not stored. Returns the number newly acknowledged |

`post_output` is an interface contract of the outbox only: it says which outputs the outbox
keeps and that a Worker without the right cannot add one. It is not a guarantee about external
effects in general: a Worker may call other systems directly, the Engine cannot control those
calls, and neither revoke nor restore undoes any effect (K4, D7).

**Reclamation.** Output bodies are kept until their reader acknowledges them (the key, a few
bytes, stays for deduplication); nothing else deletes them, restore and forget included. Inputs taken by records at or below the horizon are deleted by
the forget (§3.7); pending inputs are never deleted. Receipts below `x_floor` likewise (§8).

**Fenced inputs** (E-09). A client that acts on what it read at generation `γ` submits fenced to
`γ`: a restore between its read and its submit refuses the submit, and a restore after the submit
leaves the input `fenced`: never offered, never taken, by any Worker, in any later generation
(generations only increase). Whether a pre-restore Worker already acted on it outside the system
is not answered here: the input's status says only that no commit in the current history took it.
An unfenced input behaves as before. Fenced-out inputs are kept, like other pending inputs, until
reclaimed (F.6).

An input whose commit a restore removed stays `rolled_back`; it is not pending again (policy,
`architecture.md` §3.9). A terminated executor's alias stays bound and its inputs stay pending
until an operator unbinds it; if a restore revives the executor, those inputs are pending for it
again. A lease ends the right for `pending_inputs` and `post_output` as for commit (§3.5).

---

## 14. Logical snapshot [I]

The common representation in which the Engine, the oracle and the formal-run vectors are compared
([`verification.md`](verification.md)). JSON, canonical orders of §1.2:

```
{ "generation": η,
  "journal": [ {"index": r, "generation": g, "actor": cre, "steps": [realized…], "decl": context|null} … ],
  "executors": { cre: {"data": payload} … },
  "channels":  { name: {"ref": identity, "+": {"owner": cre, "h": payload},
                                          "-": {"owner": cre, "h": payload}} … },
  "rights":    { cre: {"worker": w, "right": x, "n": n, "view": view, "observed_at": j} … },
  "issued":    next_right,
  "executable": [cre, …],
  "horizon":   H }
```

The journal holds the kept records `H+1..|J|`.

Physical metadata (leases, offer fields, receipts, inbox, outbox, checkpoints) is not in it.
`issued` stands for `{0, …, issued − 1}`; the oracle keeps the set and is compared on that form.

Two more reads serve the admin listings ([`api.md`](api.md) §5), each in one read transaction and
writing nothing:

- **The state after a prefix** (`state_at(i)`, `H ≤ i ≤ |J|`, else `BadPrefix` above and
  `BeyondRetention` below): the `executors`
  and `channels` above for `Replay(M0, J≤i)` (E5), replayed as restore does (§3.6 step 2, from the
  latest checkpoint at or before `i`, §9), with the current generation and journal length. It
  carries no `rights`, `issued` or `executable`: rights and `Issued` are not in the journal, so a
  past prefix does not determine them. At `i = |J|` it equals the current snapshot's executors and
  channels; at `i = 0` those of `M0`.
- **The exposures** (`exposures()`): every alias and the executor it names, ascending by alias,
  with the generation (§13).

---

## 15. Contracts the Engine defines besides the Store

```rust
pub trait Clock: Send + Sync {
    /// Milliseconds since the Unix epoch. Used for leases, not_before and idle offers only.
    fn now_ms(&self) -> u64;
}

pub enum Notice { Offerable, InputPending { executor: Cre }, CheckpointDue }

pub trait Notifier: Send + Sync {
    /// Called after a transaction committed, never inside one (a transaction function may run
    /// more than once). Must not block and may drop notices.
    fn notify(&self, notice: Notice);
}
```

`Offerable` is sent after any transition that may have added to `Executable_DEM` (release,
revoke, commit, restore, input submission for an exposed executor). **A lost notice never loses an
execution opportunity:** opportunities are durable state (`executable`, rights, offer metadata),
not notices; a waiting acquire re-runs the offer query every `acquire.recheck_ms` whether or not a
notice arrived, so a lost notice costs at most that delay. `CheckpointDue` (§9) is sent by every commit until the
checkpoint is written, so a lost one is followed by another. The system clock and the
server's waiters implement them in production; tests use a manual clock and a recording notifier.
Time affects only physical decisions (leases, `not_before`, idle offers); no semantic result
depends on it.

---

## 16. Rust interface (shape)

```rust
pub struct Engine<S: Store, C: Clock, N: Notifier, P: Scheduler> { /* store, clock, notifier, scheduler, config */ }

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    // init reports the Created events of §12 to the Scheduler, at the clock's time
    pub fn init(store: &S, scheduler: &P, clock: &C, m0: &InitialConfig) -> Result<(), EngineError>;
    pub fn open(store: S, clock: C, notifier: N, scheduler: P) -> Result<Self, EngineError>;
    pub fn open_with(store: S, clock: C, notifier: N, scheduler: P, config: EngineConfig)
        -> Result<Self, EngineError>;   // EngineConfig { checkpoint_interval_records } (§9)

    // DEM transitions (§3)
    pub fn acquire(&self, r: AcquireRequest) -> Result<Option<Activation>, EngineError>;
    pub fn commit(&self, r: CommitRequest) -> Result<CommitResult, EngineError>;
    pub fn release(&self, r: ReleaseRequest) -> Result<(), EngineError>;
    pub fn revoke(&self, executor: &Cre) -> Result<bool, EngineError>;   // whether a right ended
    pub fn restore(&self, prefix: u64) -> Result<RestoreResult, EngineError>;
    pub fn restore_if(&self, prefix: u64, expected_generation: Option<u64>) -> Result<RestoreResult, EngineError>;
    pub fn forget(&self, before: u64, expected_generation: u64) -> Result<ForgetResult, EngineError>;

    // physical (§3.5, §8, §9, §13)
    pub fn heartbeat(&self, r: HeartbeatRequest) -> Result<HeartbeatResult, EngineError>;
    pub fn rights_of(&self, worker: &str) -> Result<Vec<RightSummary>, EngineError>; // read; recovery
    pub fn expire_leases(&self) -> Result<Vec<Cre>, EngineError>;
    pub fn outcome(&self, x: u64, n: u64) -> Result<Outcome, EngineError>;
    pub fn checkpoint(&self) -> Result<(), EngineError>;
    pub fn checkpoint_if_due(&self) -> Result<(), EngineError>;   // what CheckpointDue asks for
    pub fn checkpoint_failures(&self) -> u64;
    pub fn set_exposure(&self, alias: &str, executor: Option<&Cre>) -> Result<(), EngineError>;
    pub fn submit_input(&self, alias: &str, input: &[u8]) -> Result<InputId, EngineError>;
    pub fn pending_inputs(&self, r: RightRef) -> Result<Vec<Input>, EngineError>;
    pub fn input_status(&self, alias: &str, id: InputId) -> Result<InputStatus, EngineError>;
    pub fn post_output(&self, r: OutputRequest) -> Result<bool, EngineError>; // stored
    pub fn outputs(&self, alias: &str, after: u64, limit: u32) -> Result<Vec<Output>, EngineError>;

    // Worker credentials (§18): each Worker operation above also as `*_as(credential, …)`
    // (acquire_as, commit_as, release_as, heartbeat_as, pending_inputs_as, post_output_as,
    // rights_of_as, outcome_as); the plain form is the unrestricted token's (`None`)
    pub fn add_credential(&self, name: &str, token_sha256: &[u8], classes: Option<&[String]>)
        -> Result<CredentialAdded, EngineError>;
    pub fn disable_credential(&self, name: &str) -> Result<CredentialDisabled, EngineError>;
    pub fn disable_all_credentials(&self) -> Result<CredentialsDisabled, EngineError>;
    pub fn credentials(&self) -> Result<Vec<Credential>, EngineError>;
    pub fn credential_for_token(&self, token_sha256: &[u8]) -> Result<Option<CredentialRow>, EngineError>;

    // inspection (read transactions; never an observation for programs, D-O)
    pub fn snapshot(&self) -> Result<LogicalSnapshot, EngineError>;
    pub fn inspect(&self) -> Result<Inspection, EngineError>;        // the state without the journal, leases
    pub fn position(&self) -> Result<(u64, u64), EngineError>;       // (generation, journal length)
    pub fn journal(&self, from: u64, limit: u32) -> Result<Vec<(u64, Record)>, EngineError>;
    pub fn journal_page(&self, from: u64, limit: u32) -> Result<JournalPage, EngineError>; // with position
    pub fn executable(&self) -> Result<Vec<Cre>, EngineError>;
    pub fn verify(&self) -> Result<(), EngineError>;
}
```

(Shape updated in implementation, increment 5: `init` takes the Scheduler and the Clock; the
policy's parameters live in the Scheduler value. Increment 8: `open_with` takes the Engine's own
parameters, `EngineConfig`; `open` uses its defaults. Increment 10: `inspect`, `position` and
`journal_page` for the admin listings, each one read transaction whose cost does not grow with the
journal except for the requested records.) All methods are synchronous;
the server runs them on a blocking thread pool. The request and result
types are plain data with the logical values of §1.1.

---

## 17. Errors

Every error has one class; a caller acts on the class (`ErrorClass` in the code, exhaustive):

| Class | Meaning | Effect |
|---|---|---|
| refused | a premise of the formal transition fails | nothing happened |
| invalid right | the right named is not held (any more) | nothing happened, except that a right refused for its expired lease is ended in the same transaction (§3.5) |
| representation limit | a legal step whose result the representation cannot hold | nothing happened |
| resource exhausted | a finite resource of the implementation is used up | nothing happened |
| unavailable | the Store did not commit | nothing happened; retry |
| uncertain | the Store's commit is indeterminate | settle before anything else |
| defect | an Engine or Store defect was detected | the server stops (`Corrupt`); see the row |

| Error | Class | Raised by | Meaning | Formal |
|---|---|---|---|---|
| `not_live` | refused | named acquire, exposure | no live executor with that identity | D6 acquire |
| `right_held` | refused | named acquire | the executor holds a right | D6 acquire |
| `not_executable` | refused | named acquire | not in `Executable_EM` | D12 |
| `stale_right` | invalid right | commit, release, pending inputs, output | no right `(worker, x[, n])` for the executor; or its lease has expired, and the right is then expired (§3.5): commit, pending inputs and output end it in their own transaction and write nothing else | D6, D-2 |
| `illegal_step {index, premise}` | refused | commit | not an `LExec_n` on the right's view | D3 |
| `limit_exceeded {index, limit}` | representation limit | commit | a legal execution whose step `index` would make a count exceed `2^64 − 1` (`limit: count`, §4) | none: D3 counts are unbounded |
| `bad_prefix` | refused | restore, forget, state at a prefix | `i > |J|` | E6 |
| `beyond_retention` | refused | restore, state at a prefix, journal reads | the point or record is below the horizon (§3.7); details `{horizon}`; nothing happened | D13: a restore to a forgotten point is refused |
| `generation_changed` | refused | restore with `expected_generation`; forget | the generation is another; details `{generation}` | [I] guard |
| `unknown_alias`, `unknown_input`, `alias_in_use` | refused | External API, exposure | — | K4 |
| `realization_failed` | defect | commit | a defensive check failed: an Engine or Store defect | D-T at the DEM |
| `rights_exhausted` | resource exhausted | acquire; any transition that reports an offer event (§7) | `next_right`, or the event counter `next_seq`, reached its bound (§2); nothing written | D6 `x ∉ Issued` for `next_right`; none for `next_seq` |
| `store_unavailable` | unavailable | any | the Store did not commit; nothing happened; the call may be retried | D7 |
| `outcome_unknown` | uncertain | any write | the Store's commit is indeterminate; settle with `outcome` (§8) before retrying | D7 |
| `invalid_initial_config` | refused | init | §12 | K5 |
| `forbidden {reason: disabled, credential}` | refused | every Worker operation | the request's Worker credential is disabled or unknown (§18); nothing happened | [I] access control |
| `forbidden {reason: other_credential}` | refused | commit, release, renew, pending inputs, output | the right was acquired under another credential, or the unrestricted token (§18) | [I] access control |
| `forbidden {reason: out_of_scope}` | refused | acquire | the executor's class, as it is in the acquire's transaction, is outside the credential's classes (§18) | [I] access control |
| `exists` | refused | add a credential | the name, or the token digest, is used by another credential, enabled or disabled (§18) | [I] |
| `unknown_credential` | refused | disable a credential | no credential of that name | [I] |
| `Corrupt`, `VerifyFailed` (no API code) | defect | any | the store violates its format or a check of the Engine failed; a transition may have applied (§9); the server answers `outcome_unknown` and stops | — |

**D-T at the DEM, as implemented.** A legal `LExec_n` under a held right is applied, unless one of
these limits refuses it before any effect:
- `limit_exceeded`: a count above `2^64 − 1` (§4). Another executor's commit since the
  observation can only remove it.
- `rights_exhausted`: the global event counter `next_seq` at its bound, when the commit reports
  an offer event. Unreachable in practice; it depends on every transition.
- `too_large` (API): the request body above its bound (16 MiB by default). It depends on the view
  at observation, not on later commits. The wire forms of `read` and `write` restate the residual
  of the endpoint's queue, so the bound can be reached on an endpoint whose queue holds more than
  it. Every request to read there is then refused until the bound is raised. This is a documented
  limitation; a wire form carrying only the moved value is deferred (an API change, audit C3, Q9).
- Store integers are kept below `2^63`. A value beyond that is `Corrupt`, reported as
  `outcome_unknown`. Unreachable in practice.
- The Store's own size limits. SQLite stores a value of at most 10^9 bytes by default, and an
  executor's data or a channel end's payload is one value. A commit that would make one larger is
  answered `store_unavailable`, and retrying it cannot succeed. This is a documented limitation:
  it is not classified as a representation limit in Milestone 1.

No refusal of a premise depends on other executors' commits since the observation. Of the limits,
only `next_seq` can be caused by them; they can remove `limit_exceeded`.

---

## 18. Worker credentials [I] (E-10)

Access control on the Engine API, outside the logical model (`architecture.md` §3.11): no state,
step or rule of the DEM is added, and nothing here names a program, a package or a version. A
**credential** is a name (1 to 64 characters, no `/`), the SHA-256 digest of its token, optional
offer classes (§7.1; a set), the time it was added and, once disabled, the time it was disabled.
Credentials are rows of the Store (`store.md` §2.1), so every Engine on the store reads the same
table in the same transactions as its transitions, and a restart keeps it.

- **Unrestricted token.** The server may also accept one *unrestricted* Worker token
  (`server.unrestricted_worker_token`, `worker_token_file`): every Worker name and class, under no
  credential of the table, so no disable stops it. A deployment that must be able to stop every
  Worker runs without it (`unrestricted_worker_token = false`); the credential listing says
  whether this server accepts it and whether it is **quiesced**: every credential disabled and no
  unrestricted token. The setting is per server: every server on the store must be configured
  alike for the listing of one to stand for all.
- **Add** `{name, token_sha256, classes?}`: one write transaction. A name is used once, ever, and
  so is a token digest: a name or a digest that any credential has, enabled or disabled, is
  `exists`, and so is the unrestricted token's digest (checked by the server). The same request
  again answers the existing credential, whatever its state: it never enables one.
- **Disable** `name`: one write transaction marks it disabled (with the time) and revokes every
  right acquired under it (each a D6 revoke, §3.5, the executor offered again). Permanent: there is
  no enable and no reissue; re-hosting uses a new credential with a new token. A repeat changes
  nothing; an unknown name is `unknown_credential`.
  A disable holds once it has answered. To stop a Worker of a server that is under load, use **that
  server's admin API**: the disable joins the batches its Workers' commits use and does not wait
  behind them ([`store-sqlite.md`](store-sqlite.md) §3.2). `entelia-server credentials disable`, or
  another server on the store, must first get the store's write lock, which is not fair: the
  command may fail, with a non-zero exit, and says that nothing was disabled; repeat it, or use the
  admin API.
- **List**: every credential, ascending by name: name, digest, classes, `enabled` or `disabled`
  (with the time), and the rights held under it.
- **Check.** Every Worker operation (acquire, commit, release, renew, pending inputs, output, the
  Worker's rights, outcome) takes the request's credential (`None` for the unrestricted token) and
  checks first, in its own transaction, that it is enabled; otherwise `forbidden` (`reason:
  disabled`), nothing happened. A disable and a commit (or an acquire, a renewal) are therefore
  serialized: the commit lands before the disable, which then revokes its right, or after it and
  is refused. Never after it and applied.
- **Provenance.** Every right records the credential it was acquired under (`None`: the
  unrestricted token). Commit, release, renew, pending inputs and output on a right are accepted
  only under that same credential: no other credential, and not the unrestricted token, uses an
  existing right (`forbidden`, `reason: other_credential`), and a credential's right is never used
  by the unrestricted token.
- **Restore.** A restore (§3.6) never changes the table: it ends every right, as always, and a
  disabled credential stays disabled. It revives no credential and no right.
- **Initial set.** The server's `worker_credentials_file` is added at each start as *add* does:
  one already there alike is kept as it is (a disabled one stays disabled); a name or a token used
  otherwise refuses the start.
- **Recovery after a backup.** A store replaced by an older backup (disaster recovery) holds the
  table as of the backup, so a credential disabled after the backup is enabled there. The recovery
  step, before serving Workers: **disable all** (`entelia-server credentials disable-all`, or
  `POST /v1/admin/worker-credentials/disable-all`) disables every credential and revokes their
  rights in one write transaction; then fresh credentials are added, under new names and tokens
  (the old ones are used once, ever, and stay refused). The unrestricted token, if configured, is
  replaced in its file.

- **Scope.** A credential with classes acquires only executors of those classes, decided in the
  acquire's transaction on the executors as they are then (a program may change its data, and so
  its class, after any earlier look). An offered acquire chooses only among them
  (`credentials::offer_classes`: the request's classes narrowed to the credential's, or all of
  them); a named acquire of another class is refused (`credentials::in_scope`): `OutOfScope`,
  `403 forbidden {reason: "out_of_scope"}`, nothing happened. A credential without classes, and
  the unrestricted token, acquire any class.

- **Integrity.** Damage to what decides access never authenticates or authorizes anyone. The Store
  detects a credential, right or exposure that is changed, missing or older than the last written
  ([`store-sqlite.md`](store-sqlite.md) §4.9), and the Engine an executor whose stored class is not
  its data's when a credential limited to classes acquires: `Corrupt`, nothing happened, the
  server stops.

The upgrade of a store from before E-10 adds the table empty and records every held right as
acquired under the unrestricted token ([`store-sqlite.md`](store-sqlite.md) §4.8).

---

## 19. Correspondence

| Engine | Formal | Lean |
|---|---|---|
| §3.1 acquire | D6 acquire, D12 | `DEMStep.acquire` |
| §3.2 commit | D6 commit, D5, K3.1 | `DEMStep.commit`, `CEMStep`, `PrescribedNames` |
| §3.3 empty commit | D6, D12, E12.3 | `DEMStep.commitEmpty`, `EmptyCommit` |
| §3.4–3.5 release, revoke | D6 | `DEMStep.release`, `DEMStep.revoke` |
| §3.6 restore | D6, E6, D13 | `DEMStep.restore`, `Restore`, `Restorable` |
| §3.7 forget, horizon, base | D13, D-R1, D-R5, D-R6 | `DEMStep.forget`, `HorizonAt`, `horizon_advance`, `horizonSaved`, `horizon_represents` |
| §3.7 no horizon guard | D-R2 on views | `representationOnViews_complete`, `realizationWalk_congr` |
| §4 legality | D3 | `LocalStep`, `applyLocalStep`, `LocalExecution`, `LocalExecutionAtCount`, `LocalView.Closed` |
| §5 realization, `Upd^ρ` | D5, D-V2, D-I | `Realize`, `ViewAfterCommit` |
| §5 read residual | D5 table, K2.1 | `arrivals` (replaced by cancellation; equivalence tested) |
| §6 Executable | E12.3, D12 | `context`, `lastDeclaredContext`, `Executable` |
| §8 identities | E4 | `ExecutorIdentity`, `identities` |
| §12 initial configuration | K5, E3 | `Valid4`, `InitialNames` |
| §2 `Issued` as a counter | D6 `x ∉ Issued` | `issued` |
