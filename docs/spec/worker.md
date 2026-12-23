# Worker specification

**Status:** approved (Phase 3, 2026-12-07). What any Worker does, whatever its language:
the CEM K3 execution contract, made concrete over the API ([`api.md`](api.md)). The Python SDK's
runtime implements it ([`sdk.md`](sdk.md) §6); a Worker written from this document and the API
alone interoperates with the Engine.

Labels: **[F]** formal, **[I]** implementation decision (no product detail appears here).

## 1. What a Worker is [F, E12.1, K3]

A Worker is any process that acquires rights, observes views, computes local executions and
proposes commits. It is not a model entity: the Engine keeps no record of Workers beyond the
`worker` string on the rights they hold. A Worker may be wrong, slow, or fail at any point;
structural safety never depends on it (E12.4). Conformance of its executions to a program is the
Worker's obligation (SEM S3), which the Engine does not check.

**Identity [I].** A Worker chooses a `worker` string (1–128 characters) unique among the Workers
running at the same time, for example `host/pid/random`. Reusing a string after a restart is
allowed: a right is identified by `x`, never by the worker string alone.

## 2. The execution contract, step by step

| K3 step | Worker action | API | Notes |
|---|---|---|---|
| 1 acquire | ask for work | `POST /v1/engine/acquire` `{worker, lease_ms, wait_ms, types}` | the Engine offers an executable executor of one of the hosted `types`, or `204` after `wait_ms` |
| 2 observe | take the view | in the acquire response | the view is fixed for the activation (D2) |
| 3 decode | read the type from the data | — | `{"type": τ, "state": s}` alone in the data ([`sdk.md`](sdk.md) §2); no type or unknown type → release (§4.6) |
| 4 run | run the type's program on the view | — | pure computation over the view; external effects allowed under the program's S6 contract |
| 5 produce | a local execution, or `[]` to rest | — | legal on the view (`LExec_n`), canonical names by default (K3.2) |
| 6 propose | commit it | `POST /v1/engine/commit` `{executor, worker, right, n, steps, inputs?}` | |
| 7 continue or stop | continue with further commits on the returned view, or stop | — | the returned view contains only the activation's own changes (D-V2) |
| 8 release | end the activation | `POST /v1/engine/release` | not needed after a `term` commit |

Between acquire and the last commit the Worker renews its lease (§3). A Worker runs any number of
activations concurrently, up to its own capacity (§5).

## 3. Leases [I, `architecture.md` §3.4]

- `lease_ms` is given at acquire (recommended 30 000; the server bounds it). An operational
  Worker always gives one: finite leases are what recovers its rights when it fails, or when an
  acquire's answer is lost (§4.2a). The SDK Worker refuses to run without one.
- The Worker sends `POST /v1/engine/heartbeat` `{worker, lease_ms, rights: [{executor, right}]}`
  for all its activations every `lease_ms / 3`. Rights reported back as `ended` are abandoned at
  once: their work is discarded and nothing more is sent under them.
- A Worker that cannot renew a right for a whole lease, counted from the sending of the last
  acquire or renewal that succeeded, must assume the right is lost. It judges this once a renewal
  including the right has failed, not before the first renewal is tried: a long-poll acquire can
  be sent long before its right is granted. It abandons the activation
  and sends nothing more under it. Safety does not depend on this: the Engine refuses a revoked
  or expired right (`409 stale_right`, D-2).
- A computation that may take longer than the lease is fine as long as heartbeats continue; the
  lease is not a time limit on computation. A successful heartbeat does not show progress,
  though. A Worker also has its own time limit on an activation that commits nothing (`stall_ms`,
  §4.6), and its budgets bound the rest ([`sdk.md`](sdk.md) §6.3).

## 4. Outcomes and failures

### 4.1 Commit results

| Response | Meaning | Worker action |
|---|---|---|
| `200` with `view` | applied; the right is now `n + 1` | continue with the returned view, or release |
| `200` with `ended: true` | applied; the executor terminated, the right ended | the activation is over |
| `409 stale_right` | the right is not `(worker, right, n)` now: revoked, expired, released, ended by a restore — **or** this same commit was applied and its reply was lost | do not resubmit blindly; if the reply to an earlier attempt of this `(right, n)` was lost, use §4.2; otherwise the activation is over |
| `422 illegal_step` | the execution is not legal on the right's view | a Worker or program defect: release with `retry_after_ms` (§4.6) and report |
| `422 limit_exceeded` | legal, but a count would exceed `2^64 − 1`; not applied | not a program defect: release with `retry_after_ms` (§4.6) and report it as a limit. On the view it repeats for as long as the program proposes the same execution there. On a channel end whose dual is outside the view it can go away when the reader takes messages |
| `500 realization_failed` | an Engine defect; not applied | settle as §4.2 first (the SDK does); then release with `retry_after_ms` (§4.6) and report it as an Engine defect |
| `503 rights_exhausted` | the Engine's event counter is at its bound; not applied | release with `retry_after_ms` (§4.6) and report it as an exhausted resource |
| `503 store_unavailable` | not applied | retry the same commit (after backoff) |
| `503 outcome_unknown`, other `5xx`, timeout, connection lost | unknown | §4.2 — never resubmit before settling |

**Sending a commit again** means sending the same request: the same right, count, steps and input ids. A Worker
keeps the request until its outcome is settled. It never runs the program again to make a commit
whose outcome is unknown: the program could choose differently.

A Worker never changes a rejected execution to make it fit actual state: there is nothing to fit.
A legal `LExec_n` under a held right is applied (D-T at the DEM) unless a limit of the
implementation refuses it ([`engine.md`](engine.md) §17). So the only rejections are a lost right,
an illegal proposal, or a listed limit; none of them is a conflict with other executors' commits.

### 4.2 Lost or uncertain commit response [I, `architecture.md` §3.8]

The Worker asks `GET /v1/engine/commits/{right}/{n}`:

| Outcome | Meaning | Worker action |
|---|---|---|
| `applied` | the commit is in the journal | the activation's view is the locally computed result (with canonical names it equals the Engine's `Λ''`); the Worker releases and, if it has more to do, acquires again |
| `rolled_back` | it was applied, then a restore removed it | the activation is over (the restore ended the right) |
| `not_applied`, `possible: true` | not applied, and the right is still held (at `n`) | resubmit the **same** commit; `(right, n)` is applied at most once (D-3) |
| `not_applied`, `possible: false` | not applied and never will be | the activation is over |

If the outcome query itself fails, the Worker retries it with backoff; the answer `not_applied,
possible: false` is final, the others are facts about one consistent snapshot.

After `applied`, releasing and re-acquiring (rather than continuing) is the default because it
needs no knowledge of the renaming `ρ`. Every committed state is a valid start of a new activation, so
it is always correct. A Worker that used canonical names may instead continue at `n + 1` with its
locally computed view, if the commit listed no external input: which of them the Engine took is said
in the lost answer only.

The next activation starts at once: the Worker releases with hint 0 (§4.6), and an executor whose right
ended without a word from its Worker, as after a crash, is offered at once too (`scheduler.md` §3).

### 4.2a Unknown acquire result

An acquire that times out or returns `503 outcome_unknown` may have issued a right the Worker never
saw. Once its other outstanding acquires have returned (their rights would otherwise look
unknown), the Worker calls `GET /v1/engine/rights?worker=<its id>` and releases every right it does
not know of. The listing does not wait for an acquire the server has not applied yet. An acquire
delayed past the listing can still issue a right the Worker never learns of. The Worker never
renews such a right, so with a lease it ends by expiry and its executor is offered again. This is
the guarantee: recovery is bounded by the lease. The listing only makes it faster.

**Limitation:** an unleased right issued that way, or held by a Worker that crashed, stays held
until an admin revoke, a restore or the Engine's start rule. Unleased rights are for tests and
trusted setups only (`lease.allow_unleased`). Request ids and cancellation of an acquire, which
would end such a right at once, are not part of Milestone 1.

### 4.3 Worker crash

Nothing to do in the crashed Worker. Its rights stay held until their leases expire; the reaper
revokes them (D6 revoke); the executor stays executable (E-X2) and is offered to another Worker,
which observes the committed state. Uncommitted work is lost; committed work is never lost (D7,
C9 P-7).

### 4.4 Revoke and late commits

An operator revoke, a lease expiry or a restore ends a right while its Worker may still be
computing. The Worker learns it from a heartbeat (`ended`) or from `409 stale_right` on commit.
A late commit from a Worker that lost its right is always refused (D-2), even if another Worker
has acquired the same executor in the meantime: the new right has a different `x`.

A disabled credential (api.md §2, E-10) is never enabled again: disabling it revokes its rights, and a Worker whose
acquire is refused `403 forbidden {reason: "disabled"}` gives up (`WorkerFatal`: no new acquires, its rights
released, status 75 when supervised). A supervisor runs its replacement under an enabled credential; a package host
uses this to fence off the Workers of a host that died (worker-package.md §11).

### 4.5 Engine restart and unavailability

Requests fail with connection errors, `503 store_unavailable` or `503 outcome_unknown`. The Worker retries with
exponential backoff (initial 100 ms, cap 10 s, jitter). Rights survive the restart (D7); leases
keep running, so the Worker keeps heartbeating once the Engine is back. A commit in flight at the
moment of the failure is settled by §4.2. A long-poll acquire ends; the Worker asks again.

### 4.6 Programs that cannot run

What the SDK Worker does, by failure class ([`sdk.md`](sdk.md) §6.4 has the full classification):

| Situation | Worker action |
|---|---|
| no program for the decoded type, or no decodable type | release with `retry_after_ms` (default 60 000): another Worker may host it; the executor stays executable. A Worker that names its types in acquire (the default, `offer_types`) is offered such an executor only if the server's classifier disagrees with its decoding |
| the program asks to be retried later (`RetryLater(after_ms)`) | release with exactly `after_ms` (bounded by `max_error_retry_ms`) |
| a commit is refused by a limit of the implementation (`limit_exceeded`, `rights_exhausted`) | release with the longest hint (`max_error_retry_ms`, default 300 000), logged as a limit of the implementation. Never a refusal of the program: the executor is not at fault |
| a transient failure: the Engine or a backend is unavailable, rate-limited or slow (`unavailable`, `outcome_unknown` once settled, a transport error, HTTP 408/425/429/5xx, `Transient`), or the activation stalled waiting on one of them | release with exponential backoff and jitter (default 1 000 doubling to 60 000, each hint in [½, 1] of its step, `Retry-After` honoured); the executor is reported degraded. Never turned into a refusal, however often it repeats |
| a refusal: `ProgramError` (a C9 obligation broken), `422 illegal_step` (logged with the step index and premise), `413 too_large`, a commit over its budget, an uncertain external effect | nothing is committed, the right is released with 300 000, and the executor is reported stuck. A program may handle its own commit being over a budget or too large (`@on_refusal`, [`sdk.md`](sdk.md) §4.4): then it commits something smaller under the same right |
| a defect: the program raises anything else, or runs past its stall bound, hard deadline or computation time in its own code | release with `retry_after_ms` (default 5 000, doubling per consecutive failure of the same executor on the same view in this Worker, cap 300 000); at the third failure on the same view, 300 000, and the executor is reported stuck |
| an Engine defect (`realization_failed`) | release with the doubling hint, logged as an Engine defect |
| the activation commits nothing and makes no progress for `stall_ms` (default 600 000; `None` at the Worker for no limit) | the activation is reclaimed ([`sdk.md`](sdk.md) §6.2): nothing more is sent under the right, the right is released once with the hint of its class, without holding up other renewals (if that fails, the right ends by its lease), and its slot is freed: a process slot's child is killed (SIGTERM, then SIGKILL after `kill_grace_ms`); a thread slot is replaced, and the old thread is a zombie until it returns |
| the activation committed something and returned | release with `retry_after_ms` 0: there may be more to do, as there would be after a crash at that point |
| the standard model committed nothing (no step, no rest: it waits, for example for an external input) | release **without** a hint, which says that there is nothing to do now: an exposed executor is then offered at a new input, a touch, or after its idle interval |
| a raw program returned having committed nothing | release with `retry_after_ms` 0: returning gives the right back and says nothing about what is left to do |
| either of the last two, back at once on the same view | release with `idle_retry_ms` (default 1 000), so that it does not spin: a pace of this Worker, which the Engine's policy may bound, not a contract |
| an activation that yields at its budget (commits, messages or bytes per activation, its quantum) | release with `retry_after_ms` 0: it is ready to continue |

Only the standard model, having committed nothing, releases without a hint: it knows that there is nothing to do on this
view. Every other release says when, because a release without one lets an exposed executor wait for its idle interval.

`retry_after_ms` is a hint to the Engine's scheduling policy, which may honour, bound or ignore it
([`scheduler.md`](scheduler.md) §4); it never removes the executor from `Executable` (E-X2). The
values above are SDK defaults, configurable per Worker. The failure counts are the Worker's own,
in memory: a restart starts them again, and another Worker counts on its own; the Worker's health
report keeps stuck executors traceable across its restarts. The Engine holds nothing back
because of a failure. In Milestone 1 every Worker of a deployment hosts the same programs
(`architecture.md` §5).

### 4.7 Restore

A restore ends every right. Workers see `ended` or `409` and acquire again; new views come from
the restored state. Work committed after the restore prefix is gone from the model; external
effects performed for it are not undone (K4).

## 5. Capacity and long-poll [I]

- A Worker runs at most `max_activations` activations at once and asks for work only below that
  number (`architecture.md` §3.3, backpressure).
- One outstanding acquire per free slot, with `wait_ms` up to 30 000. A `204` means no offer in
  that time; the Worker asks again at once. There is no polling loop with sleeps.
- Seeing new messages requires a new activation (K4, D-V2): a Worker never waits inside an
  activation for messages to arrive.

## 6. Exposed executors and external input [K4, SEM S6; I]

For an executor exposed under an alias ([`api.md`](api.md) §4, §5):

1. acquire as usual (the Engine offers an exposed executor when it has pending inputs, was
   touched by another commit, its last right ended without saying that there was nothing to do, or its
   idle interval passed);
2. `GET /v1/engine/inputs?executor=&worker=&right=` → pending inputs, oldest first;
3. the program takes inputs in by `comp` (SEM S6) inside its local execution, and the commit lists
   their ids in `inputs`, under the rules below;
4. outputs and acknowledgements are external effects: `POST /v1/engine/outputs`
   `{executor, worker, right, key, output}` with a key the program derives from its state, so a
   repeated post after a failure is kept once per `(executor, key)`. Post only after the commit
   that produced the output was applied (K4 acknowledgement rule);
5. never commit `[]`: a program that waits for external input does not rest (K4, E12.3). With
   nothing to do, release.

**Accepting an input.** An id comes back in `inputs_ignored` if it was already taken, belongs to another
executor, is fenced to another generation, or is listed with an empty commit, which takes none. A
restore ends every right. So a Worker that lists only ids it received under this right, each once,
with a commit that has steps, gets none back. A Worker lists no others.

If one comes back all the same, the commit **is applied**: the program's state already says that it took the input. The
Worker reports it (executor, record, ids) as a broken protocol and ends the activation. It does not count the commit as
refused and does not repeat its work. The next activation starts from the committed state.

Logical duplicates (the same input taken in again by a new activation after a failure before its
commit) are possible and are the program's concern (K4, C3.7); the inbox marking only records which
applied commit listed an input id.

## 7. Ending an executor [F, D3, K7]

`term` is legal only as the last step of the **first** commit of an activation whose observed view
is closed (every endpoint's dual is in it) and empty after the preceding steps. So ending takes two
activations when the executor holds endpoints to others: first hand back or close them and
release; then acquire again and commit `[..., term]` at `n = 0`. The SDK checks this locally
([`sdk.md`](sdk.md) §3).

## 8. What a Worker never does

- Read or write another executor's data, or use an identity (`gen:…`, `at:…`) in a program: the
  view contains none (D2, K1).
- Refresh a view inside an activation (K4).
- Treat inspection endpoints as observations (D-O).
- Assume a message arrived because it is absent from its view, or that a message is processed
  once because its commit was applied once (K4, D-3 vs logical duplicates).
