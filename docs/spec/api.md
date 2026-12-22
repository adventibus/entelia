# API specification

**Status:** approved (Phase 3, 2026-12-07), finalized after the Engine and Worker contracts
([`engine.md`](engine.md), [`worker.md`](worker.md)). The meaning, guarantees and errors of every
operation of the Engine API, the External API and the admin plane. The representation is
[`../../api/openapi.yaml`](../../api/openapi.yaml); this document and it must agree, and where they
differ this document is right. A Worker or client implemented from these two documents alone
interoperates with the Engine; nothing here depends on the Engine's language, the server's
framework or the Store.

Labels: **[F]** formal, **[I]** implementation decision. Formal baseline: `entelia-formal`
`v0.1.2` (`b43a0f2`); the interfaces are CEM K4's.

## 1. Interfaces

| Interface | Plane | Clients | Content |
|---|---|---|---|
| Engine API `/v1/engine/*` | control | Workers | acquire, commit (empty included), release; heartbeat; commit outcome; inputs and outputs of the held executor |
| External API `/v1/external/{alias}/*` | logical boundary | the outside world | input to and output from an exposed executor (K4, SEM S6) |
| Admin API `/v1/admin/*` | control | operators, tests | revoke, restore, exposure, inspection |

Not in any API, by K4/K6: creating, registering, discovering, connecting, stopping executors, or
sending messages. Those are local executions of programs. There is no view refresh and no
long-lived special right (K4).

## 2. Conventions

### 2.1 HTTP

- HTTP/1.1, JSON bodies (`application/json`, UTF-8). Unknown request fields are rejected
  (`400 malformed`); clients ignore unknown response fields (additive evolution within `/v1`).
- **Authentication [I]:** `Authorization: Bearer <token>`. Three credentials: the worker token for
  `/v1/engine/*`, the admin token for `/v1/admin/*`, and one token per alias for
  `/v1/external/{alias}/*`. Wrong or missing token: `401`. Tokens protect access to the API and are
  not a program contract (`architecture.md` §3.11). The worker and admin tokens are read from
  their files at start (a missing file is created with a random token, readable by its owner
  only); an alias's token is the file named after the alias in `external_token_dir`, read at each
  request, so aliases are granted and withdrawn without a restart (no file or an empty one:
  `401`). With `exposure_token_file` set, a third token (created likewise) is accepted on
  `PUT /v1/exposure/{alias}` only (§4). The token is checked before the request is read further: an unauthenticated request
  gets `401` whatever its body or parameters.
- **Scoped Worker credentials [I]:** with `worker_credentials_file` set, further credentials are
  accepted on `/v1/engine/*`, each with a `name` and, optionally, `classes` (offer classes,
  engine.md §7.1; with the `typed-state` classifier, program types). A scoped credential acts only
  as Workers named `name` or `name/…` (names are distinct and contain no `/`, so no two
  credentials act as the same Worker); since a right is held by the Worker that acquired it,
  another credential's Workers cannot commit, release, renew or read inputs under it. With
  `classes`, an offer lists only executors of those classes (the request's `types` narrowed to
  them) and a named acquire of another class is refused. The class is checked by the Engine in the
  acquire's own transaction, on the executor's class at that point (a program may change its data, and so
  its class, after any earlier look): `403 forbidden {reason: "out_of_scope"}`. Both refusals are
  `403 forbidden`, a refused premise; nothing happened. This is access control on the API, not a program contract: it
  limits which Worker may realize which executors and adds no state, step or rule of the model
  (`architecture.md` §3.11).
- **Credentials held in the store [I] (E-10, [`engine.md`](engine.md) §18).** Credentials are
  rows of the store, so every Engine on the store sees the same table and a restart keeps it. A
  request's token is matched by its SHA-256 digest; the credential's state is checked again in the
  transaction of every Worker operation (acquire, commit, release, renew, pending inputs, output,
  rights, outcome): a disabled credential is refused with `403 forbidden {reason: "disabled",
  credential}`, nothing happened. Every right records the credential it was acquired under (the
  acquire answer's `credential`, absent for the unrestricted token); commit, release, renew,
  pending inputs and output on a right are accepted only under that same credential, otherwise
  `403 forbidden {reason: "other_credential"}`: no other credential, and not the unrestricted
  token, can use an existing right. The credentials are added, disabled and listed through the
  admin API (§5) or `entelia-server credentials`; `worker_credentials_file` is the initial set,
  added at each start. A credential is never enabled again or reissued, and a name or token digest
  is used once, ever.
  - E10-01: a disable marks the credential disabled and revokes every right acquired under it in
    one transaction. E10-02: a commit, acquire or renewal racing a disable lands before it (its
    right is then revoked by the disable) or is refused; never after it and applied. E10-03: every
    Engine on the store applies the same table. E10-04: a disabled credential stays disabled across
    restarts. E10-05: a restore never changes the table and never revives a credential or a right.
    E10-06: no credential, and not the unrestricted token, can use a right acquired under another.
    E10-07: adding a credential whose name or `token_sha256` equals that of any existing credential,
    enabled or disabled and whatever its name, is `409 exists`; the same request repeated answers
    the existing one. E10-09: a store from before E-10 is upgraded with no credential and every
    held right the unrestricted token's (`store-sqlite.md` §4.1). E10-10: after the store is
    replaced by an older backup, the recovery step `POST /v1/admin/worker-credentials/disable-all`
    disables every credential (old tokens, including any disabled after the backup, are refused
    from then on); fresh credentials are then added under new names and tokens. E10-11: damage to a
    stored row that decides access, a missing one, or an older one put back never authenticates or
    authorizes: the request answers `503 outcome_unknown` and the server stops
    (`store-sqlite.md` §4.9).
  - **The unrestricted token (E10-08).** The `worker_token_file` token is accepted for every
    Worker name and class, under no credential of the table, so no disable stops it. It is kept
    for development and single-tenant deployments; a deployment that must be able to stop every
    Worker sets `server.unrestricted_worker_token = false`, and the server then neither reads nor
    creates the file. It is not a credential of the table: it cannot be added as one (`409
    exists`), and the credential listing states whether this server accepts it
    (`unrestricted_token`) and is `quiesced` only when every credential is disabled and it does
    not.
- **Errors:** status code plus a body `{"error": <code>, "message": <text>, ...details}`. The codes
  are those of [`engine.md`](engine.md) §17 (with `exists` and `unknown_credential`) plus `malformed`, `unauthorized`, `forbidden`, `too_large`. Each
  code has one class (engine.md §17): refused (`4xx` premises, `400 malformed`, `403 forbidden`, `401
  unauthorized`), invalid right (`409 stale_right`), representation limit (`422
  limit_exceeded`, `413 too_large`), resource exhausted (`503 rights_exhausted`), unavailable
  (`503 store_unavailable`), uncertain (`503 outcome_unknown`), defect (`500
  realization_failed`). A client acts on the code, not on the
  status alone: `422` is either `illegal_step` (the proposal is wrong) or `limit_exceeded` (it is
  right, and too large to represent).
- **Unavailability, two kinds.** `503 store_unavailable`: the request had no effect; it may be
  retried. `503 outcome_unknown`: the request may or may not have taken effect; settle it as below
  before anything else. A corrupt store or a failed Engine check (`Corrupt`, engine.md §9, §17)
  is also answered `503 outcome_unknown`, and the server then stops: later requests get
  `503 store_unavailable` until it is restarted (after `entelia-server verify`), and the outcome
  is settled against the restarted server.

| Operation | After `outcome_unknown` |
|---|---|
| acquire | once the Worker's other acquires have returned: `GET /v1/engine/rights?worker=` and release every right not known to the Worker (leased or not); a leased right also ends by expiry |
| commit | `GET /v1/engine/commits/{right}/{n}` ([`worker.md`](worker.md) §4.2); resubmit only on `possible: true` |
| release | repeat it: `204` or `409 stale_right` both mean the right is gone |
| heartbeat | repeat it |
| pending inputs, outcome, inspection | reads; repeat them |
| post output | repeat it: the first output per key is kept |
| submit input (external) | the input may exist without its id; resubmitting may add a second input, a logical duplicate the program handles (K4) |
| admin revoke | send it with the `right` it means to end, and repeat it: a repeat ends no newer right (revoking without a right succeeds). Without `right`, a repeat may end a right issued in between |
| admin restore | send it with `expected_generation: g`, the generation read before, and repeat the same request until answered: `200` is this request applied; `409 generation_changed {generation}` means a restore since `g` was applied and this one did nothing. The generation does not tell which request applied it; with one operator, it was the earlier attempt. Without `expected_generation`, **never repeat blindly**: a restore still running when its answer was lost can apply after a repeat, adding a second generation |
| admin forget | repeat the same request until answered: `200` is the horizon, applied once or more alike; `409 generation_changed` means a restore came since `expected_generation`: this request did nothing after it, but an earlier copy may have applied before (read `horizon` in the snapshot) |
| admin exposure set / delete; exposure claim | repeat it (same result) |
| admin credential add, disable, disable all | repeat it: an add repeated answers the existing credential; a disable repeated changes nothing |
- **Limits [I]:** request body ≤ 16 MiB (`413 too_large`, configurable); `wait_ms ≤ 30000`;
  `1000 ≤ lease_ms ≤ 600000`.

### 2.2 Values

| JSON | Meaning |
|---|---|
| bytes | base64 (RFC 4648 §4, padded) string |
| **message** | bytes; equal iff the bytes are equal; never decoded by the Engine (K4) |
| **payload** | `[{"msg": bytes, "count": n≥1}, …]`, a finite multiset (K2.1). Requests may list messages in any order and repeat them (counts are summed); responses are canonical: sorted by message bytes, distinct |
| **channel name** | `{"init": k}` or `{"alloc": [x, n, i]}` (K3.1) |
| **endpoint** | `{"chan": <channel name>, "sign": "+" \| "-"}`; its dual flips the sign |
| **executor identity** | `"gen:<k>"` or `"at:<η>:<i>:<s>"` (E4.1); control plane only — never in a view, never for programs |
| **right** | integer `x`; issued `0, 1, 2, …`, never reissued, restores included (D6 `Issued`) |
| **worker** | string, 1–128 characters, chosen by the Worker |
| **view** | `{"data": <payload>, "endpoints": [{"ep": <endpoint>, "incoming": <payload>}, …]}` — the executor's data, the endpoints it owns, and for each `p` the payload written by the owner of `p̄` and not yet read (D2). Endpoints in canonical order ([`engine.md`](engine.md) §1.2). Nothing else |

Canonical orders (for responses): messages by bytes, a prefix first; channel names `init` before
`alloc`, then numerically; endpoints by channel name, `+` before `-`.

### 2.3 Local steps [F, D3]

On the view `(d, O, incoming)`; each step must be legal on the view reached by the previous ones.

| JSON | Premise | Effect on the view |
|---|---|---|
| `{"op":"comp","data":P}` | — (unrestricted, K2.2) | `d := P` |
| `{"op":"write","ep":p,"rest":R,"value":V}` | `p ∈ O`; `d = R + V` | `d := R`; if `p̄ ∈ O`: `incoming(p̄) += V` |
| `{"op":"read","ep":p,"rest":U,"value":V}` | `p ∈ O`; `incoming(p) = U + V` | `incoming(p) := U`; `d := d + V` |
| `{"op":"spawn","init":V,"chan":e,"sign":σ}` | `V ⊆ d`; neither end of `e` in `O` | `O += e^σ` (incoming `[]`); `d` unchanged; a new executor gets data `V` and `e^−σ` |
| `{"op":"dup","via":q,"chan":f,"sign":σ}` | `q ∈ O`; neither end of `f` in `O` | `O += f^σ`, and `f^−σ` too if `q̄ ∈ O`; otherwise `f^−σ` goes to the owner of `q̄` |
| `{"op":"xfer","ep":p,"via":q}` | `p ∈ O`; `q ∈ O` | `O −= p` unless `q̄ ∈ O`; `p` goes to the owner of `q̄` |
| `{"op":"close","chan":e}` | `e⁺, e⁻ ∈ O`, both incoming `[]` | `O −= {e⁺, e⁻}` |
| `{"op":"term"}` | `O = ∅`; last step; the commit number is `0` and the activation's observed view is closed | the executor ends |

A view is **closed** when every endpoint's dual is in it. Channel names in `spawn` and `dup` are
local: any name not in `O` is allowed, and the Engine realizes the allocation at step `i` (1-based)
of commit `n` under right `x` as `alloc(x, n, i)`. Using that name locally keeps it unchanged
(canonical names, K3.2). The empty list `[]` is the **empty execution**: nothing to do on this view
(E12.3).

### 2.4 Realized steps (journal inspection)

`{"op":"comp","actor","data"}`, `{"op":"write","ep","rest","value"}`,
`{"op":"read","ep","rest","value"}` (`ep` is the endpoint whose payload is read: the dual of the
reader's endpoint), `{"op":"spawn","actor","child","init","chan","sign"}`,
`{"op":"dup","actor","target","via","chan","sign"}`, `{"op":"xfer","ep","via","target"}`,
`{"op":"close","chan"}`, `{"op":"term","actor"}`. Actual names and identities ([`engine.md`](engine.md) §1.1).

## 3. Engine API

### 3.1 `POST /v1/engine/acquire` — DEM acquire [F, D6, D12; I offers]

Request `{worker, executor?, lease_ms?, wait_ms?, types?}`.

- `types` (1 to 64 texts of 1 to 256 bytes): offer only executors of these program types
  (engine.md §7.1, with the server's classifier: the `"type"` of the SDK's typed state). Ignored with
  `executor`. A scheduling hint, not an authorization.

- Without `executor`: the Engine offers an executor of `Executable_DEM` (executable, no right) by
  its offer policy ([`engine.md`](engine.md) §7) and acquires it in the same transaction. If none
  is available, the server waits up to `wait_ms` (default 0) and answers `204`. A waiting acquire
  tries again when a transition may have made an offer (one waiter per notice; a waiter that
  acquires passes the notice on) and at least every `acquire.recheck_ms`. When the server shuts
  down, waiting acquires answer `204` at once.
- With `executor`: premises in order — live (`404 not_live`), no right held (`409 right_held`),
  executable (`409 not_executable`).

`200 {executor, right, n: 0, view, observed_at, lease_expires_ms?, credential?}` (`credential`:
the Worker credential the right was acquired under, §2.1; absent for the unrestricted token). `observed_at` is the journal
length at observation (D1 `j`). The right is fresh; identities are never reused, and when they are
exhausted acquire fails with `503 rights_exhausted` and issues nothing. `lease_ms` absent: no lease —
accepted only if the server allows unleased rights (otherwise `400 malformed`); such a right has no
automatic failure recovery and ends only by release, a `term` commit, revoke, restore, or the
server's start rule for unleased rights (`architecture.md` §3.4).

### 3.2 `POST /v1/engine/commit` — DEM commit [F, D6, D5, K3.1]

Request `{executor, worker, right, n, steps, inputs?}`.

Premises: the executor holds the right `(worker, right, n)` exactly (`409 stale_right`); a right
whose lease has expired is revoked by the commit's own transaction, which writes nothing else, so its commit fails this premise; `steps` is an `LExec_n` on the right's view (`422 illegal_step`, details
`{index, premise}`). Premises: `endpoint_not_owned` (an endpoint of `write`, `read`, `dup`, `xfer`,
`close` not in `O`), `data_mismatch` (`write`: `d ≠ rest + value`), `payload_mismatch` (`read`:
`incoming ≠ rest + value`), `not_contained` (`spawn`: `init ⊄ d`), `name_in_use` (`spawn`, `dup`:
an end of the name is in `O`), `close_nonempty`, `term_not_empty` (`O ≠ ∅`), `term_not_first_commit`
(`n ≠ 0`), `term_view_not_closed`, `step_after_term`. There is no other premise: the commit is
applied whatever other executors committed since the observation (D-T at the DEM), and
`Executable` is not checked (E12.3).

A legal execution can still be refused by a limit of the implementation, with nothing applied
(the list is in [`engine.md`](engine.md) §17):
- `422 limit_exceeded {index, limit}`: the execution is legal, and step `index` is the first after
  which a count is above `2^64 − 1` (`limit: count`), on the view or on the actual state;
- `413 too_large`: the request body is above its bound;
- `503 rights_exhausted`: the global event counter is at its bound.

Effect: the execution is realized on the actual state and appended as one journal record, in one
atomic, durable transaction: a read consumes exactly the value the Worker consumed and keeps
everything that arrived since; `dup` and `xfer` go to the current owner of the dual; allocations
get `alloc(x, n, i)`; a spawned executor gets identity `at(η, record, i)` ([`engine.md`](engine.md)
§5).

`200 {record, generation, n: n+1, view, inputs_ignored}`, or, when the steps end with `term`,
`200 {record, generation, ended: true, inputs_ignored}`. The returned view is the Worker's local
result in actual names: no arrival and no endpoint gained from others enters it (D-V2).

- **Empty commit** (`steps: []`): records the right's view as the declared context; the view and
  the resources are unchanged; the executor stays executable iff its actual context differs from
  that view (D12, E12.3). `inputs` are not marked.
- **`inputs`** (exposed executors): ids of pending inputs this execution took in; marked as taken
  by this record in the same transaction. Ids that are not pending for this executor never reject
  the commit; they are returned in `inputs_ignored` (`architecture.md` §3.9).
- **`409 stale_right` does not tell whether an earlier attempt of the same `(right, n)` was
  applied**; use §3.5.
- `500 realization_failed`: an Engine defect, never a conflict.

### 3.3 `POST /v1/engine/release` — DEM release [F, D6]

Request `{executor, worker, right, retry_after_ms?}`. Premise: the executor holds a right `(worker,
right)` (`409 stale_right`). `204`. No record. The executor stays executable unless its last record
is an empty one matching its context (E-X2). `retry_after_ms` is an optional **scheduling hint**
[I]: the scheduling policy may honour it (the default does, up to a configured bound), bound it or
ignore it ([`scheduler.md`](scheduler.md) §4). It never changes `Executable`, the release, or the
journal.

### 3.4 `POST /v1/engine/heartbeat` — leases [I]

Request `{worker, lease_ms, rights: [{executor, right}]}`. Renews each listed right held by
`worker` and not expired. `200 {ended: [{executor, right}]}`: the listed rights that are no longer
held (released, ended by `term`, revoked, expired, or ended by a restore). An expired lease is a
revoke (D6); renewal changes no DEM state.

### 3.4a `GET /v1/engine/rights?worker=` — the rights a Worker holds [I]

`200 {rights: [{executor, right, n, lease_expires_ms?}]}`: every right currently held under that
worker string. It returns no view and observes nothing (it is not a refresh, K4). Its use is
recovery: after an acquire whose result is unknown, the Worker lists its rights and releases any it
does not know of. It does not wait for an acquire still being applied, so it can miss a right a
delayed acquire issues later. Such a right is never renewed and ends by its lease. An unleased
one stays held until an admin revoke, a restore or the start rule (`worker.md` §4.2a).

### 3.5 `GET /v1/engine/commits/{right}/{n}` — commit outcome [I, `architecture.md` §3.8]

`200` with one of, read in one consistent snapshot:

- `{"status": "applied", "record", "generation"}` — in the retained journal;
- `{"status": "rolled_back", "record", "generation"}` — applied, then removed by a restore;
- `{"status": "beyond_retention", "horizon"}` — the answer needs records or receipts a forget
  deleted ([`engine.md`](engine.md) §3.7, §8). Known once, no longer answerable; never a sign that
  the commit was not applied. A Worker does not resend the commit as new: it ends the activation
  (releases the right if it still holds it), and the executor is offered again from its committed
  state.
- `{"status": "not_applied", "possible": bool}` — `possible` is true iff the right is held at a
  number `≤ n` now. For an issued right, `possible: false` is final: `(right, n)` can never be
  applied (the right is not held and is never reissued, D-2, D-3). A right not yet issued is also
  answered `possible: false`; a conforming Worker never asks about one.

### 3.6 `GET /v1/engine/inputs?executor=&worker=&right=` — pending inputs [I, K4]

Requires the right `(worker, right)` held (`409 stale_right`). `200 {inputs: [{id, input, submitted_ms}]}`
oldest first. Reading changes nothing.

### 3.7 `POST /v1/engine/outputs` — output of an exposed executor [I, K4]

Request `{executor, worker, right, key, output}`. In one transaction: the right `(worker, right)` is
checked (`409 stale_right`) and the output recorded. `200 {stored: bool}` — `false` when an output
with that `(executor, key)` already exists (the first is kept). This is the outbox's interface
contract only. It is not a guarantee about external effects: a Worker may act on other systems
directly, the Engine cannot control that, and neither revoke nor restore undoes an effect (K4).
Outputs are not state; a restore does not take them back.

## 4. External API [K4, SEM S6; I]

The outside world owns no endpoint (K4); it addresses an executor the deployment exposes under an
alias (`/v1/admin/exposure`, or `PUT /v1/exposure/{alias}` below). An alias's token is the deployment's
credential for that alias, not a user's identity: whoever holds it reads all the exposed executor's data and submits
any input. Users, sessions and per-user rights are a system's own (SEL's gateway and sessions, or an application's).

- `PUT /v1/exposure/{alias}` `{executor, worker, right}` → `204`, with the exposure token
  (`exposure_token_file`, optional: for a gateway that exposes executors it does not administer): binds the alias to the executor only if
  `(worker, right)` is its current right (`409 stale_right`) and the alias is unbound or already
  bound to it, and the executor has no other alias (`409 alias_in_use`). One write transaction. It
  never rebinds or unbinds; nothing else accepts this token.

- `POST /v1/external/{alias}/inputs` `{input, expected_generation?}` → `202 {id}`. The input waits
  outside the model until a commit takes it in; if no commit does (Worker failure, lost right), it
  is not in the system (K4). With `expected_generation` the input is fenced
  ([`engine.md`](engine.md) §13): at another generation `409 generation_changed {generation}` and
  nothing is stored; after a restore it is never offered or taken.
- `GET /v1/external/{alias}/inputs/{id}` → `{"status": "pending"}` | `{"status": "committed",
  "record", "generation"}` | `{"status": "rolled_back", "record", "generation"}`. `committed`
  confirms that the commit was applied, not that it is irreversible (K4). `{"status":
  "beyond_retention", "horizon"}`: the input was taken by a record a forget deleted, or reclaimed
  with it; whether that record was later rolled back is no longer answerable. `{"status": "fenced",
  "generation"}`: fenced to that generation, which a restore ended; it will never be taken. A rolled-back or fenced input is not
  offered again (policy, `architecture.md` §3.9); the client may resubmit.
- `GET /v1/external/{alias}/outputs?after=<seq>&limit=` → `{outputs: [{seq, key, output,
  posted_ms}]}` in posting order.
- `POST /v1/external/{alias}/outputs/ack` `{through}` → `200 {deleted}`: the reader acknowledges
  the outputs with `seq ≤ through`: their bodies are deleted and they are listed no more
  (`engine.md` §13); `deleted` counts those newly acknowledged. Their keys stay, so a Worker that
  posts an acknowledged key again is answered `stored: false`. Unacknowledged outputs are kept,
  whatever restores and forgets happen.
- `GET /v1/external/{alias}/data` → `200 {generation, journal_length, data}`: the committed data
  of the executor the alias is bound to, read in one transaction (K4 egress by observing committed
  data); `404 unknown_alias`; `410 ended` once the executor has ended. A read: no transition, no
  effect on executability; a later restore can roll back what was observed. Nothing else of the
  executor is returned. The program decides what its data holds: a program whose data users read
  keeps there only what they may see.
- **No exactly-once.** Marking records that an input id was listed by at most one applied commit;
  it does not prevent a program from repeating an input's effect, and an output may be produced
  again after a failure (once per key). Programs that need more state it in their own contracts
  (K4, C3.7).

## 5. Admin API

| Operation | Meaning | Formal |
|---|---|---|
| `POST /v1/admin/revoke` `{executor, right?}` → `204` | ends the executor's right, if any; with `right`, only if it is that one | D6 revoke |
| `POST /v1/admin/restore` `{prefix, expected_generation?}` → `200 {generation, journal_length}` | with `expected_generation`, the generation is that one (`409 generation_changed {generation}`, checked in the restore's transaction); `0 ≤ prefix ≤ |J|` (`422 bad_prefix`); replays `M0` with the first `prefix` records, generation + 1, ends every right, keeps issued rights; `prefix < horizon`: `422 beyond_retention {horizon}`, nothing happened | D6 restore, E6, D13 |
| `POST /v1/admin/forget` `{before, expected_generation}` → `200 {horizon, generation, journal_length}` | moves the horizon to `before` if it is higher: every point below it is forgotten, the records at or below it, the receipts below `x_floor` and the inputs those records took are deleted; restores to points below the horizon are refused from then on ([`engine.md`](engine.md) §3.7). `expected_generation` is required: the generation in which `before` was chosen. At any other (`409 generation_changed {generation}`) nothing is forgotten: after a restore the same index names another history. `before > |J|`: `422 bad_prefix`. A repeated request changes nothing more. **Irreversible**: only a backup taken before keeps the forgotten records | D13 forget, D-R5 |
| `PUT /v1/admin/exposure/{alias}` `{executor}` / `DELETE` | bind / unbind an alias | K4 exposure (configuration) |
| `GET /v1/admin/exposure` → `{generation, exposure: [{alias, executor}…]}` | every bound alias, ascending by alias, read in one transaction; an alias stays bound to an executor that ended | K4 exposure (configuration) |
| `GET /v1/admin/executable` | `Executable_DEM` and executors executable with a right held | E12.3, D12 |
| `GET /v1/admin/journal?from=&limit=` | `from ≤ horizon` with `horizon > 0`: `422 beyond_retention {horizon}`; records: index, generation, actor, realized steps, declared context; at most `limit` records and at most 16 MiB of steps and declarations plus one record, so a page can be shorter than `limit`: read on from its last index plus one | E3 |
| `GET /v1/admin/executors`, `/channels`, `/rights` | live executors `{"executors": [{"executor", "data", "executable"}]}`, channels `{"channels": [{"name", "ref", "plus": {"owner", "h"}, "minus": {"owner", "h"}}]}` (the sides named as in `M0`, §6; the snapshot's are `+` and `-`), rights (all, or one worker's with `?worker=`), so an operator can find and revoke rights, unleased ones included | — |
| `GET /v1/admin/worker-credentials` → `{unrestricted_token, quiesced, credentials: [{name, token_sha256, classes?, state, added_ms, disabled_ms?, rights}…]}` | every Worker credential, ascending by name, read in one transaction, with the rights held under it; `unrestricted_token`: this server accepts the `worker_token_file` token; `quiesced`: every credential disabled and no unrestricted token (§2.1) | — (access control) |
| `POST /v1/admin/worker-credentials` `{name, token_sha256, classes?}` → `201` / `200` the credential | adds an enabled credential: `name` 1 to 64 characters without `/`, `token_sha256` the token's SHA-256 in hex, `classes` 1 to 64 texts of 1 to 256 bytes (refused with the classifier `none`). A name or digest of any existing credential, enabled or disabled, or the unrestricted token's digest: `409 exists`; the same request again: `200`, the existing credential, whatever its state. Repeat it after `outcome_unknown` | — |
| `POST /v1/admin/worker-credentials/{name}/disable` → `200 {credential, revoked: [{executor, right}…]}` | disables it, permanently, and revokes every right acquired under it, in one transaction; a repeat changes nothing and revokes nothing; unknown name: `404 unknown_credential`. Repeat it after `outcome_unknown` | D6 revoke for each right |
| `POST /v1/admin/worker-credentials/disable-all` → `200 {disabled: [name…], revoked}` | the recovery step after the store was replaced by a backup (engine.md §18): disables every enabled credential and revokes their rights, in one transaction. Repeat it after `outcome_unknown` | D6 revoke for each right |
| `GET /v1/admin/snapshot` | the logical snapshot ([`engine.md`](engine.md) §14); `413 too_large` when its journal is over 64 MiB (read it by pages) | — |
| `GET /v1/admin/snapshot?prefix=i` → `{generation, journal_length, prefix, executors, channels}` | the executors and channels of `Replay(M0, J≤i)`, as a restore to `i` would make them, written nowhere; the current generation and journal length; `horizon ≤ i ≤ |J|` (`422 bad_prefix`, `422 beyond_retention {horizon}`). No rights, leases, `issued` or `executable`: the journal does not determine them. Records: `/v1/admin/journal` | E5 |

Inspection is for operators and tests; it is never an observation for programs (D-O). Who may
restore is the deployment's access control (E6).

## 6. Initial configuration

Not an API operation: `entelia-server init --state <file> --initial <m0.json>` creates the store
from any valid `M0` (K5): `{"executors": [{"id": k, "data": payload}], "channels": [{"id": k,
"plus": {"owner": k, "payload": P}, "minus": {"owner": k, "payload": P}}], "exposure": {alias:
k}}`, with executors `gen:k` and channels `init(k)` ([`engine.md`](engine.md) §12). The Core
bootstrap `{u, Root}` is one such `M0`, built after the integration gate
([`milestone-1.md`](../plans/milestone-1.md#after-milestone-1-the-integration-gate)).

## 7. Correspondence

| API | Formal | Lean |
|---|---|---|
| acquire | D6 acquire, D12 | `DEMStep.acquire` |
| commit (non-empty) | D6 commit, D5, K3.1 | `DEMStep.commit`, `CEMStep`, `PrescribedNames` |
| commit `[]` | D6 empty commit, D12, E12.3 | `DEMStep.commitEmpty` |
| release | D6 release | `DEMStep.release` |
| revoke, lease expiry | D6 revoke | `DEMStep.revoke` |
| restore | D6 restore, E6, D13 | `DEMStep.restore`, `Restorable` |
| forget | D13 forget, D-R5 | `DEMStep.forget`, `horizon_advance` |
| local steps | D3 | `LocalStep`, `LocalExecution`, `LocalExecutionAtCount` |
| view | D2 | `LocalView` |
| identities | E4.1 | `ExecutorIdentity` |
| allocation and canonical names | K3.1, K3.2 | `PrescribedNames`, `CanonicalNames` |
| offers, executable listing | E12.3, E12.5, D12 | `Executable` |
| outcome, heartbeat, inputs, outputs, exposure | outside the model (K4; `architecture.md` §3) | — |

## 8. Deliberately absent

Engine operations for management (K6); view refresh (K4); type routing or message interpretation
(K4, C7); optimistic-concurrency rejection (D-T); exactly-once external effects (K4, C3.7);
authentication as a program contract (C3.4).
