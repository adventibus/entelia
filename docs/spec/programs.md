# Production Core and SEL programs

**Status:** Phase 0 draft of [`plans/milestone-2.md`](../plans/milestone-2.md) (integration gate,
condition 4), for maintainer approval. Formal baseline `entelia-formal` `v0.1.1` (`157f1ae`):
`core.md` C3–C7, C9, C11 and `sel.md` SEL1–SEL19. Review and decisions D1–D10:
[`integration-review.md`](integration-review.md). Security obligations: [`security.md`](security.md).
User-facing integration: [`user-api.md`](user-api.md). Supersedes [`core-protocol.md`](core-protocol.md).

Labels: **[F]** formal (cited, never restated as a new rule), **[I]** implementation choice.

## 1. Package architecture [I, D1]

One Python distribution, `entelia-std`, in `programs/python/`, depending only on the SDK
distribution `entelia` (Level 2 `StandardProgram`, the Worker runtime, `codec`, `wire`). It knows
no Worker identity, no physical placement and nothing of `entelia-app`.

| Package | Content | Formal |
|---|---|---|
| `entelia_std.protocol` | the message envelope, requests and results of every standard program, endpoint references, keys | C3.4, C3.5, C6.1, SEL3 |
| `entelia_std.base` | the shared program parts: RegistryRef and environment acceptance, the caller (keys, outstanding calls), the service (intake, acceptance, replies), the Tool record | C6.1, SEL3, SEL4 |
| `entelia_std.core` | `Registry` (Generic Registry; Root is an instance), `Provider` (Generic Provider), `User` (C11.1), `bootstrap` (`M0` of C7) | C4–C7, C11 |
| `entelia_std.sel` | standard registry protocols (in `Registry`), `ConfiguredProvider`, `SessionProvider`, `UserExecutor`, `AuthService`, `UserInteraction`, `Workspace`, `Sandbox`, described `ToolService` (Model, native, MCP), `Agent`, `standard` (SEL18 configuration) | SEL2–SEL19 |
| `entelia_std.sel.adapters` | external interfaces ($\mathcal F$): `Authenticator` (Auth), `Policy` (Allow), `CredentialVault`, `Model`, `McpClient`, `Storage`, `Runtime`, `Harness`; one local implementation of each | C3.7 |
| `entelia_std.gateway` | the user-facing gateway ([`user-api.md`](user-api.md)); outside the model, never commits | K4, SEL7.3, SEL21.4 |
| `entelia_std.checks` | contract checkers over committed histories (T0–T3, W0–W3, I0–I4, A1–A2, R-1, R-3, SEL-14, `TableGranted`), used by tests and demos through admin inspection | SEL20–SEL22 |

**Independence.** Every program is an ordinary Standard Program (C9): a developer can replace any
of them with one written in any language that speaks §3. Interoperability rests on §3 only; the
Python classes are one implementation.

**Hosting.** `entelia_std.serve(engine, programs, adapters)` returns an SDK `Worker` hosting the
given programs with their adapters bound. Which Worker hosts which type is deployment
configuration; nothing in the programs depends on it.

## 2. SDK interfaces for independently developed programs [I]

The library adds no execution model: a standard program is a `StandardProgram` whose state is a
map, with these reusable parts.

| Part | What it gives a program | Contract it carries |
|---|---|---|
| `Env` | RegistryRef `Self` / `Endpoint(e)` / `Pending(h)` in data; the acceptance handler for `env(d)`; `rest` while pending | C6.1 child's side |
| `Caller` | `call(ex, ep, q) → κ` with κ from a counter in data; outstanding calls `(ep, κ) → q`; `on_reply` matching a reply to its own call only | SEL3 caller discipline (key uniqueness on a channel, restores included) |
| `Service` | intake of `call(κ, q)` through any owned end, `accept(view, x, end, q)` as $\operatorname{Acc}$, work queue, reply writing with the request echoed | C3.4 X1 / SEL3 keyed grounding: an ok-reply only from a commit after an accepted read of its call through the same end |
| `ToolRecord` | `rec[(end, κ)]` with `intent(q)` / `done(q, r)`, the $H_{\mathrm{NR}}$ rule (§6.2), repeated replies from the record | SEL4 T0–T3 |
| `Requester` | provision, receive the handover end, deliver `env` once (inheritance, Self, framing, substitution) | C6.1 E3, H1–H2 |
| `Outbox` | committed items keyed by request key, with their observers | SEL7.3 egress, SEL21.4 |

A program written without these parts is equally standard if its committed histories meet the
contracts; `entelia_std.checks` checks them on any program's history.

## 3. Protocol and encoding [I, D2, D3]

Program data and messages are deterministic CBOR (`architecture.md` §3.7). Every message is a map
with a text field `"p"`. An endpoint reference is `Endpoint.to_json()` (`{"chan": name, "sign":
"+"|"-"}` with the actual, canonical name); naming an endpoint transfers nothing (C3.3), so a
message naming an endpoint it hands over is written in the commit that transfers it.

### 3.1 Envelope

| Message | Meaning | Formal |
|---|---|---|
| `{"p":"call","key":κ,"req":q}` | a request `q` with the caller's key κ (text or integer) | SEL3 `call(κ,q)`; C3.1 request |
| `{"p":"reply","key":κ,"req":q,"out":o}` | the answer to the call with key κ; `o` is `{"ok": r}`, `{"refused": why}` or `{"uncertain": null}` | SEL3 `reply(κ,out)`; C3.4 `ans(v) = (call(κ,q), ok(r) | refused)` |
| `{"p":"stop"}` | the writer asks the reader to end itself | C3.5 X2 |
| `{"p":"env","ep":d}` | environment delivery on a handover end | C6.1 E3 |
| `{"p":"member"}`, `{"p":"leave"}` | member notice / leave notice through the environment endpoint | SEL5.4 |
| `{"p":"give","ep":e,"as":role}` | a notice naming an endpoint transferred in the same commit, with the role it is given for (`"workspace"`, `"delegation"`, …) | C3.3 (a name, no authority) |
| `{"p":"offer"/"consent"/"moved","mig":μ,"ep":ē}` | member migration between registries | SEL5.5 |
| `{"p":"prompt",...}`, `{"p":"respond",...}` | User Interaction delegation (§10) | SEL10 |

`q` is a map with a text field `"op"`. **A reply carries the request it answers**: Core's `ans` is a
function of the reply alone (X1), and SEL's association by key holds on the history (SEL-4).
**Refusals are not ok-replies**: keyed grounding and X1 constrain only `ok`; `refused` and
`uncertain` carry no claim. An ok-result that names an endpoint transfers it to the caller in the
replying commit, over the end the call was read through.

### 3.2 Keys, retries and conflicts

- **Key uniqueness (SEL3).** A conforming caller never reuses a key on a channel. `Caller` keys are
  integers from a counter in the caller's committed data; a restore rolls the counter back with
  the writes it numbered, so uniqueness holds of every retained journal.
- **External keys** come from the client through the gateway (text, `[A-Za-z0-9._:-]{1,128}`)
  and are scoped to one User executor (SEL7.3, I2).
- **Retry** with the same key and an equal request: a Tool repeats its recorded result (T1) or,
  for an open intent in another activation, answers `uncertain` (T3); the User executor exposes the
  recorded status and dispatches nothing (I2).
- **Conflict**: the same key with a different request is refused (`{"refused":"conflict"}`) and
  changes no record (T0, I2).
- **After `uncertain`** a caller that still wants the effect retries with a **new** key; the library
  never retries a non-repeatable call under the old key.

### 3.3 Requests of the standard programs

| Program | `op` | Arguments | ok-result | Formal |
|---|---|---|---|---|
| Registry | `create` | `name, type, def, desc?` | `{}` | C5.1 Create (E0/E1), SEL5.2 |
| | `register` | `name, ep, desc?` (the endpoint transferred with the call) | `{}` | C5.1, SEL5.2 |
| | `unregister` | `name` | `{}` | C5.1 |
| | `lookup` | `name` | `{"ep": g}` | C5.2(3) fresh binding |
| | `resolve` | `name, budget` | `{"ep": g}` | SEL5.3 |
| | `list` | `filter` (`{"prefix"?, "kind"?}`) | `{"entries": [[n, δ or null]…]}` | SEL8 D1 |
| | `members` | — | `{"members": [ref…]}` | SEL5.2 |
| | `grantAdmin` | — | `{"ep": e}` | SEL5.2, SEL-14 |
| | `migrateOut` | `ep, via` | `{}` | SEL5.5 |
| Provider, configured provider | `prov` | `type, def` | `{"ep": g}` (handover) | C4.1, SEL6 |
| Tool (any) | `invoke` | `operation, input` | `{"result": r}` | SEL4, SEL15 |
| Workspace | `invoke` (`read`, `write`, `list`, `stat`, `delete`), `narrow`, `attach` | `path, data` / `scope` | result / `{"ep": ē}` / `{"credential": k}` | SEL11, SEL15 |
| Sandbox | `invoke` (`run`) | `argv, cwd` | `{"exit", "stdout", "stderr"}` | SEL12 |
| Auth Service | `authenticate`, `authorize`, `validateDelegation`, `acquireCredential`, `resolveAuthorization`, `refreshCredential` | as SEL9 | as SEL9 | SEL9 |
| User Interaction | `ask` | `question, responders, observers` | `{"answer": r, "by": u}` | SEL10 |
| Agent | `task` | `input` | `{"result": r}` | SEL13 A2 |
| Session Provider (external input) | `createSession` | `assertion, session` | — (no answer; external) | SEL7.2 |
| User executor (external input) | `task`, `respond`, `delegate`, `list`, `lookup` | `key, assertion, …` | recorded in the outbox | SEL7.3 |

Descriptions δ are maps `{"kind", "interface", "text", "operations"?}`; `operations` maps an
operation name to `{"input": schema, "output": schema}` in the restricted JSON-schema subset of
`entelia_std.protocol.schema` (types, required fields, enums) [I].

## 4. Core library [F: C4–C7, C11]

### 4.1 Generic Provider (`Provider`)

- **State:** `policy` parameters (allowed types and their initial states, grants by name), the
  pending work, RegistryRef (if it uses one).
- **Provisioning commit** exactly C4.1: `comp; spawn` (the spawn end kept), for each grant `k`
  `dup` across `k` then `xfer` of the new end over `q`, and for a channel request `dup` across `q`,
  `xfer` of `g` over `ρ`, and the reply `ok {"ep": g}`. Every `xfer` moves an endpoint allocated
  earlier in the same commit (V-0).
- **Refusal:** a commit that reads, computes and replies `refused`; it transfers nothing.
- **External requests** (`ρ = ext`): the request is external input; no handover; E0–E2 only.
- **Environment clause:** E0, E2 or E3 by the policy, recorded in $s_0$ under canonical names.

### 4.2 Generic Registry (`Registry`), Root

- **State:** `D` (name → owned endpoint, distinct names), `Res`, RegistryRef, the provider part,
  pending work, and the SEL5.2 fields (§5) — empty or off for the Core instance.
- **Allow** at intake (a parameter: per op, the ends it is accepted through); effect conditions at
  the transition (C5.1 "when conditions are evaluated"); failed work is refused.
- **Lookup** is a `dup` across `D(n)` and the `xfer` of the new end over the request's end, with the
  reply in the same commit (C5.2(3)).
- **Root** (C5.1, C11.2): `Allow_r` admits `create`, `register`, `unregister` only through `e₀⁻`,
  `lookup`, `resolve`, `list` through any end; `Res = {e₀⁻}`; RegistryRef `Self`; `Mgmt = {e₀⁻}`.
- **R-2.** The standard registry never returns, closes or transfers a designated endpoint; it has
  no ending path. A deployment that needs one writes an extension (C5.1 R-2 scope).

### 4.3 Environments

`Env` implements C6.1's acceptance clause; `Requester` implements the E3 delivery rows and keeps
H1–H2 (it holds `g` until it delivers, and writes exactly one `env` on `g`). A child created with
`Pending(h)` rests until its delivery arrives (C6.1 "Rest").

### 4.4 User (C11.1) and bootstrap (C7)

- **User `u`:** exposed under the alias `admin`; its external inputs are `{"op":"send","to":"root",
  "key", "req": q}`: a call on `e₀⁺` with the administrator's key; the replies it reads go to its
  outbox (G1 makes them observable). It never transfers `e₀⁺` and never rests while it may get
  input. `H_admin` is the deployment's control of the `admin` alias credential (`architecture.md`
  §3.11).
- **`M0`** (`entelia_std.core.bootstrap.m0()`): executors `u`, `Root`; channel `e₀` with `e₀⁺` at
  `u`, `e₀⁻` at Root, empty payloads; exposure `{"admin": u}`. Written to the JSON
  `entelia-server init --initial` takes (`api.md` §6).

## 5. Standard registry protocols [F: SEL5, SEL8]

One program with Core's part (D4). Parameters: `Allow` per op, `Fwd(view, end, name)`,
`MigAllow(view, end)`, `Mgmt₀`.

- **Admin ends** (SEL5.2): `register`, `unregister`, `create`, `members`, `grantAdmin`,
  `migrateOut` only through an end in `Mgmt`. `grantAdmin` dups across the request's end and adds
  the registry's new end to `Mgmt`. **Effect obligation:** every change of `D`, `Δ`, `Mgmt`, `M` is
  an accepted request's effect in that commit or one of (m1)–(m3).
- **Descriptions and listing** (SEL8): `Δ` alongside `D`; `list` replies with every `(n, Δ⊥(n))` of
  the committed table at the end of the replying commit that matches the filter — sound and complete
  (D1). Listing grants nothing.
- **Resolution** (SEL5.3): local first (a local refusal is final); otherwise, with `budget > 0`, an
  `Endpoint(d)` environment it owns and `Fwd`, **one** forward `call(κ', resolve(n, budget−1))`
  through `d` in the commit that reads the request, `F[κ'] = (end, κ)`; an upstream ok-reply for
  κ' ∈ `F` passes its endpoint down by `xfer` over the requester's end; replies for keys not in `F`
  are ignored. Never more than `budget` forwards per request; no completion claimed (SEL-11 (a)).
- **Member records** (SEL5.4): added on reading `member` through `d̄`; removed by (m1), (m2) on
  `leave`, or Detach. Standard programs that accept an environment write `member` after acceptance
  and `leave` before giving up `d`.
- **Member migration** (SEL5.5): `migrateOut` → `offer(μ, ē)` with μ the name of a channel allocated
  (and closed) in that commit → `consent` by the target under `MigAllow` → Detach + Transfer in one
  commit after answering every accepted request of the member → `moved` → Attach. A registry member
  (its description's `kind` is `"registry"`) is refused.

## 6. Tool [F: SEL4, SEL15]

### 6.1 Record and contract

`rec[(end, κ)] ∈ {intent(q), done(q, r)}`, never removed (T0). A commit introduces `done` only on
an `(s, q, s', r) ∈ F_T` it computed (T2; for the non-repeatable class, from an `intent(q)` in its
view), writes `reply ok r` only from the record (T1), and `uncertain` only for an open intent (T3).
Repeated calls with the same key and request get the recorded reply; with another request,
`refused: conflict`.

### 6.2 Invocation rule ($H_{\mathrm{NR}}$) [I, D8]

- **read-only, idempotent:** invoke in the commit that reads the call; record `done` and reply in
  that commit.
- **deduplicated:** as idempotent, passing the idempotency key `(spawn channel name, end, κ)` —
  the spawn channel's name is the Tool's creation identity, never reallocated (G3).
- **non-repeatable:** commit 1 reads the call and records `intent(q)` together with the right `x`
  of that commit (`ex.x`, an allocation-name component visible to programs, K3.1). A later commit
  invokes the external function **only if** its own right is that `x` (same activation, rights are
  never reissued, D-2) and records `done`. Any other activation that finds the intent open answers
  `uncertain` (T3) and never invokes (H_NR items 3–4). At most one invocation per introducing
  commit: the program invokes while computing exactly one commit, and an activation whose commit
  fails is over.
- **Asynchronous pattern** (SEL17, optional): an adapter may return a durable reference instead of
  a result; it is committed in `s`, and any later activation completes it by observing the
  reference.

### 6.3 Described Tools

A Tool's description declares its operations with input and output schemas (SEL15). The service
accepts only calls of a declared operation whose input satisfies $\mathrm{In}_o$ and introduces
only results satisfying $\mathrm{Out}_o$ (description soundness (i), (ii)); a result that fails
$\mathrm{Out}_o$ is not recorded, and the call is answered `uncertain` if an intent is open,
otherwise `refused`. Model, native tools, MCP and Sandbox are described Tools with different
adapters (SEL18).

## 7. Configured provisioning [F: SEL6]

`ConfiguredProvider(types, init, ok)`: `prov(τ, def)` is accepted iff `τ ∈ types` and
`ok(view, τ, def, G)`; the child's initial state is `init[τ](def, N)` built from the names the
commit allocates (`InitLinked`): its spawn end, its access ends in grant order, its handover end.
The environment is E3 (`Pending(h)`) for children that use one (Agents), none for services.
Grants are the provider's own endpoints chosen by name from its configuration.

## 8. Session Provider and User executor [F: SEL7]

### 8.1 Session Provider

- **Data:** `D_SP` (name → its own endpoint), `Δ_SP`, the User Provider endpoint, `Fwd` and
  `Allow` configuration names; fixed at creation (SEL7.2).
- **Entry:** external input `createSession {assertion, session}` (the gateway's) or a channel call.
  The assertion is verified in Compute by the `Authenticator` adapter ($\operatorname{Auth}$) and
  `Allow(u, c, createSession)` by the `Policy` adapter; otherwise the input is dropped.
- **Provisioning commit:** `A(u, c, Λ)` = allowed names whose endpoint it owns; spawn `R` (a
  standard registry with E0, `Mgmt₀ = {e⁻}`) with one grant per distinct endpoint of `A` and the
  table `T(n) = f_{D_SP(n)}` (`TableGranted`, `AdminInitial`).
- **Initialization steps 2–6** as SEL7.2: request a User executor from the User Provider with
  `u₀ = u`, the session id and RegistryRef `Pending`; deliver `U`'s environment by substitution
  across `e⁺`; transfer `e⁺` to `U`; transfer `g` over itself to `U`; keep nothing.

### 8.2 User executor `U`

- **Data:** `u₀`, session id, delegations `Del`, the ingress record `key → Accepted(q) |
  Dispatched(q, receipt)`, routes `target → endpoint`, outstanding calls, the outbox, its admin end,
  RegistryRef.
- **Ingress** (I0–I2): an input is admitted only with `BoundAuthorized_{u₀,Del}` evaluated by the
  adapters on the assertion; the committed record keeps the verified principal and the request,
  **never the assertion** ([`security.md`](security.md) §2). A repeated key with an equal request
  commits nothing new; with a different request it records nothing and the gateway reports a
  conflict from the unchanged record (I2).
- **Dispatch** (I1, I3, I4): a target not yet routed is resolved by a keyed `resolve` call to `R`;
  the route is added only from that reply; then one dispatch write per key, in the commit that
  changes `Accepted` to `Dispatched`. `task` provisions an Agent through the resolved provider (E3,
  inheritance from `R`) and sends `task` to it; `respond` writes through the recorded delegation
  end of the User Interaction service; `lookup`/`list` are calls to `R`.
- **Egress:** replies it reads are recorded in the outbox under the original key with observers
  `{u₀} ∪ {u : (u, σ) ∈ Del, read ∈ σ}`; prompts from User Interaction services likewise.
  Observation is the gateway's read of this committed data ([`user-api.md`](user-api.md) §3).
- **Exposure:** the Worker hosting `U` binds the alias `session.<id>` to `U` on its first
  acquisition, with the exposure credential (G2). `U` never rests while it may receive input (K4).

## 9. Auth Service and credential mediation [F: SEL9]

A Tool (read-only for `authenticate`/`authorize`/`validateDelegation`; non-repeatable for
`acquireCredential`, `resolveAuthorization`, `refreshCredential`). Results are SEL2's relations
evaluated by the adapters. `acquireCredential(u, r, σ)` returns a **reference** ι registered in the
`CredentialVault` adapter; the secret stays in the vault. Consumers follow SEL9's linking
discipline: authenticate the credential carried by the request they serve, then authorize with the
returned `(u, c)`. A consumer that needs the secret (the MCP adapter's Worker) resolves ι in the
vault, outside the model.

## 10. User Interaction [F: SEL10]

A Tool, non-repeatable class, whose "invocation" is accepted input. `ask(q, A, Obs)` records
`intent` with identity ι = the name of a channel allocated and closed in that commit, and writes a
`prompt {iota, question, observers}` through every delegation end it holds for a User executor of a
responder. A `respond {iota, answer, by}` read through a delegation end, from a `U` that committed it
under `BoundAuthorized` for `by ∈ A`, resolves a pending ι once (`done`, then `reply ok` to the
asker); later responses get the recorded resolution or are refused. Delegation ends are granted at
the service's creation by its provider (the session's `U` holds the other end).

## 11. Workspace, attachment, Sandbox [F: SEL11, SEL12]

- **Workspace service:** a Tool with a scope record `end → scope`; scopes are `(prefix, mode)`
  with `mode ∈ {r, rw}`, `σ' ⊑ σ` iff `σ'.prefix` extends `σ.prefix` and `σ'.mode ≤ σ.mode`;
  `within(o, σ)` checks path and mode (scope compatibility holds by construction). Initial scope
  `{h ↦ σ₀}` on the handover end (`InitLinked`). `narrow(σ')` dups across the caller's end and
  records the new service end's scope (W1); operations and `attach` only through an end with a
  recorded scope (W2, W3, fail-closed). Storage is the `Storage` adapter ($H_W$).
- **Attachment:** `attach(σ')` issues a credential `k` for `(w, σ')` from the `Storage` adapter as a
  Tool result; a Sandbox configures its runtime only with credentials read in such replies
  ($H_K$).
- **Sandbox:** a described Tool whose `run` executes in the `Runtime` adapter configured with its
  attached credentials. The local runtime runs commands in a scratch directory with the attached
  workspace prefix mapped in; **it is not an isolation boundary** ($H_S$ is not met by it, and
  nothing claims it).

## 12. Model and MCP [F: SEL15, SEL16, SEL18]

- **Model:** a described read-only Tool; operation `complete {messages} → {text}`; the adapter is
  the `Model` interface; the library ships `ScriptedModel` (deterministic, for tests). A long-lived
  Model service is invoked by keyed calls over a kept binding (SEL16).
- **MCP adapter:** a described Tool whose operations are the MCP server's advertised tools
  (`tools/list` at the service's creation, recorded as its description) and whose results are
  `tools/call` results ($H_{\mathrm{MCP}}$); the `McpClient` speaks MCP over stdio. A call needing
  credentials carries a reference ι; the adapter's Worker resolves it in the vault.

## 13. Agent [F: SEL13, SEL14, SEL17]

- **State:** work state `h` (transcript, plan, pending calls), program data `x` (RegistryRef,
  pending inputs, caller keys).
- **Contract:** every commit is advancing (one harness step `(h, ι) ↦ (h', o)` with `o` exactly its
  outputs) or stuttering (`h' = h`) (A1); a task reply only from an advancing commit whose step
  outputs it (A2); calls by the caller discipline (A3).
- **Pure** (SEL14): no external input type; the harness makes no external call — model inference,
  files, commands, user questions and credentials are keyed calls to services resolved through the
  environment; their replies are the next step's inputs ($P_{\mathrm{step}}$, D9).
- **Default harness:** a tool loop driven by the Model service: each step sends the transcript to
  the Model, and the model's structured answer is either a tool call (`{"call": name, "operation",
  "input"}`) or a final answer. Any harness meeting the adapter interface may replace it.

## 14. Standard configuration [F: SEL18]

`entelia_std.sel.standard.configure(admin_client, spec)` builds the configuration from `{u, Root}` by
ordinary commits through `u`: Root creates the providers and long-lived services named in `spec`
(E1); an installer provider looks up the names the Session Provider needs and provisions it with
those grants and `D_SP`; the Session Provider's Worker exposes it as `sessions`. The `spec` is a
deployment file (types, names, descriptions, policies), never committed secrets.

## 15. Verification [I]

Focused tests per program on a real server (SDK harness), the contract checkers of
`entelia_std.checks` applied to the committed histories after every scenario, the existing
independent history verification of Milestone 1, and the end-to-end acceptance scenarios of
[`milestone-2.md`](../plans/milestone-2.md). No refinement proof of the implementation is claimed.
