# Core semantic realization

**Status:** draft for Phase 8 (completed before Phase 8 starts; reviewed with it). Requirement:
[`milestone-1.md`](../plans/milestone-1.md), acceptance criteria 13–15 and Phase 8. Formal
baseline: `entelia-formal` `v0.1.0` (`9d3b2d1`), `spec/core.md` C3–C11 and `lean/Entelia/Core/`.

## 1. Purpose and what is claimed

Milestone 1 shows that the execution infrastructure, unchanged, realizes the compositional
execution environments of Entelia-Core. Programs written with the Python SDK — the **semantic
witnesses** of §3 — discover, create, connect and configure one another, through ordinary local
executions only, on the real Engine, SQLite Store, HTTP API and Worker runtime; and the meaning of
what they built survives Worker replacement, failures and restore.

Every scenario is checked twice (`verification.md` §9a):

- **Logical (Engine):** the independent oracle replays the journal and agrees with the Engine's
  logical snapshot after every transition; the history is a legal CEM history.
- **Program-level (Core):** assertions on the composition the witnesses built — who owns which
  endpoint, which registry a program uses, which entries a registry holds, which requests were
  answered or refused — stated in §5 per scenario and traced to Core in §6.

The first does not imply the second: a correct Engine runs non-conforming programs faithfully.

**Claimed:** under the formal hypotheses each scenario names (conformance of the witnesses,
CanonicalNames, the delivery and acceptance hypotheses H1–H3, retention R-2/V-0 derived for the
non-ending commits of the Generic programs, PeerRetained where R-5′ is used), the infrastructure realizes the Core
contract or theorem traced to it, on the executions the scenario produces. **Not claimed:** that
the implementation refines the formal model, that the witnesses are proved conforming (they are
tested), or liveness (Core claims none: C4.1 refusal, C6.1 "no liveness", C9 P-7 resumption
without progress). Assertions about progress — a request is served, another Worker continues —
are checks of the Engine and the witnesses, labelled **[impl]**, and are not traced to Core.

**Boundary.** The witnesses and their message contract (§4) are test-only and non-normative. They
fix no production protocol, encoding, SDK library or SEL contract (Session, Authorization, Agent,
Tool, Workspace, Sandbox). Session-like environments (§5, scenario 7) are compositions of Core
registries and providers, not SEL Sessions. Delegated lookup through a parent registry (scenario
3) is a policy of one witness: Core does not include an upstream registry relation (C6.0, C12.5).
No scenario uses a program-specific Engine endpoint, a privileged executor or cross-executor state
access; the Engine sees only acquire, commit, release, heartbeat, outcome, revoke and restore,
and the External API's generic bookkeeping (exposure, input submission, outputs, `engine.md` §13).

## 2. Set-up

- **Initial configuration:** the C7 bootstrap, `M0 = {u, r}` with `e₀ = init(0)`, `o(e₀⁺) = u`,
  `o(e₀⁻) = r`, empty payloads; the External API exposes `u` (alias `user`). Scenarios that
  need more start from it and build the rest by executions (scenario 1 shows that they can).
  Scenarios 4 and 5 also expose a provider for external requests (`ρ = ext`): a deployment-level
  exposure (CEM K4) set through the generic exposure operation (`engine.md` §13), never a
  program-specific endpoint.
- **Names.** Allocations are canonical `alloc(x, n, i)` (CanonicalNames, K3.2). Assertions are
  structural (owners, counterparts, entries, references), never on particular names, since right
  numbers depend on scheduling.
- **Workers.** At least three Worker processes per scenario, any of which may run any witness; the
  scheduler (`fair`, and `random` in repeated runs) decides placement. No executor is bound to a
  Worker. One scenario family (11) adds a Worker written against the API alone.
- **Driving.** The test drives the system only from outside: External API inputs to exposed
  executors (`u`, and a provider in scenarios 4 and 5), admin operations (exposure, revoke,
  restore), and Worker process control (start, kill). Every other effect is a
  witness's local execution.
- **Observation.** Logical state through the admin inspection operations and the oracle; program
  state by decoding executors' data with the witnesses' state codecs (test side only).

## 3. Semantic witnesses

All are Standard Programs (C9) written with the SDK's Level 2 model, with explicit state, control
projection, handler and transition graphs, and the C9 runtime checks enabled. Each states the Core
contract it must satisfy; the Lean witness it follows is named where one exists.

| Witness | Program | Must satisfy | Follows |
|---|---|---|---|
| **User** `u` | turns external input items `send(r)` and `regVia(n, p)` into channel requests on `e₀⁺`; never transfers `e₀⁺`; never rests while external input may arrive | C11.1 (retention, provenance) | `Admin.lean` `userP` |
| **Registry** `Registry[Allow, Prov, Res]` | entries `D`, deferred work, RegistryRef, provider part; requests `create(n, k)`, `register(n, f)`, `unregister(n)`, `lookup(n)` through any owned endpoint; `Allow` at intake, effect conditions at the transition; failed work dropped with a `refused` answer | C5.1, contract R (C5.2) incl. `Consistent` (a designation is dropped before its endpoint is given away), R-1, R-3–R-5; R-2 and its provider part's contract P on non-ending commits | `Witness/Registry.lean` |
| **Root** | the Generic Registry instance of C5.1 with `Allow_r` (lookup through any endpoint; create, register, unregister only through `e₀⁻`), `Res = {e₀⁻}`, RegistryRef `Self` | C5.1 instance; for the revised Root only R-4 with `Allow_r` is a Core statement (additions through `e₀⁻`) | `Witness/Registry.lean` as instanced in Run A; `Admin.lean` `rootP` is legacy |
| **Provider** `Provider[Prov]` | provisioning commit of C4.1 (spawn with `s₀`; grants `G`; handover over `ρ`); external requests `ρ = ext` through a deployment exposure; environment clause E0, E2, E3 by policy; refusal transfers nothing; its ending path (return, `term`) is an extension outside Core | C4.1, contract P (C4.2), V-1–V-2′; V-0 on non-ending commits | `Witness/Provider.lean` |
| **Requester** | runs the composition unit C6.4: lookup, request, receive the handover end `g`, deliver an environment by one of the four rows (inheritance, Self, framing, substitution), then use the child | C6.1 E3 delivery, H1–H2 | Run C's requester |
| **Leaf service** | a typed service (echo with state) that may be created with any RegistryRef; accepts an environment by the acceptance clause; looks names up through its environment; returns ends with `xfer e e`; ends with `term` from a closed view | C6.1 child's side, H3; C3.6; K7; when registered, R-6's hypothesis (it never transfers the registered end's counterpart) | Run C's `B`, Run E's `X` |
| **Delegating registry** | a Registry that, on a local miss for `lookup(n)`, gives **no** answer to that lookup; its policy looks `n` up at its own environment registry and sends the endpoint it receives to the requester in a later commit as a witness-level `["forward", n, ref]` message | contract R and X1 for every answer it gives (it gives no ok-answer to a lookup it cannot serve itself, since forwarding a received end is not Core's lookup, C5.2(3)); not the Generic Registry, so R-2 is **not** claimed for it; the forwarding is outside contract R (C3.4 operation scope) | — (composition policy, C6.0, C12.5) |

Each witness's state codec, `Init_τ` check, graphs `Rh` and `Rt`, and invariants (entries owned,
names distinct, entries disjoint from `Res`; RegistryRef well formed) are part of the witness and
checked at run time by the SDK (C9 P-2, P-6).

## 4. Test-only message contract

Messages are program data in the SDK's default encoding (`sdk.md` §2). Endpoint references are `[channel name, sign]` in actual names; naming an endpoint
transfers nothing (C3.3).

| Message | Meaning |
|---|---|
| `["create", n, k]`, `["register", n, ref]`, `["unregister", n]`, `["lookup", n]` | registry requests (`Registry.Request`) |
| `["prov", k]` | provider request of kind `k` (`isRequest`) |
| `["ok", request, [ref…]]`, `["refused", request]` | answers: `ans(m) = (request, ok refs | refused)`. C3.4 fixes only that `ans` maps an answer to its request; embedding the whole request is this contract's encoding choice (`core-protocol.md`, non-normative, chooses another) |
| `["env", ref]` | environment delivery `env(d)` |
| `["stop"]` | Stop (C3.5); distinct from every answer and `env` (`StopDistinct`) |
| `["send", r]`, `["regVia", n, ref]` | external input items of `u` (C11.1) |
| `["forward", n, ref]` | the delegating registry's policy message (scenario 3); not an answer, outside contract R |
| anything else | service-level messages of leaf services |

What Core fixes and the witnesses reproduce exactly: multiset payloads without order or pairing
(C3.2); every ok-answer has an accepted read occurrence of its request in the same or an earlier
commit, and its effects in a commit between the two (inclusive), on the role's retained history,
for its own request class only (C3.4 X1, `AnswersGrounded`: an ordering by commit index, semantic
rather than causal); the step shapes of grants (`dup k f σ; xfer f q`), handover (`dup` across `q`, `xfer g`
over `ρ`), delivery rows (C6.1), lookup (fresh `dup` across the entry, `xfer` over `p`) and return
(`xfer e e`); exactly one `env` occurrence on `g` until acceptance (H2); the exact initial set of a
child (V-2). What the witnesses choose freely and nothing may depend on: the concrete encoding,
FIFO queues, sequence numbers, whether refusals are written, `Rest` policies.

## 5. Scenarios

Each scenario lists its assertions; "oracle" is implied for every one. `P(x)` is a program-level
assertion on decoded state or ownership; `F(x)` a failure injected.

1. **Dynamic bootstrap.** From `{u, r}` only: `u` sends `create("prov", Provider)`,
   `create("reg-A", Registry)` (E0), `create("svc", Leaf)` (E1); then `lookup`s.
   P: every executor beyond `u, r` was spawned by a commit of an ordinary executor; Root's entries
   are owned by Root (R-1) with distinct names (R-3), each added by an accepted request (R-4); no
   Engine operation other than the execution contract was used.
2. **Registry operations.** create, register (`regVia` path), unregister, lookup, refusal (name in
   use; register of a reserved endpoint `e₀⁻`; administrative request through a non-administrative
   endpoint), independent connections (two lookups of one name give two distinct channels).
   P: R-1, R-3, R-4; refused requests change no entry and transfer nothing; lookup connects the
   owner of `p̄` to the owner of `q̄` at that commit (R-5); the meaning of an ok-answer to
   `unregister` (the entry is gone) and the assignment of an addition (C5.2(2)); each lookup binds a
   fresh channel, independent of earlier ones (C5.2(3)); a registered service that owns `f̄` when
   `D(n) = f` is recorded and never transfers it keeps `f̄` while the entry stays (R-6: a
   hypothesis on the service, not a registry obligation). The refusal of `unregister` through a
   non-administrative endpoint is traced to Root's `Allow_r` (tested, not a Core theorem).
3. **Delegated lookup (policy).** The delegating registry `A` (E1 under Root) misses `"service"`,
   gives no answer to that lookup, looks the name up at Root through its environment endpoint,
   receives an endpoint to the shared provider and forwards it to the requester
   (`["forward", n, ref]`). P: Root's lookup by `A` connects `A` to the owner of the registered
   end's counterpart (R-5, the only Core statement here); `A` gave no ok-answer to the missed
   lookup; the requester ends owning an endpoint whose counterpart the provider owns (ownership,
   checked structurally, not traced to Core); Root's table is unchanged; the Engine saw only
   commits.
4. **Provisioning.** A provider with policy `Prov` serves `prov(k)` requests: typed `s₀ ∈ Init_τ`;
   grants `G` of 0, 1 and 2 endpoints; handover; refusal by policy and by failed condition; an
   external request (`ρ = ext`); a self-request (the provider requests from itself, V-2′
   self-target); a child whose environment is a registry other than the provider's.
   P: V-1 (new child, decoded type and state allowed by `Prov`, `Init_τ` holds); V-2 (the child's
   owned set after the creating commit is exactly `{ē} ∪ {h : ρ ≠ ext} ∪ {f_k}`); V-2′
   counterparts, under its no-later-move hypothesis on `g` (`NoMoveAfter`), which matters for the
   self-request; a refusal creates nothing and transfers nothing; V-0 (the provider keeps its
   endpoints) on its non-ending commits; the external request's effect (C4.1 external
   provisioning, `ext_effect`).
5. **Initial environments E0–E3.** E0 by provisioning and by registry Create (an independent
   registry); E1 by Create; E2 by a provider grant; E3 by handover then delivery.
   P: each child's RegistryRef after the creating commit (E0–E2) or after acceptance (E3) is as in
   C6.1's table; for E1/E2 the child owns its environment endpoint after the creating commit; for
   E3 after delivery; an external request never yields E3.
6. **Delivery and acceptance.** The four delivery rows: inheritance, inheritance from a Self
   registry, framing (a registry frames its child in itself while using another registry),
   substitution; a multi-link chain (`A → B → C`, each delivering by inheritance); acceptance by a
   registry child (`d ∈ Res`); a child that does other work while pending; a raced second `env`
   (non-conforming requester; H2 violated) documented as outside the guarantee.
   P: X4.1 (`o(d̄)` right after delivery is the intended registry); X4.2 persistent access while
   retention holds; inheritance along the chain (`reg(C) = reg(A)`); `Pending` is committed state
   (a decoded RegistryRef), and a pending child may `Rest` and is woken by the delivery (C6.1,
   C9 Rest).
7. **Independent session-like environments.** Registries `Env-A` and `Env-B` (E0 or framed),
   each registering a different provider under the same name `"service"`, local policies, and a
   shared provider registered in both. Requesters in each environment run the composition unit.
   P: a lookup of `"service"` in A connects to `Provider-A`, in B to `Provider-B` (R-5′, under
   PeerRetained of the providers); children get their requester's environment (inheritance); the
   same executor types behave per environment.
8. **Shared provider.** One provider, registered in Root, serves requesters from `Env-A` and
   `Env-B` in interleaved order. P: each child's environment is its requester's (provider
   independence for E3, C6.1); no provisioning commit writes or transfers anything that determines
   it; the provider's own environment is neither.
9. **Isolation by ownership and explicit sharing.** A program in `Env-B` names `Env-A`'s entry
   endpoint in a message, writes to it, and looks `"service"` up in B.
   P: naming grants nothing (C3.3); a commit using an endpoint the actor does not own is refused
   by the Engine (`endpoint_not_owned`) — this needs a deliberately non-conforming commit sent
   through the API, bypassing the SDK's local check; B's lookup connects to B's provider, not A's
   (R-5′, PeerRetained). Then A's requester passes an endpoint to B's program with `xfer`
   (explicit sharing): P: B's program gains exactly the transferred endpoint (ownership; what the
   service hands on later is its own policy).
10. **Reconfiguration and lifecycles.** `unregister("service")`, `register("service", q₂)`.
    P: existing connections to the old service are unchanged (and still served **[impl]**); later
    lookups connect to `o(q̄₂)` (R-5; R-5′ under PeerRetained); no executor's identity changes;
    ending the old provider (return of ends, `term`) ends none of its children (K7 creation
    independence); graceful dismantling of a registry whose clients returned their ends, in the
    order contract R(1) and K7/D-I require: entries and `Res` dropped before their endpoints are
    given away, the entry endpoints returned (`xfer q q`) or their channels closed after the
    services returned their ends, the environment and spawn-channel ends returned, then drain,
    `close`, and `term` once the registry owns nothing (K7, D-I). R-2 and V-0 are asserted only up to the first ending commit. Stop: a `["stop"]`
    message is delivered and the receiver's policy decides; nothing else ends; no witness treats
    `["stop"]` as a request or an answer (X2, `StopReserved`).
11. **Worker independence.** The system of scenario 7 runs while Workers are killed, restarted and
    added at random; at least one Worker is the API-only Worker (`verification.md` §8), which runs the
    leaf service witness reimplemented against the API document alone, alternating with SDK
    Workers on the same leaf executors; Root's Worker is among those killed and replaced (Root is a
    program, not the Engine, C7). P: (i) every structural assertion of scenario 7 holds after the
    failures; (ii) no Worker identity appears in logical or program state; (iii) the committed
    history is legal (oracle), and revoked or expired executions leave no record; (iv) after a
    kill, each executor's decoded state is a committed state of its program (P-7,
    `core_history`); where inputs matter, the comparison is over the same *committed* external
    inputs — an input taken in by a killed Worker and not committed is lost (CEM K4, DEM D7).
    **[impl]**: a killed Worker's right is revoked or expires and another Worker continues from the
    committed state. Equality with a failure-free run is not claimed: Core has no determinism
    result (C3.2 reads, nondeterministic programs, order-dependent conflicting requests).
12. **System-wide recovery.** Worker kill during: a registration, a provisioning commit (after
    acquire, before commit), between handover and delivery, between delivery and acceptance; a
    killed server during the same; restores to the prefix before a reconfiguration, before a
    child's creation, between delivery and acceptance; a late commit of a pre-restore right.
    P: no partial registration, spawn or grant is ever visible (atomic commits); after a restore
    the program state equals the replayed prefix: the old configuration, no child and no channel
    to it, or the child pending with or without `d` (C6.1 "four facts" under restore); persistent
    access holds after restore exactly when its three conditions hold in the state the prefix
    replays (C6.1); the late commit is refused (`stale_right`) and nothing of it is applied.
13. **Dismantling and observed return.** (a) *Observed return.* The registry `R` returns the
    counterpart of a leaf `B`'s environment endpoint (`xfer d̄ d̄`, giving `d̄` to `o(d) = B`, C3.6);
    `B` acquires after that commit. P: when `B`'s view shows `d̄`, `d̄ ∈ O_B` and persistent access
    has failed (X4.3, `observed_ownership`), and `B`'s policy reports it (X4.4: `B` is not ended);
    non-observation proves nothing (the converse of X4.3 is not claimed). (b) *Return by the
    leaf.* `B` returns `d` (`xfer d d`, giving `d` to `R`). P, on the registry's side: `R`'s later
    view holds both ends of that channel; after every client has returned its ends and `R` has
    dropped its entries and `Res`, returned or closed the entry endpoints, and returned its own
    environment and spawn-channel ends, `R` closes the drained channels and terms once it owns
    nothing, from a closed view (C6.5 dismantling, K7, D-I).

**Core runs realized.** Each Lean run is replayed as a scenario with real Workers, its assertions
restated structurally: `Run.lean` (C9 handlers in one commit: scenario family 0, below),
`AdminRun.lean` (legacy `rootP`: scenario 2, as AdminRun evidence only), `RunA.lean` (scenarios 2 and 4), `RunB.lean` (registry child with a
non-empty initial table, E0, restore and Worker replacement: scenarios 4, 5, 12), `RunC.lean` (the
composition unit with E1 and E3 inheritance: scenarios 5, 6), `RunD.lean` (registry and provider
roles in one executor: scenario 4), `RunE.lean` (external provisioning, E2, return and `term`:
scenarios 4, 5, 10). Scenario family 0 is the C9 set of `verification.md` §8 run as system tests.

## 6. Traceability

Kinds: D definition, O obligation on programs, T theorem (Lean), d derived in the text. "Scenario"
lists the scenarios whose assertions check the item. Items checked nowhere say why. Lean names are
under `lean/Entelia/Core/` unless a path is given (`CEM/…`, `Distributed/…`, `Execution/…` are
under `lean/Entelia/`).

| Core | Kind | Lean | Lean run | Scenario: assertion |
|---|---|---|---|---|
| C3.1 request/response | d | — | A, C | 2, 4: answers on the request's channel, to `o(p̄)` at that commit |
| C3.2 no order | d | `Msgs` (`CEM/Instance.lean`) | all | 7, 8: interleaved requests; witnesses use no order |
| C3.3 handover only by `xfer` | d | — | A–E | 9: naming grants nothing; `endpoint_not_owned` |
| C3.4 X1 answers grounded | D, O, T | `Contract/Request.lean` `AnswersGrounded`, `answer_accepted` | A–D (contracts R/P); C (`system_composition`) | 2, 3, 4: every ok-answer has an accepted read of its request in the same or an earlier commit and its effects in between, inclusive (checked on the journal); the delegating registry gives no ok-answer to a forwarded lookup |
| C3.5 X2 Stop | D | `Protocol.stop`, `StopDistinct`, `StopReserved` | every run as a hypothesis (`stop := False`); never exercised | 10: Stop delivered, receiver decides, nothing else ends; no witness treats `["stop"]` as a request or answer |
| C3.6 X3 return, close | d + T | `release_step` | E (computed) | 10, 13: `xfer e e` returns; `close` of drained channels |
| C3.7 external contracts | form | — | none | not checked: a form, no theorem; `u`'s external input only (scenario 1) |
| C4.1 provisioning commit | D | `Witness/Provider.lean` | A, B, C, E; D (registry's provider part) | 4 |
| C4.1 external provisioning | D | `ext_effect` | E | 4: request through a deployment exposure, `ρ = ext`, no handover end |
| V-0 retention | d | — (recorded) | — | 4: provider's endpoints kept across provisioning and refusals, on non-ending commits |
| V-1 | T | `provisioning_correctness` | A, B, D, E | 4: new child, `s₀ ∈ Init_τ`, allowed by `Prov` |
| V-2 exact initial set | T | `provisioning_correctness`, `childHeld` | A, B, D, E | 4: owned set equality after the creating commit |
| V-2′ counterparts | T | `child_counterparts` | C | 4 (incl. self-request), 6 |
| C4.2 refusal | O | `Provider.Contract` | A | 4: no child, no transfer |
| C5.1 operations | D | `Witness/Registry.lean` | A–D (Generic Registry); B (non-empty initial table); AdminRun (legacy `rootP`) | 1, 2 |
| C5.1 `RInit`, R-1's creating-commit hypothesis | D | `Witness/Registry.lean` | B | 4, 5: a registry child created with a non-empty table |
| R-1 entries owned | T | `registration_consistency` | B | 1, 2, 10 |
| R-2 retention | d | — (recorded) | — | 2, 10: registry keeps entries' endpoints, on non-ending commits |
| R-3 distinct, unreserved | d | recorded (`ent` is a function), `Consistent` | none (AdminRun refuses `register(9, e₀⁻)`, never a duplicate) | 2: duplicate name and `e₀⁻` refused |
| R-4 additions accepted | T | `additions_accepted` | A–D (`registry_run`) | 1, 2: each entry traced to an accepted request; for Root, through `e₀⁻` (`Allow_r`) |
| C5.2(2) addition assignment, ok-meaning of unregister | D | contract R | none for unregister | 2 |
| C5.2(3) fresh binding, independence | d | — | none | 2: two lookups of one name give two distinct channels |
| R-5 lookup connects | T | `discovery_correctness` | B, C (A computes the binding) | 2, 3, 10 |
| R-5′ lookup reaches the provider | T | `discovery_correctness` | B, C (PeerRetained in `lookupCond`) | 7, 9, 10: under PeerRetained of the registered providers |
| R-6 service keeps end | T | `c_owner_kept` (`CEM/Proofs/Compose.lean`) | C | 2, 10: hypothesis on the registered service, not a registry obligation |
| registry ⇒ provider role | T | `provider_of_registry` | D | 4 |
| C6.0 RegistryRef | D | `RegistryRef` | B, C, E | 5, 6: decoded references |
| C6.1 E0 | D | `ProvisioningEnvironment`, `CreationEnvironment` | B (provisioning) | 5: by provisioning and by Create (gap in Lean runs) |
| C6.1 `Pending` as committed state; Rest | D | `RegistryRef` | C, D (`Pending`); none (Rest) | 6: decoded `Pending`; a pending child rests and is woken |
| C6.1 four facts under restore | d | — | none | 12 |
| C6.1 E1 | D | same | C | 5 |
| C6.1 E2 | D | same | E | 5 |
| C6.1 E3 + inheritance | D | `EnvironmentDelivery` | C | 5, 6 |
| delivery rows Self, framing, substitution | D | `EnvironmentDelivery` | none | 6 (gap in Lean runs) |
| acceptance clause | O | `AcceptsEnvironment` | C | 6: incl. registry child `d ∈ Res` (gap in Lean runs) |
| EnvironmentAccess / X4.1 | T | `environment_delivery_correctness` | C | 6, 12 |
| X4.2 persistent access | T | `persistent_access_of_retention` | C | 6, 10, 12 |
| X4.3 observed return | T | `observed_ownership` | none | 13 |
| X4.4 after return | d | — | — | 13: receiver not ended; its policy decides |
| inheritance chain | d | induction in text | none (one link) | 6: three-link chain |
| provider independence (E3) | d | — | C (read off `composition_unit`, one environment) | 8: two environments |
| C6.3 fixed point | d | — | none | 6: Self row |
| C6.4 composition unit | T | `composition_unit`, `system_composition` | C | 5, 6, 7, 8, 11 |
| C6.5 reconfiguration | d | — | none | 10 |
| C6.5 creation independence | d (K7) | — | E | 10 |
| C6.5 dismantling | d | — | none | 10, 13 |
| C6.5 administration | d | — | A (revised Root, `Allow_r`); AdminRun (legacy evidence) | 2: configuration through `e₀⁻` only, traced to `Allow_r` (tested, not a Core theorem) |
| C7 bootstrap | D | `valid_M0` (per run file; `Execution/Run.lean`) | all | 1 |
| C7 Root is not the Engine | d | — | none | 11, 12: Root's Worker killed and replaced |
| C9 P-1–P-7 | T (P-4 by definition, P-5 derived; P-7 without progress) | `Proofs/Program.lean` (`programs_of`, `sprog_read`), `Proofs/History.lean` | Run, B | 0 (`verification.md` §8), 11, 12 |
| C11.1 User | D, T | `userP`, `user_provenance` | AdminRun | 1, 2 |
| C11.2 Root (legacy `rootP`) | D, T | `rootP`, `root_config`, `core_provenance` | AdminRun | legacy evidence only; the revised Root is C5.1's instance (row C5.1, R-4) |
| K7 / D-I `term` only by self | T | `term_refused` (`Distributed/Run.lean`, a concrete example), `D_I`/`d_I` (`Distributed/`) | E | 10, 13 |

Items the Lean runs never exercise and Milestone 1 does (from the review of the runs): unregister
(in no run, AdminRun included) and reconfiguration; register by the revised Registry witness
(only AdminRun's legacy Root registers; Runs A–E only Create); the Self, framing and substitution
rows; E0 by registry Create; acceptance by a registry child (`d ∈ Res`) and a state-dependent
`Res`; multi-link inheritance; rest and wake of a pending child; a raced second `env`; a shared
provider across environments; provider refusal at intake (Run A's provider refuses only at
execution); Stop; graceful dismantling and `close`; observed return; revoke or expiry without
restore, and Worker kill (Run B only restores and re-acquires); a server crash; the API-only
Worker; restore with an environment pending, delivered or accepted; self-requests; refusal by the
revised Registry witness (only AdminRun's legacy `rootP` refuses).
