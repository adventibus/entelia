# Core semantic realization

**Status:** complete for Phase 8 (gate review against `v0.1.0`, 2026-12-08: the Core runs'
scenarios, obligation kinds, hypotheses and X1's endpoint corrected; see `milestone-1-status.md`). Requirement:
[`milestone-1.md`](../plans/milestone-1.md), acceptance criteria 13–15 and Phase 8. Formal
baseline: `entelia-formal` `v0.1.2` (`a2ff65c`) (Core's statements unchanged from `v0.1.0` `c6e3dbb`), `spec/core.md` C3–C11 and `lean/Entelia/Core/`.

## 1. Purpose and what is claimed

Milestone 1 shows that the execution infrastructure, unchanged, realizes the compositional
execution environments of Entelia-Core. Programs written with the Python SDK — the **semantic
witnesses** of §3 — discover, create, connect and configure one another, through ordinary local
executions only, on the real Engine, SQLite Store, HTTP API and Worker runtime; and the meaning of
what they built survives Worker replacement, failures and restore.

Every scenario is checked twice (`verification.md` §9a):

- **Logical (Engine):** the independent oracle accepts the Engine's recorded history
  (`verification.md` §8b): there is an order of its operations in which the oracle gives every
  recorded answer and the final logical snapshot, so the history is a legal CEM history.
- **Program-level (Core):** assertions on the composition the witnesses built — who owns which
  endpoint, which registry a program uses, which entries a registry holds, which requests were
  answered or refused — stated in §5 per scenario and traced to Core in §6.

The first does not imply the second: a correct Engine runs non-conforming programs faithfully.

**Claimed:** under the formal hypotheses each scenario names (conformance of the witnesses,
CanonicalNames, the delivery and acceptance hypotheses H1–H3, retention R-2/V-0 derived for the
commits that follow the Generic programs — not for extension commits such as returns, closes and
`term` — PeerRetained where R-5′ is used, and the frame hypotheses of the Lean statements:
`NoOtherMove` of R-5 for `q̄, c̄, g, ḡ`, `DeliveryUndisturbed` and an unmoved `ḡ` for X4.1,
`NoOtherMove` and `NoMoveAfter` of V-2′, the temporal order and conditions of C6.4), the infrastructure realizes the Core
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
This is established by review of the witnesses and the API they use, not by a test.

**Two objectives kept apart.** The Core semantics of an answer is logical: `u` has read it in a
committed record, and the tests check it there. Delivering it to the outside as an External API
output is a separate objective. K4 allows an output to be lost when a right ends between its commit
and the post, and C11.1's User has no outbox. Output delivery is checked only where the tests say
so: multiset equality in runs without failures, and, in scenario 11, no output without a committed
read. It is not claimed under failures, and re-delivery is a program's concern (after SEL).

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
| **User** `u` | turns external input items `send(r)` and `regVia(n, p)` into channel requests on `e₀⁺`; reports the answers it reads as External API outputs (an output is posted after its commit and lost when the right ends in between, K4, so the tests read `u`'s answers from its committed reads by admin inspection, and learn there the references they pass in `regVia`); never transfers `e₀⁺`; never rests while external input may arrive | C11.1 (retention, provenance) | `Bootstrap.lean` `UserRootParams.userProgram` |
| **Registry** `Registry[Allow, Prov, Res]` | entries `D`, deferred work, RegistryRef, provider part; requests `create(n, k)`, `register(n, f)`, `unregister(n)`, `lookup(n)` through any owned endpoint; ordinary provisioning requests `["prov", k]` through any owned endpoint for its provider part (a request class disjoint from the registry requests); `Allow` at intake, effect conditions at the transition; failed work dropped with a `refused` answer | C5.1, contract R (C5.2) incl. `Consistent` (a designation is dropped before its endpoint is given away), R-1, R-3–R-5; R-2 and its provider part's contract P (`provider_of_registry`) on the commits that follow the Generic program (not on extension commits) | `Witness/GenericRegistry.lean` |
| **Root** | the Generic Registry instance of C5.1 with `Allow_r` (lookup through any endpoint; create, register, unregister only through `e₀⁻`), `Res = {e₀⁻}`, RegistryRef `Self` | C5.1 instance; for the revised Root only R-4 with `Allow_r` is a Core statement (additions through `e₀⁻`) | `Witness/GenericRegistry.lean` as instanced in Run A; `Bootstrap.lean` `UserRootParams.rootProgram` is legacy |
| **Provider** `Provider[Prov]` | provisioning commit of C4.1 (spawn with `s₀`; grants `G`; handover over `ρ`); external requests `ρ = ext` through a deployment exposure; environment clause E0, E2, E3 by policy; a refused request yields no child and no endpoint (this witness refuses in a commit of its own that transfers nothing); a self-request is a witness extension (Core allows it: V-2′ self-target); its ending path (return, `term`) is an extension outside Core | C4.1, contract P (C4.2), V-1–V-2′; V-0 on the commits that follow the Generic program | `Witness/GenericProvider.lean` |
| **Requester** | runs the composition unit C6.4: lookup, request, receive the handover end `g`, deliver an environment by one of the four rows (inheritance, Self, framing, substitution), then use the child | C6.1 E3 delivery, H1–H2 | Run C's requester |
| **Leaf service** | a typed service (echo with state) that may be created with any RegistryRef; accepts an environment by the acceptance clause; looks names up through its environment; returns ends with `xfer e e`; ends with `term` from a closed view | C6.1 child's side, H3; C3.6; K7; when registered, R-6's hypothesis (it never transfers the registered end's counterpart) | Run C's `B`, Run E's `X` |
| **Delegating registry** | a Registry that, on a local miss for `lookup(n)`, gives **no** answer to that lookup; its policy looks `n` up at its own environment registry and sends the endpoint it receives to the requester in a later commit as a witness-level `["forward", n, ref]` message | contract R and X1 for every answer it gives (it gives no ok-answer to a lookup it cannot serve itself, since forwarding a received end is not Core's lookup, C5.2(3)); not the Generic Registry, so R-2 is **not** claimed for it; the forwarding is outside contract R (C3.4 operation scope) | — (composition policy, C6.0, C12.5) |

Each witness's state codec, `Init_τ` check, graphs `Rh` and `Rt`, and invariants (names distinct,
entries disjoint from `Res`, RegistryRef well formed) are part of the witness and checked at run
time by the SDK (C9 P-2, P-6). An invariant is a predicate on the state alone (`sdk.md` §4.1), so
"entries owned" (C5.2(1), R-1), which needs the view, is checked by the tests after every commit,
on the decoded state and the inspected ownership.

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
(C3.2); every ok-answer, written through an endpoint `c̄`, has an accepted read occurrence of its
request through the same endpoint `c̄` in the same or an earlier commit, and its effects in a commit between the two (inclusive), on the role's retained history,
for its own request class only (C3.4 X1, `AnswersGrounded`: an ordering by commit index, semantic
rather than causal); the step shapes of grants (`dup k f σ; xfer f q`), handover (`dup` across `q`, `xfer g`
over `ρ`), delivery rows (C6.1), lookup (fresh `dup` across the entry, `xfer` over `p`) and return
(`xfer e e`); exactly one `env` occurrence on `g` until acceptance (H2); the exact initial set of a
child (V-2). What the witnesses choose freely and nothing may depend on: the concrete encoding,
FIFO queues, sequence numbers, whether refusals are written, `Rest` policies (except that `u` and
an exposed provider never rest while waiting for external input: CEM K4, C9 `Rest`).

## 5. Scenarios

Each scenario lists its assertions; "oracle" is implied for every one. `P(x)` is a program-level
assertion on decoded state or ownership; `F(x)` a failure injected.

**Hypotheses first.** Each conditional Core statement is asserted only after its hypotheses are
checked on the journal and the inspected state, as Run C does (`lookup_conditions`, `provisioning_conditions`, `keptByHolder_*`,
`noEnvironmentMessage_other_commits_A`): retention, PeerRetained, `NoOtherMove`/`NoMoveAfter`, `DeliveryUndisturbed`,
the temporal order of C6.4. A failed hypothesis is reported apart from a failed conclusion: it
shows a witness or a scenario outside the statement, not a violation of it.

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
   self-target: a witness extension, since the Generic Provider is no requester — it obtains an
   endpoint to itself by a lookup of its own entry, writes `["prov", k]` through it, and keeps the
   handover end `g` afterwards); a child whose environment is a registry other than the
   provider's; a registry provisioning ordinarily (Run D).
   P: V-1 (new child, decoded type and state allowed by `Prov`, `Init_τ` holds); V-2 (the child's
   owned set after the creating commit is exactly `{ē} ∪ {h : ρ ≠ ext} ∪ {f_k}`); V-2′
   counterparts, under its hypotheses (`NoOtherMove` for `q`, the access ends, `k̄` and `ρ̄`;
   `NoMoveAfter` for `g`, which matters for the self-request); a refused request yields no child
   and no endpoint; V-0 (the provider keeps its endpoints) on the commits that follow the Generic
   program; the external request's effect (C4.1 external provisioning, `external_provisioning_effect`); a granted
   capability is usable: the child's request through `f_k` is read by `o(k̄)` and answered
   (Run A, `arrived4`, `child_connected`); a registry provisioning ordinarily — `prov(k)` through
   one of its endpoints — hands the child over to `o(ρ̄)`, leaves its table unchanged, and no entry
   designates the child's channels (Run D, `ordinary_unregistered`), and contract P holds for its
   provider part on the same history (`provider_of_registry`).
5. **Initial environments E0–E3.** E0 by provisioning and by registry Create (an independent
   registry); E1 by Create; E2 by a provider grant; E3 by handover then delivery.
   P: each child's RegistryRef after the creating commit (E0–E2) or after acceptance (E3) is as in
   C6.1's table; for E1/E2 the child owns its environment endpoint after the creating commit; for
   E3 after delivery; an external request never yields E3; E0 by provisioning of a registry child
   with a non-empty table `{n ↦ f_k}` whose entry is a granted end: R-1 holds from the creating
   commit (`RInit` established by it, Run B).
6. **Delivery and acceptance.** The four delivery rows: inheritance, inheritance from a Self
   registry, framing (a registry frames its child in itself while using another registry),
   substitution; a multi-link chain (`A → B → C`, each delivering by inheritance); acceptance by a
   registry child (`d ∈ Res`); a child that does other work while pending; a raced second `env`
   (non-conforming requester; H2 violated) documented as outside the guarantee.
   P: X4.1 (`o(d̄)` right after the delivery commit is `o(r̄_A)`, or `o(r̄′)` for substitution, at
   that commit; `A` itself for Self and framing; under `DeliveryUndisturbed` and an unmoved `ḡ`);
   X4.2 persistent access while retention holds from the delivery commit on (C6.2.2); inheritance
   along the chain (`reg(C) = reg(A)`); `Pending` is committed state (a decoded RegistryRef), and
   a pending child may `Rest` (C6.1, C9 Rest) and is offered again after the delivery **[impl]**
   (E12 executability and the scheduler, not Core); the composition unit as one statement
   (C6.4, `composition_unit`, `system_composition`, Run C's `composed`): at a point `j` after
   acceptance, `B` was created by the provisioning commit with typed data allowed by `Prov`, `A`
   holds `g` and `B` holds `ḡ`, and `B` has persistent access to `R` through `d` — under the
   order `j_R < j_L ≤ j₂ < j_P`, retention of `g_L` up to `j_P`, `LookupConditions` and
   `ProvisioningConditions`. For the raced second `env` (H2 violated, H3 still holds), the
   child's acceptance clause is asserted all the same (`AcceptsEnvironment`): it accepts only a
   `d` read through `h`, owned, not an entry (in `Res` for a registry child), and from
   `Endpoint(d)` a commit reading an `env` message ends in `Endpoint(d)`; the second `d̄` stays
   with the requester (X4.4).
7. **Independent session-like environments.** Registries `Env-A` and `Env-B` (one created by
   Root's Create, E0; the other framed by a registry that frames its child in itself),
   each registering a different provider under the same name `"service"`, local policies, and a
   shared provider registered in both. Requesters in each environment run the composition unit.
   P: a lookup of `"service"` in A connects to `Provider-A`, in B to `Provider-B` (R-5′, under
   PeerRetained of the providers); children get their requester's environment (inheritance); the
   same executor types serve differently per environment **[impl]**.
8. **Shared provider.** One provider, registered under the same name in `Env-A` and in `Env-B`
   (the register path, as in scenario 7), serves requesters of both environments, which look it up
   in their own environment, in interleaved order. P: each child's environment is its requester's (provider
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
    `close`, and `term` once the registry owns nothing (K7, D-I): asserted as safety — every
    `close` and `term` committed is legal, and `term` comes only from a closed view while the
    registry owns nothing; that the registry gets there is **[impl]** (C6.5 dismantling claims
    safety only); a `term` in the same commit as the returns is refused (`terminate_refused_open_view`). Ending
    by a child (Run E): a leaf child returns every endpoint it holds, each to the owner of its
    dual (`xfer e e`, `release_step`), commits `term` in a fresh activation from a closed view
    (`child_owns_nothing`, D-I), and its provider then provisions again (`ended`, `provisioned2`). R-2 and
    V-0 are asserted on the commits that follow the Generic programs, not on extension commits
    (returns, closes, `term`). Stop: a `["stop"]`
    message is delivered and the receiver's policy decides; nothing else ends; no witness treats
    `["stop"]` as a request or an answer (X2, `StopReserved`).
11. **Worker independence.** The system of scenario 7 runs while Workers are killed, restarted and
    added at random; at least one Worker is the API-only Worker (`verification.md` §8), which runs the
    leaf service witness reimplemented against the API document alone, alternating with SDK
    Workers on the same leaf executors (it acquires the leaf executors by name, the acquire's
    `executor` field, or releases at once the types it does not host); Root's Worker is among those killed and replaced (Root is a
    program, not the Engine, C7). P: (i) every structural assertion of scenario 7 holds after the
    failures; (ii) no Worker identity appears in logical or program state; (iii) the committed
    history is legal (oracle), and revoked or expired executions leave no record; (iv) after a
    kill, each executor's decoded state is a committed state of its program (P-7,
    `history_expansion`); where inputs matter, the comparison is over the same *committed* external
    inputs — an input a killed Worker read but did not commit stays `pending` and a later commit
    takes it in; only an input whose taking commit a restore removed is `rolled_back` and not
    offered again (`architecture.md` §3.9; CEM K4, DEM D7). Criterion 14 is met by (i)–(iv) with
    an API-only Worker among the Workers.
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
    Restore before a lookup answer (Run B): the `lookup` is unread again and the answer's channel
    `h₁` absent; after re-execution by another Worker under a new right, the client holds `h₂⁺`
    of a new channel and `o(h̄₂)` is the owner of the entry's counterpart (R-5).
13. **Dismantling and observed return.** (a) *Observed return.* The registry `R` returns the
    counterpart of a leaf `B`'s environment endpoint (`xfer d̄ d̄`, giving `d̄` to `o(d) = B`, C3.6);
    `B` acquires after that commit. P: when `B`'s view shows `d̄`, `d̄ ∈ O_B` and persistent access
    has failed (X4.3, `observed_ownership`), and `B`'s policy reports it (X4.4: `B` is not ended);
    non-observation proves nothing (the converse of X4.3 is not claimed). (b) *Return by the
    leaf.* `B` returns `d` (`xfer d d`, giving `d` to `R`). P, on the registry's side: `R`'s later
    view holds both ends of that channel; after every client has returned its ends and `R` has
    dropped its entries and `Res`, returned or closed the entry endpoints, and returned its own
    environment and spawn-channel ends, every `close` and `term` `R` commits is legal and its
    `term` comes from a closed view while it owns nothing (C6.5 dismantling, K7, D-I); that `R`
    gets there is **[impl]**.

**Core runs realized.** Each Lean run is replayed as a scenario with real Workers, its assertions
restated structurally: `Runs/ProgramRun.lean` (C9 handlers in one commit: scenario family 0, below),
`Runs/BootstrapRun.lean` (legacy `rootProgram`: scenario 2, as BootstrapRun evidence only),
`Runs/Provisioning.lean` (Run A: construction from the bootstrap, a provider and its use of a
granted capability: scenarios 1, 2 and 4), `Runs/RuntimeRegistry.lean` (Run B: a registry child with
a non-empty initial table by E0, restore before a lookup answer and re-execution by another Worker:
scenarios 5 and 12), `Runs/Composition.lean` (Run C: the composition unit with E1 and E3
inheritance: scenarios 5, 6), `Runs/CombinedRoles.lean` (Run D: registry and provider roles in one
executor, ordinary provisioning by a registry: scenario 4), `Runs/ExternalProvisioning.lean` (Run E:
external provisioning, E2, a child's return of every end and `term`, provisioning again: scenarios
4, 5, 10). Scenario family 0 is the C9 set of `verification.md` §8a run as system tests. The
scenarios of `verification.md` §7a (Engine-level) are covered by `verification.md` §6, §7 and §9,
not here; Phase 8's acceptance requires them as well.

## 6. Traceability

Kinds: D definition, O obligation on programs, T theorem (Lean), d derived in the text. "Scenario"
lists the scenarios whose assertions check the item. Items checked nowhere say why. Lean names are
under `lean/Entelia/Core/` unless a path is given (`CEM/…`, `Distributed/…`, `Execution/…` are
under `lean/Entelia/`).

| Core | Kind | Lean | Lean run | Scenario: assertion |
|---|---|---|---|---|
| C3.1 request/response | d | — | A, C | 2, 4: answers on the request's channel, to `o(p̄)` at that commit |
| C3.2 no order | d | `MessageMultiset` (`CEM/Instance.lean`) | all | 7, 8: interleaved requests; witnesses use no order |
| C3.3 handover only by `xfer` | d | — | A–E | 9: naming grants nothing; `endpoint_not_owned` |
| C3.4 X1 answers grounded | D, O, T | `Contract/Request.lean` `AnswersGrounded`, `answer_accepted` | A–E (contracts R/P; vacuous in E's `provider_satisfies_contract_throughout`); C (`system_composition`) | 2, 3, 4: every ok-answer, written through `c̄`, has an accepted read of its request through the same `c̄` in the same or an earlier commit and its effects in between, inclusive (checked on the journal); the delegating registry gives no ok-answer to a forwarded lookup |
| C3.5 X2 Stop | D, O (`StopReserved` restricts programs; its theorems are K7's, inherited) | `Protocol.stop`, `StopDistinct`, `StopReserved` | every run as a hypothesis (`stop := False`); never exercised | 10: Stop delivered, receiver decides, nothing else ends; no witness treats `["stop"]` as a request or answer |
| C3.6 X3 return, close | d + T | `release_step` | E (computed) | 10, 13: `xfer e e` returns; `close` of drained channels |
| C3.7 external contracts | form | — | none | not checked: a form, no theorem; `u`'s external input only (scenario 1) |
| C4.1 provisioning commit | D | `Witness/GenericProvider.lean` | A, B, C, E; D (registry's provider part) | 4 |
| C4.1 external provisioning | D | `external_provisioning_effect` | E | 4: request through a deployment exposure, `ρ = ext`, no handover end |
| V-0 retention | d | recorded derivation (`providerPart_steps_keep_owned`, `grantSteps_keep_owned`; Theorem 5.10) | — | 4: provider's endpoints kept across provisioning and refusals, on the commits that follow the Generic program |
| V-1 | T | `provisioning_correctness` | A, B, D, E | 4: new child, `s₀ ∈ Init_τ`, allowed by `Prov` |
| V-2 exact initial set | T | `provisioning_correctness`, `Provider.childHeld_owner` (`Contract/Proofs/ChildHeld.lean`) | A, B, D, E | 4: owned set equality after the creating commit |
| V-2′ counterparts | T | `child_counterparts` | C | 4 (incl. self-request), 6 |
| C4.2 contract P | O | `Provider.Contract`, `ProvisioningEffect`, `Provider.childHeld` | A–E (`provider_satisfies_contract_throughout`) | 4 |
| C4.2 refusal | O | `Provider.Contract` | A | 4: no child and no endpoint for the refused request |
| C5.1 operations | D | `Witness/GenericRegistry.lean` | A–D (Generic Registry); B (non-empty initial table); BootstrapRun (legacy `rootProgram`) | 1, 2 |
| C5.1 `RInit`, R-1's creating-commit hypothesis | D | `Witness/GenericRegistry.lean` | B | 5: a registry child created with a non-empty table |
| R-1 entries owned | T | `registration_consistency` | B | 1, 2, 10 |
| R-2 retention | d | recorded derivation (`transition_keeps_owned`, `grantSteps_keep_owned`; Theorem 5.10) | — | 2, 10: registry keeps entries' endpoints, on the commits that follow the Generic program |
| C5.2(1) consistency | O | `Registry.Consistent` | A–D (`registry_satisfies_contract_throughout`) | 2, 10, 13 |
| R-3 distinct, unreserved | d | recorded (`ent` is a function), `Consistent` (`EntriesUnreserved`) | A–D (`registry_satisfies_contract_throughout`, `Consistent`); BootstrapRun (`names_run`, `configuration_endpoint_run`; refuses `register(9, e₀⁻)`), never a duplicate | 2: duplicate name and `e₀⁻` refused |
| R-4 additions accepted | T | `additions_accepted` | A–D (`registry_satisfies_contract_throughout`) | 1, 2: each entry traced to an accepted request; for Root, through `e₀⁻` (`Allow_r`) |
| C5.2(2) addition assignment, ok-meaning of unregister | O | `Registry.AdditionAssignment` | A–D (`registry_satisfies_contract_throughout`); none for unregister | 2 |
| C5.2(3) fresh binding, independence | O | `Registry.LookupEffect` (in `Registry.Result`) | A–D (`registry_satisfies_contract_throughout`; A computes it, `discovered`); independence in none | 2: two lookups of one name give two distinct channels |
| R-5 lookup connects | T | `discovery_correctness` | B, C (A computes the binding) | 2, 3, 10 |
| R-5′ lookup reaches the provider | T | `discovery_correctness` | B, C (PeerRetained in `lookup_conditions`) | 7, 9, 10: under PeerRetained of the registered providers |
| R-6 service keeps end | T | `owner_kept_along_segment` (`CEM/Proofs/Composition.lean`) | C | 2, 10: hypothesis on the registered service, not a registry obligation |
| registry ⇒ provider role | T | `provider_of_registry` | D | 4 |
| C6.0 RegistryRef | D | `RegistryRef` | B, C, E | 5, 6: decoded references |
| C6.1 E0 | D | `ProvisioningEnvironment`, `CreationEnvironment` | B (provisioning) | 5: by provisioning and by Create (gap in Lean runs) |
| C6.1 `Pending` as committed state; Rest | D | `RegistryRef` | C, D (`Pending`); none (Rest) | 6: decoded `Pending`; a pending child may rest (its being offered again after the delivery is [impl]) |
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
| C6.4 composition unit | T | `composition_unit`, `system_composition` | C (`composed`) | 6: the composition statement under its order and conditions; 5, 7, 8, 11 use the unit |
| C6.5 reconfiguration | d | — | none | 10 |
| C6.5 creation independence | d (K7) | — | E | 10 |
| C6.5 dismantling | d | — | none | 10, 13: safety only (legal `close`, `term` from a closed view owning nothing); reaching it is [impl] |
| C6.5 administration | d | — | A (revised Root, `Allow_r`); BootstrapRun (legacy evidence) | 2: configuration through `e₀⁻` only, traced to `Allow_r` (tested, not a Core theorem) |
| C7 bootstrap | D | `M0`, `valid_M0` of `Runs/ProgramRun.lean`, `Runs/BootstrapRun.lean`, `Runs/Provisioning.lean`, `Runs/Composition.lean` (B, D, E reuse them) | all | 1 |
| C7 Root is not the Engine | d | — | none | 11, 12: Root's Worker killed and replaced |
| C9 P-1–P-7 | T (P-4 by definition, P-5 derived; P-7 without progress) | `StandardProgram/Proofs/Translation.lean` (`programs_of_wellFormed`, `translation_read_handled`), `StandardProgram/Proofs/History.lean` | every run (`programs`); `Runs/ProgramRun.lean` (P-1–P-3, P-6); B (restore) | 0 (`verification.md` §8a), 11, 12 |
| C11.1 User | D, T | `UserRootParams.userProgram`, `user_provenance`, `user_live_retains_e0` (retention) | BootstrapRun; `userProgram` also in A–E | 1, 2 |
| C11.2 Root (legacy `rootProgram`) | D, T | `UserRootParams.rootProgram`, `root_admin_only_configuration`, `request_provenance` | BootstrapRun | legacy evidence only; the revised Root is C5.1's instance (row C5.1, R-4) |
| K7 / D-I `term` only by self | T | `terminate_refused_open_view` (`Distributed/Run.lean`, a concrete example), `ClosedObservedViewExact`/`closed_observed_view_exact` (`Distributed/`) | E | 10, 13 |

Not checked: C6.6 (a rationale, no statement) and C11.3 (the provisioning program whose contract is C4.1/C4.2, checked in those rows).

Items the Lean runs never exercise and Milestone 1 does (from the review of the runs): unregister
(in no run, BootstrapRun included) and reconfiguration; register by the revised Registry witness
(only BootstrapRun's legacy Root registers; Runs A–E only Create); the Self, framing and substitution
rows; E0 by registry Create; acceptance by a registry child (`d ∈ Res`) and a state-dependent
`Res`; multi-link inheritance; rest and wake of a pending child; a raced second `env`; a shared
provider across environments; provider refusal at intake (Run A's provider refuses only at
execution); Stop; graceful dismantling and `close`; observed return; revoke or expiry without
restore, and Worker kill (Run B only restores and re-acquires); a server crash; the API-only
Worker; restore with an environment pending, delivered or accepted; self-requests; refusal by the
revised Registry witness (only BootstrapRun's legacy `rootProgram` refuses).
