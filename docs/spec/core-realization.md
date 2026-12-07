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
CanonicalNames, retention H1–H3 and R-2/V-0 where used), the infrastructure realizes the Core
contract or theorem traced to it, on the executions the scenario produces. **Not claimed:** that
the implementation refines the formal model, that the witnesses are proved conforming (they are
tested), or liveness (Core claims none: C4.1 refusal, C6.1 "no liveness").

**Boundary.** The witnesses and their message contract (§4) are test-only and non-normative. They
fix no production protocol, encoding, SDK library or SEL contract (Session, Authorization, Agent,
Tool, Workspace, Sandbox). Session-like environments (§5, scenario 7) are compositions of Core
registries and providers, not SEL Sessions. Delegated lookup through a parent registry (scenario
3) is a policy of one witness: Core does not include an upstream registry relation (C6.0, C12.5).
No scenario uses a program-specific Engine endpoint, a privileged executor or cross-executor state
access; the Engine sees only acquire, commit, release, heartbeat, outcome, revoke and restore.

## 2. Set-up

- **Initial configuration:** the C7 bootstrap, `M0 = {u, r}` with `e₀ = init(0)`, `o(e₀⁺) = u`,
  `o(e₀⁻) = r`, empty payloads; the External API exposes `u` only (alias `user`). Scenarios that
  need more start from it and build the rest by executions (scenario 1 shows that they can).
- **Names.** Allocations are canonical `alloc(x, n, i)` (CanonicalNames, K3.2). Assertions are
  structural (owners, counterparts, entries, references), never on particular names, since right
  numbers depend on scheduling.
- **Workers.** At least three Worker processes per scenario, any of which may run any witness; the
  scheduler (`fair`, and `random` in repeated runs) decides placement. No executor is bound to a
  Worker. One scenario family (11) adds a Worker written against the API alone.
- **Driving.** The test drives the system only from outside: External API inputs to `u`, admin
  operations (revoke, restore), and Worker process control (start, kill). Every other effect is a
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
| **Registry** `Registry[Allow, Prov, Res]` | entries `D`, deferred work, RegistryRef, provider part; requests `create(n, k)`, `register(n, f)`, `unregister(n)`, `lookup(n)` through any owned endpoint; `Allow` at intake, effect conditions at the transition; failed work dropped with a `refused` answer | C5.1, contract R (C5.2), R-1–R-6; its provider part contract P | `Witness/Registry.lean` |
| **Root** | the Registry with `Allow_r` (lookup through any endpoint; create, register, unregister only through `e₀⁻`), `Res = {e₀⁻}`, RegistryRef `Self` | C11.2 / C5.1 instance | `Admin.lean` `rootP` (legacy), C5.1 |
| **Provider** `Provider[Prov]` | provisioning commit of C4.1 (spawn with `s₀`; grants `G`; handover over `ρ`); external requests `ρ = ext`; environment clause E0, E2, E3 by policy; refusal transfers nothing | C4.1, contract P (C4.2), V-0–V-2′ | `Witness/Provider.lean` |
| **Requester** | runs the composition unit C6.4: lookup, request, receive the handover end `g`, deliver an environment by one of the four rows (inheritance, Self, framing, substitution), then use the child | C6.1 E3 delivery, H1–H2 | Run C's requester |
| **Leaf service** | a typed service (echo with state) that may be created with any RegistryRef; accepts an environment by the acceptance clause; looks names up through its environment; returns ends with `xfer e e`; ends with `term` from a closed view | C6.1 child's side, H3; C3.6; K7 | Run C's `B`, Run E's `X` |
| **Delegating registry** | a Registry whose lookup policy, on a local miss, looks the name up at its own environment registry and passes the new endpoint on to the requester in a later commit | contract R for its own entries; the delegation is its policy only | — (composition policy, C12.5) |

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
| `["ok", request, [ref…]]`, `["refused", request]` | answers: `ans(m) = (request, ok refs | refused)`; an answer contains its whole request (C3.4) |
| `["env", ref]` | environment delivery `env(d)` |
| `["stop"]` | Stop (C3.5); distinct from every answer and `env` (`StopDistinct`) |
| `["send", r]`, `["regVia", n, ref]` | external input items of `u` (C11.1) |
| anything else | service-level messages of leaf services |

What Core fixes and the witnesses reproduce exactly: multiset payloads without order or pairing
(C3.2); an ok-answer only after the request was read and accepted, no later than its effects
(C3.4 X1); the step shapes of grants (`dup k f σ; xfer f q`), handover (`dup` across `q`, `xfer g`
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
   owner of `p̄` to the owner of `q̄` at that commit (R-5); a client keeps its end while the entry
   stays (R-6).
3. **Delegated lookup (policy).** Registry `A` (E1 under Root) misses `"service"`, looks it up at
   Root through its environment endpoint, receives an endpoint to the shared provider and passes it
   to the requester. P: the requester ends connected to the provider (`o` of the counterpart is the
   provider); Root's table is unchanged; the Engine saw only commits.
4. **Provisioning.** A provider with policy `Prov` serves `prov(k)` requests: typed `s₀ ∈ Init_τ`;
   grants `G` of 0, 1 and 2 endpoints; handover; refusal by policy and by failed condition; an
   external request (`ρ = ext`); a self-request (the provider requests from itself, V-2′
   self-target); a child whose environment is a registry other than the provider's.
   P: V-1 (new child, decoded type and state allowed by `Prov`, `Init_τ` holds); V-2 (the child's
   owned set after the creating commit is exactly `{ē} ∪ {h} ∪ {f_k}`); V-2′ counterparts; a
   refusal creates nothing and transfers nothing; V-0 (the provider keeps its endpoints).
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
   retention holds; inheritance along the chain (`reg(C) = reg(A)`); a pending child may rest and
   is woken by the delivery.
7. **Independent session-like environments.** Registries `Env-A` and `Env-B` (E0 or framed),
   each registering a different provider under the same name `"service"`, local policies, and a
   shared provider registered in both. Requesters in each environment run the composition unit.
   P: a lookup of `"service"` in A connects to `Provider-A`, in B to `Provider-B`; children get
   their requester's environment (inheritance); the same executor types behave per environment.
8. **Shared provider.** One provider, registered in Root, serves requesters from `Env-A` and
   `Env-B` in interleaved order. P: each child's environment is its requester's (provider
   independence for E3, C6.1); no provisioning commit writes or transfers anything that determines
   it; the provider's own environment is neither.
9. **Isolation by ownership and explicit sharing.** A program in `Env-B` names `Env-A`'s entry
   endpoint in a message, writes to it, and looks `"service"` up in B.
   P: naming grants nothing (C3.3); a commit using an endpoint the actor does not own is refused
   by the Engine (`endpoint_not_owned`); B's lookup never reaches A's provider. Then A's requester
   passes an endpoint to B's program with `xfer` (explicit sharing): P: B's program now reaches A's
   service, and nothing else of A.
10. **Reconfiguration and lifecycles.** `unregister("service")`, `register("service", q₂)`.
    P: existing connections to the old service are unchanged and still served; later lookups
    connect to `o(q̄₂)` (R-5); no executor's identity changes; ending the old provider (return of
    ends, `term`) ends none of its children (K7 creation independence); graceful dismantling of a
    registry whose clients returned their ends: drain, `close`, `term` from a closed view.
    Stop: a `["stop"]` request is delivered and the receiver's policy decides; nothing else ends.
11. **Worker independence.** The system of scenario 7 runs while Workers are killed, restarted and
    added at random; at least one Worker is the API-only Worker (`verification.md` §8), which runs the
    leaf service witness reimplemented against the API document alone, alternating with SDK
    Workers on the same leaf executors. P: the program-level state
    after quiescence equals that of an undisturbed run with the same external inputs, up to
    allocation names and the order of independent events; no executor's state depends on which
    Worker ran it; a killed Worker's right is revoked or expires and another Worker continues from
    the committed state.
12. **System-wide recovery.** Worker kill during: a registration, a provisioning commit (after
    acquire, before commit), between handover and delivery, between delivery and acceptance; a
    killed server during the same; restores to the prefix before a reconfiguration, before a
    child's creation, between delivery and acceptance; a late commit of a pre-restore right.
    P: no partial registration, spawn or grant is ever visible (atomic commits); after a restore
    the program state equals the replayed prefix: the old configuration, no child and no channel
    to it, or the child pending with or without `d` (C6.1 "four facts"); environment access
    holds after restore exactly when the prefix contains acceptance and retention; the late commit
    is refused (`stale_right`) and nothing of it is applied.
13. **Dismantling and observed return.** A leaf returns its environment endpoint (`xfer d d`),
    then acquires: P: X4.3, the view shows `d̄`, and its persistent access is reported lost by its
    own policy; a registry acquiring after all clients returned their ends sees every channel at
    both ends and terms (C6.5).

**Core runs realized.** Each Lean run is replayed as a scenario with real Workers, its assertions
restated structurally: `Run.lean` (C9 handlers in one commit: scenario family 0, below),
`AdminRun.lean` (scenario 2), `RunA.lean` (scenarios 2 and 4), `RunB.lean` (registry child with a
non-empty initial table, E0, restore and Worker replacement: scenarios 4, 5, 12), `RunC.lean` (the
composition unit with E1 and E3 inheritance: scenarios 5, 6), `RunD.lean` (registry and provider
roles in one executor: scenario 4), `RunE.lean` (external provisioning, E2, return and `term`:
scenarios 4, 5, 10). Scenario family 0 is the C9 set of `verification.md` §8 run as system tests.

## 6. Traceability

Kinds: D definition, O obligation on programs, T theorem (Lean), d derived in the text. "Scenario"
lists the scenarios whose assertions check the item. Items checked nowhere say why.

| Core | Kind | Lean (`lean/Entelia/Core/`) | Lean run | Scenario: assertion |
|---|---|---|---|---|
| C3.1 request/response | d | — | A, C | 2, 4: answers on the request's channel, to `o(p̄)` at that commit |
| C3.2 no order | d | `Msgs` | all | 7, 8: interleaved requests; witnesses use no order |
| C3.3 handover only by `xfer` | d | — | A–E | 9: naming grants nothing; `endpoint_not_owned` |
| C3.4 X1 answers grounded | D, O, T | `Contract/Request.lean` `AnswersGrounded`, `answer_accepted` | A, C | 2, 4: every ok-answer follows an accepted read of its request, no later than its effects (checked on the journal) |
| C3.5 X2 Stop | D | `Protocol.stop`, `StopDistinct` | none (`stop := False`) | 10: Stop delivered, receiver decides, nothing else ends |
| C3.6 X3 return, close | d | `release_step` | E (computed) | 10, 13: `xfer e e` returns; `close` of drained channels |
| C3.7 external contracts | form | — | none | not checked: a form, no theorem; `u`'s external input only (scenario 1) |
| C4.1 provisioning commit | D | `Witness/Provider.lean` | A, D, E | 4 |
| V-0 retention | d | — (recorded) | — | 4: provider's endpoints kept across provisioning and refusals |
| V-1 | T | `provisioning_correctness` | A, B, D, E | 4: new child, `s₀ ∈ Init_τ`, allowed by `Prov` |
| V-2 exact initial set | T | `provisioning_correctness`, `childHeld` | A, B, D, E | 4: owned set equality after the creating commit |
| V-2′ counterparts | T | `child_counterparts` | C | 4 (incl. self-request), 6 |
| C4.2 refusal | O | `Provider.Contract` | A | 4: no child, no transfer |
| C5.1 operations | D | `Witness/Registry.lean` | AdminRun, A, B | 1, 2 |
| R-1 entries owned | T | `registration_consistency` | B | 1, 2, 10 |
| R-2 retention | d | — (recorded) | — | 2, 10: registry keeps entries' endpoints |
| R-3 distinct, unreserved | d | `Consistent` | AdminRun | 2: duplicate name and `e₀⁻` refused |
| R-4 additions accepted | T | `additions_accepted` | A | 1, 2: each entry traced to an accepted request |
| R-5 lookup connects | T | `discovery_correctness` | A, B, C | 2, 3, 7, 10 |
| R-6 client keeps end | T | `c_owner_kept` | C | 2, 10 |
| registry ⇒ provider role | T | `provider_of_registry` | D | 4 |
| C6.0 RegistryRef | D | `RegistryRef` | B, C, E | 5, 6: decoded references |
| C6.1 E0 | D | `ProvisioningEnvironment`, `CreationEnvironment` | B (provisioning) | 5: by provisioning and by Create (gap in Lean runs) |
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
| provider independence (E3) | d | — | none | 8 |
| C6.3 fixed point | d | — | none | 6: Self row |
| C6.4 composition unit | T | `composition_unit`, `system_composition` | C | 5, 6, 7, 8, 11 |
| C6.5 reconfiguration | d | — | none | 10 |
| C6.5 creation independence | d (K7) | — | E | 10 |
| C6.5 dismantling | d | — | none | 10, 13 |
| C6.5 administration | d | — | AdminRun | 2: admin-only configuration through `e₀⁻` |
| C7 bootstrap | D | `valid_M0` | all | 1 |
| C9 P-1–P-7 | T | `Program.lean`, `Proofs/History.lean` | Run, B | 0 (`verification.md` §8), 11, 12 |
| C11.1 User | D, T | `userP`, `user_provenance` | AdminRun | 1, 2 |
| C11.2 Root | D, T | `rootP`, `root_*` | AdminRun | 1, 2 |
| K7 / D-I `term` only by self | T | `term_refused`, `D_I` | E | 10, 13 |

Items the Lean runs never exercise and Milestone 1 does (from the review of the runs): unregister
and reconfiguration; the Self, framing and substitution rows; E0 by registry Create; multi-link
inheritance; a shared provider across environments; Stop; graceful dismantling and `close`;
observed return; restore with an environment pending, delivered or accepted; self-requests;
refusal by the revised Registry witness.
