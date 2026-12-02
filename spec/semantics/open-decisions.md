# Open Semantic Decisions and Formalization Choices (Non-Normative Register)

Status: **NON-NORMATIVE — TRACKING REGISTER**  
Rule: Unresolved decisions are kept **strictly outside** approved normative specifications (`spec/semantics/D1.0-constitution.md`, and future `D1`/`D2` documents). No agent may resolve any item below silently via an implementation default. Each item must be explicitly decided by the designer at its target gate.

---

## Part A — Unresolved Semantic Decisions (Product & Observable Behavior)

These questions change what a user, agent, worker, host, or administrator can observe. Each requires an explicit designer decision before the relevant D1/D2 specification is frozen.

### S1. Visibility of Current `Authority` in Program Evaluation (`View`) — **RESOLVED AT GATE D1.5 (Option A)**
- **Resolved in [`D1.5-composition.md`](D1.5-composition.md) §3.2:** Dynamic $A_x$ is excluded from `View_agent`. Narrowing $A_x$ alone does not invalidate a computation snapshot when authority is not part of its observable input; however, every submitted Effect and authority-dependent operation MUST validate against **current** $A_x$ at `Commit` (never authorizing on stale authority).

### S2. Registry Status Set and Transition Monotonicity — **RESOLVED AT GATE D1.4**
- **Resolved in [`D1.4-registry.md`](D1.4-registry.md):**
  - *S2a:* `RegStatus = Registered | Published | Deprecated | Retired` (registration and publication distinct; no `Disabled` state—emergency restriction/revocation belongs to Engine authority semantics).
  - *S2b:* Strictly monotonic transitions (`Registered → Published → Deprecated → Retired`, plus `Registered → Retired`); `Deprecated` never returns to `Published`; `Retired` keys can never be re-registered even with identical content; identical re-registration of non-retired keys is idempotent without status change; different content under an allocated `DefKey` is always forbidden.

### S3. Rejection Precedence, Replay Recognition, Authentication, and Fencing
- **Target gate:** D1.6 (Core Data, Policy & Runtime) / D2 (Normative operations)
- **Constitutional invariant already set in D0:** A reused `RequestId` with different operation content MUST NOT be treated as a successful replay of the original request.
- **Unresolved questions & competing options:**
  - *Total rejection priority order:* Exact precedence among `unauthenticated`, `forbidden`, `stale` (epoch/fencing), `invalid` (structural/schema), `unknown` (missing target), `conflict`, `in_use`, and `not_dispatchable` (e.g., whether an unauthenticated caller or stale worker sees `stale` before `invalid`, and how existence leakage across users is prevented).
  - *Replay recognition order:* **(A) Check replay after authentication/actor authorization** (prevents unauthorized callers from probing another principal's receipts) vs. **(B) Check replay before domain guards** (ensures an already-committed request still returns its cached reply even if domain state later changed).
  - *Payload mismatch on reused `RequestId`:* Exact rejection reason (`conflict` vs. `invalid`) and whether the mismatch attempt itself alters any protocol state.

### S4. Retention Root Membership, Object Opacity, Receipts, and Defaults
- **Target gate:** D1.4 (Definition defaults) / D1.6 (Core Data, Receipts & Runtime)
- **Fixed by Gate D1.1:** $\mathrm{Retained}(\Sigma) = \bigcup_{v \in \mathrm{Roots}(\Sigma)} \mathrm{Refs}(v) \cup \mathrm{Pins}(\Sigma)$, $\mathrm{Valid}_{\mathrm{data}}(\Sigma) \iff \mathrm{Retained}(\Sigma) \subseteq \mathrm{dom}(\mathrm{Objects}_\Sigma)$, proof-only ghost history excluded, and schema $\mathrm{Lit}(v)$ forbids `Ref(O)` ($\mathrm{Refs}(v) = \varnothing$).
- **Unresolved questions & competing options:**
  - *S4a — Ended/archived execution records:* Explicit retention policy for queryable ended-execution archives (whether archived records remain in $\mathrm{Roots}(\Sigma)$ until explicit retention cleanup `G-ret-9`, or require explicit `Pins`).
  - *S4b — Receipts and object retention:* Governed by replay guarantees — if a receipt promises verbatim replay of a past reply payload carrying $\mathrm{Ref}(o)$, define whether receipts retain referenced objects until receipt expiry or whether replayed replies may point to GC'd objects.
  - *S4c — Definition defaults & registered $S_p$ (**RESOLVED AT GATE D1.4 — Option A**):* Runtime `Ref(O)` is forbidden ($\mathrm{Refs}(v) = \varnothing$) in registered `ConfigContract.defaults` and registered $S_p$ (`D1.4-registry.md` §2), keeping Registry completely independent of runtime `Objects`. Concrete execution configuration and Context may contain `Ref(O)` subject to D1.1 retention and D1.2 authority. (Saved configuration profiles remain to be confirmed in D1.6.)
  - *S4d — Opaque objects vs. structured object graphs:* Recommended for minimality that objects store opaque immutable byte content (no automatic recursive tracking of inner `Ref(O)`); if structured object graphs are required, `Retained(Σ)` must close transitively over object contents.

### S5. Authorization and Outcome Scope for Settling Uncertain External Effects
- **Target gate:** D1.6 (Core Data, Policy & Runtime) / D2 (Normative operations)
- **Direction noted:** Keep external uncertainty outside terminal interaction outcomes for now; distinguish assignment state, delivery knowledge, and recovery state.
- **Unresolved questions & competing options:**
  - *Who may settle an `Uncertain` non-repeatable execution:*
    - **(A)** Either a provider/reconciler (via fenced `reconcile`) or an authorized administrator (via `decide`) may settle with any terminal outcome (`Ok(v)`, `Failed`, `Cancelled`).
    - **(B)** Only `reconcile` may report `Ok(v)` / `Failed`, while administrator `decide` is restricted to `Failed` / `Cancelled` (unless explicitly granted override authority with provenance recorded).
  - *Interaction with concurrent late worker report:* Precedence and fencing rules when a lost worker reconnects and reports after uncertainty or reconciliation has begun.

### S6. Resource Policy and Mutable Accounting State
- **Target gate:** D1.6 (Core Data, Policy & Runtime) / D2 (Normative operations)
- **Unresolved questions & competing options:**
  - *Logical vs. runtime-only limits:* Which policy limits affect logical operation admissibility (`FailedToCreate` in L3, e.g., live child execution limit) vs. scheduling/backpressure delays only (e.g., rate limits)?
  - *Mutable accounting state (budgets, quotas, counters):* **(A) Durable domain state** (persisted atomically with transactions so crash recovery preserves exact budget accounting) vs. **(B) Runtime/provider-tracked accounting** outside L3 domain invariants.

### S7. Effect of `restrict` Below a Live Execution's Declared Requirements — **RESOLVED AT GATE D1.5 (Option A)**
- **Resolved in [`D1.5-composition.md`](D1.5-composition.md) §1.2:** `restrict` is permitted even when $A'_x$ drops below $x$'s own declared `requires`, without automatically terminating $x$ or refusing the restriction. Subsequent operations and new physical dispatches whose requirements are no longer met are blocked, while authorized settlement, cleanup, and result-reporting remain permitted. Already-dispatched physical work is not auto-stopped; explicit Scope Revocation remains distinct (`CancelAll ; Collect`).

### S8. `EngineHandle` Removal and Runtime-Only Worker Faults — **RESOLVED AT GATE D1.3**
- **Resolved in [`D1.3-provider.md`](D1.3-provider.md):**
  - *S8a:* Removed custom `EngineHandle` ($\Phi_e$). Undeclared events use common `EngineDefault` semantics preserving resource conservation, authority confinement, and settlement finality (no implicit forwarding authority, no silent obligation discard, no bypassed completion reflection; any forwarding destination/authority must be explicitly justified by existing contracts).
  - *S8b:* Repeated Worker faults, retry scheduling, backoff, health reporting, and operational visibility belong strictly to L4 Runtime; physical failure never terminates an Execution, discards committed Context, or settles outstanding obligations.

### S9. `Value` Constructors, Numeric/String Canonical Domains, and Schema Compatibility — **RESOLVED AT GATE D1.1**
- **Resolved in [`D1.1-domains.md`](D1.1-domains.md):**
  - *S9a:* Only `Ref(O)` is a primitive constructor of $V$; `FileRef`, `InteractionRef`, and `ExecutionRef` are schema-typed `Record`s.
  - *S9b:* $\mathcal{N} = \mathbb{F}_{64}^{\mathrm{finite}} / (-0 \sim 0)$ (no silent integer precision loss or silent coercion to strings); $\mathcal{S} = \mathrm{UnicodeScalar}^*$ preserves general user strings verbatim (intentional correction vs. historical `types.md:11`; identifier-specific normalization belongs to D1.4).
  - *S9c:* Semantic subtyping is $s \sqsubseteq t \iff \llbracket s \rrbracket \subseteq \llbracket t \rrbracket$; schema `Lit(v)` requires $\mathrm{Refs}(v) = \varnothing$.
- **Remaining follow-ups (owned by later gates):**
  - Wire decoder rejection policy for unsafe JSON integers (`spec/types/`).
  - Executable subtyping checker $\le_{\mathrm{check}}$ soundness ($s \le_{\mathrm{check}} t \implies s \sqsubseteq t$) and completeness policy (D1.5 / Phase C).

### S10. Theorem Reuse & Intentional Divergence from Historical v2.5 (`6593c1d`)
- **Target gate:** D2 (Normative operations) / Phase R (Obligation matrix)
- **Context (D0/D1.1 Amendment 1):** Because the Obligation-Driven Execution Calculus replaces `Principal`, `CreationRef`, `Life`/`Control`, and subtree mortality with root-reachability existence ($L = \mathrm{Reach}(\rho)$), strict v2.5 trace inclusion is no longer assumed.
- **Unresolved question:** Exact list of historical v2.5 invariants and theorems to preserve/adapt (conservation, linearity, ownership, queue semantics, fencing, recovery) vs. superseded v2.5 guarantees explicitly retired or moved to Core Authority Scope / Provider contracts.

### S11. `Definition` Equality, Versioning, and `DepSpec` — **RESOLVED AT GATE D1.4**
- **Resolved in [`D1.4-registry.md`](D1.4-registry.md):**
  - *S11a (Option A):* Syntactic schema equality $=_{\mathrm{syn}}$ inside `Definition` content equality; semantic subtyping $\sqsubseteq$ for compatibility; explicit stable equality representation required on registered $S_p$ (never assuming decidable equality of arbitrary executable functions).
  - *S11b:* Each `DefKey` identifies at most one immutable `Definition`; multiple `DefKey`s may share the same `Interface`.
  - *S11c (Option A):* `DepSpec = CallContract × Cardinality` (no separate `Import`/`Slot` primitives; selection filtering/pinning/exclusion live in D1.5 `LinkSpec`; compatibility is not authority).

### S12. `KILL` Authorization on a `Dead` Target (`AF1`)
- **Target gate:** D1.2 (Execution domains) / D2 (Normative operations)
- **Unresolved questions & competing options:**
  - **(A) Always require current `CanAccess(Σ, x, y, kill)` (Recommended):** On a `Dead` target ($y \notin L$), `KILL` succeeds as an authorized benign no-op **only** while $x$ still holds live authorization (e.g., an unreflected `Pending` interaction to $y$). Otherwise refused (`forbidden`), closing cross-execution existence oracles (`AF1`).
  - **(B) Require live target strictly:** Refuse `KILL(x, y)` whenever $y \notin L$, even on unreflected `Pending` races.

### S13. `withdraw` Racing an Unreflected Resolution (`Pending`, `AF2`)
- **Target gate:** D1.2 (Execution domains) / D2 (Normative operations)
- **Unresolved questions & competing options:**
  - **(A) Benign no-op on `Pending` (Recommended):** When requester `x` withdraws `i` while $\mathcal{I}(i) = \mathrm{Pending}$ (already settled before `reflect`), accept as a no-op (sequence-number handling finalized in D2) so an execution batch is not spuriously refused on a race invisible in its `View`.
  - **(B) Refuse on `Pending`:** Refuse the batch so the execution re-evaluates after `reflect` makes the result `Ready`.

### S14. L1 Signals/`Mode` Elimination (Resolved at Gate D1.2) and D2 Event Causality (`AF6`)
- **Resolved at Gate D1.2 ([`D1.2-execution.md`](D1.2-execution.md)):**
  - *S14a:* Eliminated `Control` and `Mode` from L1 ($\Sigma_X = (N, \mathrm{evN}, \mathcal{I}, Q)$); cooperative `STOP`/`CONT`/`TERM` move to L2 Provider signal handlers via `MsgEv`, and `KILL(x) := CancelAll(R(x)) ; Collect`. *(Intentional semantic change vs. v2.5 engine-enforced `STOP`/`TERM`; hard suspension if ever required belongs to L3/L4 policy.)*
- **Remaining D2 Event Causality decisions (Target gate: D2):**
  - *S14b — `forward` payload & `sender`:* Whether `forward` preserves or may update payload `body`, and whether `sender` on a forwarded `MsgEv` records the original requester or immediate forwarder.
  - *S14c — Post-`withdraw` remaining `MsgEv` & `ObsEv` reflection order:* Exact handling of a `MsgEv` whose `EventRef` was stripped by `withdraw` (`KeepMsg`), and ordering of multiple queued `ObsEv` reflections.

### S15. Snapshot Validity & Revision Placement — **RESOLVED AT GATE D1.2/D1.3**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) §8:** Universal Engine state stays minimal as $\Sigma_E = (\Sigma_X, \mathcal{K})$ (no independent `rev` component in universal L1/L2 state). Snapshot validity is a **universal Engine commit obligation** (binding computation to execution, input, exact selected Event, and all relevant snapshot dependencies; stale/duplicate/unauthorized submissions never mutate domain state). Concrete per-execution revision counters (`rev`), fencing, receipts, and replay mechanisms live in D1.6 Runtime protocol state (updating atomically with committed state; local `rev` alone is never assumed sufficient for cross-execution or authority dependencies).

### S16. Agent State-Graph Enforcement ($G_A$ / $R_h$) — **RESOLVED AT GATE D1.3 (Option A)**
- **Resolved in [`D1.3-provider.md`](D1.3-provider.md) §1:** Engine `Commit` enforces declared structural constraints $(S, S') \in G_A$ (`Transition`) and $(S, S') \in R_h$ (`Handler`) via the bound Provider specification (rejecting structurally invalid jumps even from buggy Workers/Controllers, without introducing Agent-specific execution machinery into the universal Kernel or re-executing Worker computation). Semantic correctness of Worker evaluation remains a faithful-Worker refinement obligation.

### S17. Minimality Decisions — **RESOLVED AT GATE D1.2/D1.3**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) & [`D1.3-provider.md`](D1.3-provider.md):**
  - *S17a:* Zero-payload `Phase.Finished` in $\Sigma_X$; settlement finality proved via proof-only ghost history (excluded from liveness, authority, `Roots(Σ)`, and physical retention; compaction preserves identity, allocation history, and non-resurrection).
  - *S17b:* Agent `Option(Proposal)` replaces Action ADT (`Transition → None` = Rest, `Handler → None` = Defer committing zero virtual admission/reflection/consumption/context changes).
  - *S17c:* Auth Provider hosts both authentication and User-proxy execution specifications (no separate User Provider); every User execution obeys identical invariants; API sessions remain independent of logical User execution lifetime.
  - *S17d:* Multi-effect transaction commits atomically with normative sequential Effect realization and per-boundary logical reachability closure (no externally observable intermediate tentative state; once unreachable at a boundary, an execution cannot issue/receive further Effects, confer authority, or be resurrected; inadmissible subsequent operations refuse the entire transaction atomically; deferred physical collection permitted only when proved equivalent in D2).

### S18. Linking Ambiguity & Executable Subtyping Checker — **RESOLVED AT GATE D1.5**
- **Resolved in [`D1.5-composition.md`](D1.5-composition.md) §2:**
  - *S18a:* Reject ambiguous single-target dependency matches unless `LinkSpec` explicitly resolves the ambiguity (zero implicit tie-breaking by registry order, worker availability, or arbitrary version ordering).
  - *S18b:* Approve a sound, potentially incomplete structural compatibility checker ($s \le_{\mathrm{check}} t \implies s \sqsubseteq t$) for 0.0.2; negative checker output is not proof of semantic incompatibility; checker soundness, checker completeness, and operational completeness remain distinct proof obligations.

### S19. Minimal Dynamic Cross-Execution Access Relation (`G`) — **RESOLVED AT GATE D1.5**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) §1/§5 & [`D1.5-composition.md`](D1.5-composition.md) §1.2:** Single canonical revocable relation $G \subseteq_{\mathrm{fin}} X \times X \times \mathrm{AccessRight}$ inside D1.2 Engine state $\Sigma_X$ (no `GrantId`, `SendRef`, grant lifecycle, global binding registry, or grant provenance; interaction-derived rights remain derived, never duplicated in $G$; bounded by recipient ceiling & grantor authority; ineffective under revoked scopes or dead endpoints; pruned by `Collect`). Exact grant/revoke authorization rules defined in D2.

---

## Part B — Open Representation, Compression & Formalization Choices (Non-Observable)

These items concern mathematical representation, minimality compression candidates, and Lean/TLA+/oracle encoding. They MUST faithfully preserve the observable semantics approved in `spec/semantics/`—if a compression candidate would alter any observable behavior, refusal, or guarantee, that semantic change MUST be promoted to Part A for explicit designer approval before adoption. (Prefix `FC` is kept disjoint from historical audit findings `AF1–AF17`.)

### FC1. Representation of Atomic Transactions vs. Primitive Steps
- **Decision:** Whether to formalize multi-request agent commits and atomic Core creations via (a) an explicit big-step `Transaction` relation over L1, (b) a small-step `Step*` reduction paired with an explicit observability/commit boundary, or (c) both linked by a refinement theorem.
- **Constraint (from D0):** Mandatory atomic transaction semantics (no observable intermediate domain state) must hold regardless of representation.

### FC2. Separation of `Σ_domain` and `Σ_protocol` in Lean
- **Decision:** Whether to encode `Σ_Core = Σ_domain × Σ_protocol` as two explicit Lean structures with a projection `π_domain`, or as separate layered state machines linked by a refinement mapping.

### FC3. Multi-Program Agent Model Parameterization
- **Decision:** How to lift the historical single-program `Agent.lean` / `Concurrent.lean` / `Durability.lean` theorems to heterogeneous multi-program `Prog : FrozenEnv → Program` systems without duplicating proofs.

### FC4. Encoding of `Legal`, `Admissible`, Replies, Nondeterminism, and Executable Oracles
- **Decision:** How to structure independent `Legal(Σ, op)` and relational `Admissible(Σ, op, Σ', reply)` predicates in Lean so specification totality, soundness, acceptance completeness, refusal correctness, and determinacy (where specified) remain non-circular and maintainable across both deterministic and nondeterministic operations.

### FC5. TLA+ Abstraction Boundaries for Concurrent/Distributed Engine (Phase E / Post-X)
- **Decision:** Exact finite state-space bounds, worker/crash/expiry parameters, and multi-engine store abstractions for TLA+ models so live epoch fencing, real retried dispatch, and context-mutating handlers (M5) are exercised non-vacuously within tractable TLC runtime.

### FC6. Single Acceptance Relation vs. Dual Transition Systems for Kernel Safety and Program Refinement
- **Decision:** Whether to state Kernel Safety and Program Refinement as two distinct proof obligations over one shared `Accept(Σ, q, Σ')` relation, or via two separate transition systems linked by refinement.
- **Constraint (from D0):** Both obligations MUST remain explicitly distinguished regardless of representation.

### FC7. Minimal-Calculus Compression Candidates (Investigated Incrementally in D1.1–D1.6)
- **Candidate normalizations/derivations to test (not pre-approved semantic decisions):**
  - `D1.1`: Derive `Parent`, `Root`, `CreationIx`, and `Subtree` from non-empty `ExecId = UserId × List⁺(ℕ)`.
  - `D1.2`: Canonical `Interaction` `Phase` map (`Open(Loc) | Pending | Ready | Finished`) from which `EventRef`, `EffectRef`, `P_in`, `P_out`, and `holdsOwn` are derived, plus common resource transformations (`Allocate`/`Transfer`/`Settle`/`Release`/`Immediate`) and unified `Close(T, r)` closure.
  - `D1.3`: Shared `View → Eval → Proposal → Commit` structure covering transitions, handlers, and `EngineHandle`.
  - `D1.5`: Unified `Dependency = (Name, Constraint, Cardinality)` covering both `Import` and `Slot`, declarative `Link(d, C, λ, a, B)`, local `Bindings` inside `Env`, `Create := BuildEnv ; AtomicSpawn`, and authority meet (`∧`).
  - `D1.6`: Structural object retention (`Retained(Σ) = Refs(DurableRoots(Σ)) ∪ Pins`) deriving/eliminating `holders`/`retainCount`, worker availability derived from worker/assignment state, and unified `Commit`/`Receipt` protocol.
