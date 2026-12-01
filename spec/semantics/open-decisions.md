# Open Semantic Decisions and Formalization Choices (Non-Normative Register)

Status: **NON-NORMATIVE — TRACKING REGISTER**  
Rule: Unresolved decisions are kept **strictly outside** approved normative specifications (`spec/semantics/constitution.md`, and future `D1`/`D2` documents). No agent may resolve any item below silently via an implementation default. Each item must be explicitly decided by the designer at its target gate.

---

## Part A — Unresolved Semantic Decisions (Product & Observable Behavior)

These questions change what a user, agent, worker, host, or administrator can observe. Each requires an explicit designer decision before the relevant D1/D2 specification is frozen.

### S1. Visibility of Current `Authority` in Program Evaluation (`View` / Snapshot)
- **Target gate:** D1.3 (Agent domains) / D1.5 (Core Environment & Authority)
- **Option A — Excluded from `View`:** `View` exposes frozen environment metadata (e.g., bindings) but not dynamically narrowed `Authority`.
  - *Observable consequence:* A concurrent `restrict` does not invalidate an in-flight transition evaluation snapshot; narrowed authority takes effect when a proposed spawn or grant is validated (`FailedToCreate` or `Refused(forbidden)`).
- **Option B — Included in `View`:** Current `Authority` is part of the evaluation snapshot.
  - *Observable consequence:* Any `restrict` changes `View` and invalidates in-flight transition snapshots, forcing re-evaluation so program logic can inspect reduced rights before proposing requests.

### S2. Registry Lifecycle Transitions: Re-Publication, Disabling, and Retirement
- **Target gate:** D1.4 (Core Definition & Registry) / D2 (Normative operations)
- **Direction noted:** Prefer `Published / Deprecated / Disabled / Retired` and separate definition registration from publication.
- **Unresolved questions & competing options:**
  - *Re-publication:* **(A) Monotonic deprecation** (`Deprecated` can never return to `Published`) vs. **(B) Reversible publication** (explicit `republish` permitted while content matches immutable history).
  - *Re-enabling:* Whether `Disabled` can transition back to `Deprecated`/`Published` or is terminal prior to `Retired`.
  - *Re-registration after `Retired`:* **(A) Permanently barred** even for identical content vs. **(B) Permitted only for identical content** (matching immutable history), while different content under the same key is always forbidden.
  - *Effect of `Disabled` on frozen bindings:* Whether invoking a frozen binding to a `Disabled` definition produces `FailedToCreate` (accepted interaction settling `Failed`) or `Refused` (batch refusal).

### S3. Rejection Precedence, Replay Recognition, Authentication, and Fencing
- **Target gate:** D1.6 (Core Data, Policy & Runtime) / D2 (Normative operations)
- **Constitutional invariant already set in D0:** A reused `RequestId` with different operation content MUST NOT be treated as a successful replay of the original request.
- **Unresolved questions & competing options:**
  - *Total rejection priority order:* Exact precedence among `unauthenticated`, `forbidden`, `stale` (epoch/fencing), `invalid` (structural/schema), `unknown` (missing target), `conflict`, `in_use`, and `not_dispatchable` (e.g., whether an unauthenticated caller or stale worker sees `stale` before `invalid`, and how existence leakage across users is prevented).
  - *Replay recognition order:* **(A) Check replay after authentication/actor authorization** (prevents unauthorized callers from probing another principal's receipts) vs. **(B) Check replay before domain guards** (ensures an already-committed request still returns its cached reply even if domain state later changed).
  - *Payload mismatch on reused `RequestId`:* Exact rejection reason (`conflict` vs. `invalid`) and whether the mismatch attempt itself alters any protocol state.

### S4. Retention Roots, Archived State, Receipts, Definition Defaults, and Ghost History
- **Target gate:** D1.1 (Mathematical domains) / D1.6 (Core Data & Runtime)
- **Fixed by D1.1:** Ghost proof history ($\mathrm{Roots}_{\mathrm{ghost}}$) is structurally excluded from $\mathrm{Retained}(\Sigma)$ so proof devices never prevent garbage collection.
- **Unresolved questions & competing options:**
  - *S4a — Ended/archived execution records:* **(A)** Only non-ended executions ($\mathrm{Roots}_{\mathrm{live}}$) plus explicit `Pins` retain objects (ended execution archives do not block GC unless pinned) vs. **(B)** Archived/ended execution metadata belongs to $\mathrm{Roots}_{\mathrm{durable}}$ until explicit retention cleanup (`G-ret-9`).
  - *S4b — Receipts and object retention:* **(A)** Receipts store canonical content/digests without pinning referenced objects (allowing objects to be GC'd once no live/durable root or pin holds them) vs. **(B)** Receipts belong to $\mathrm{Roots}_{\mathrm{durable}}$ until receipt retention expires.
  - *S4c — Definition defaults & saved profiles:* **(A)** May contain `Ref(O)` and therefore belong to $\mathrm{Roots}_{\mathrm{durable}}$ while non-retired/active vs. **(B)** Forbid `Ref(O)` ($\mathrm{Refs}(v) = \varnothing$ enforced at registration/save), keeping definitions/profiles decoupled from `Objects`.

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

### S7. Effect of `restrict` When Narrowed Authority Drops Below a Live Execution's Declared Requirements
- **Target gate:** D1.5 (Core Linking, Environment & Authority) / D2 (Normative operations)
- **Direction noted:** `restrict` narrows logical authority immediately and revokes incompatible logical grants, without claiming to stop external physical work automatically; reporting an existing result is distinct from initiating new work.
- **Unresolved questions & competing options:**
  - **(A) Forward-blocking only:** `restrict` succeeds; existing execution remains open (and may still report/settle existing work), while any new child spawn, grant, or unassigned dispatch requiring stripped capabilities fails (`FailedToCreate` / `Refused(forbidden)`).
  - **(B) Immediate logical cancellation:** `restrict` transitions affected executions whose own requirements are no longer met into `Ending`/`Ended(Cancelled)` atomically.
  - **(C) Conditional refusal:** `restrict` is refused (`conflict`) if it would violate a live execution's declared baseline requirements unless a forced flag/kill is issued.

### S8. `EngineHandle` SDK Exposure and Runtime Fault Handling
- **Target gate:** D1.3 (Agent domains) / D2 (Normative operations)
- **Directions noted:** Retain `EngineHandle` semantics pending explicit review of its SDK exposure; keep runtime fault handling separate from logical lifecycle unless explicitly approved.
- **Unresolved questions:**
  - Whether `EngineHandle` is exposed in the 0.0.2 SDK surface or kept engine-internal only (resolving the current contradiction between `spec/sdk/agent-sdk.md` and `docs/plans/0.0.2-implement.md`), and how `EngineHandle` behaves when an agent is `Ending`.
  - Whether deterministic repeated host evaluation failures remain purely runtime/scheduler backoff & operator visibility (outside logical lifecycle) or gain an explicit logical fault/quarantine transition.

### S9. `Value` Constructors, Numeric/String Canonical Domains, and Schema Compatibility
- **Target gate:** D1.1 (Mathematical domains)
- **Unresolved questions & competing options:**
  - *S9a — Typed references in `Value`:* **(A)** Only `Ref(O)` (`ObjectRef`) is a primitive constructor of $V$ (with `FileRef` and `InteractionRef` derived as schema-validated `Record`s) vs. **(B)** `FileRef` and `InteractionRef` are also disjoint primitive constructors of $V$. (Wire encoding must keep any primitive reference constructor disjoint from ordinary user maps.)
  - *S9b — Numeric domain $\mathcal{N}$ and Unicode normalization $\mathcal{S}$:*
    - Numbers: **(1)** Finite IEEE-754 double-precision numbers normalized per RFC 8785 (`-0 = 0`, `1.0 = 1`, no `NaN`/$\pm\infty$, integers $> 2^{53}-1$ as strings) vs. **(2)** Distinct `Int(ℤ)` and `Float(𝔽_fin)` constructors vs. **(3)** Integers-only in logical core with decimals as strings.
    - Strings: **(1)** NFC-normalized Unicode scalar strings definitionally in $\mathcal{S}$ vs. **(2)** Arbitrary UTF-8 scalar strings with NFC applied only during hashing.
  - *S9c — Schema compatibility hook (`Compatible` in D1.5):* **(A)** Decidable syntactic structural subtyping $s_1 \le_{\mathrm{sub}} s_2$ proved sound for $\llbracket s_1 \rrbracket \subseteq \llbracket s_2 \rrbracket$ vs. **(B)** Exact syntactic equality $s_1 =_{\mathrm{syn}} s_2$ for 0.0.2 vs. **(C)** Full semantic subset $\llbracket s_1 \rrbracket \subseteq \llbracket s_2 \rrbracket$.

### S10. Compatibility Scope After Intentional Semantic Corrections
- **Target gate:** D2 (Normative operations) / Phase R (Obligation matrix)
- **Unresolved question:** Exact observation/refinement relation and compliant scope for the compatibility obligation against the historical v2.4/v2.5 Execution calculus, explicitly distinguishing meaning-preserving normalizations (`KEEP`/`NORMALIZE`) from intentional semantic corrections (`CORRECT`/`EXTEND`, e.g., unauthorized `KILL` of ended targets, `Control` events addressed to a `User`, `Stopped` outside-principal `withdraw`/`grant`).

### S11. `Definition`, `Interface`, `Implementation`, Versioning, and Composition Boundaries
- **Target gate:** D1.4 (Core Definition & Registry) / D1.5 (Core Linking)
- **Unresolved questions & competing options:**
  - *Multi-implementation per interface:* Can multiple `Implementation`s satisfy the same `Interface` under distinct `DefKey`s, or under one `(Name, Version)`?
  - *Versioning target:* Does `Version` in `DefKey = Name × Version` version the `Interface`, the `Implementation`, or the `(Interface, Implementation)` pair (i.e., whether changing implementation code alone requires a new `DefKey` version)?
  - *Common vs. kind-specific `Interface`:* Exact fields shared by `Agent` and `Native` interfaces vs. kind-specific declarations (state graph `G_A`, declared business events, effect policy, worker requirements).
  - *`Import` / `Slot` placement:* Whether `Import`s and `Slot`s are intrinsic to `Interface` identity or separate composition metadata, and the structural definition of `Compatible(I_provided, I_required)` (beyond hash equality).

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
