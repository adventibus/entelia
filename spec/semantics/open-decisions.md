# Open Semantic Decisions and Formalization Choices (Non-Normative Register)

Status: **NON-NORMATIVE — TRACKING REGISTER**  
Rule: Unresolved decisions are kept **strictly outside** approved normative specifications (`spec/semantics/D1.0-constitution.md`–`D1.6-runtime.md`, and `D2`). No agent may resolve any item below silently via an implementation default. Each item must be explicitly decided by the designer at its target gate.

---

## Part A — Semantic Decisions (`S1–S19`: Product & Observable Behavior)

> **Phase D1–D2 & Phase R Status (ALL SEMANTIC DECISIONS FROZEN):** All 19 semantic decisions (`S1–S19`) are **APPROVED & FROZEN** (`S1–S9`, `S11–S19` in `D1.0–D2`; `S10` at Gate R in [`annex/R-v25-compatibility.md`](annex/R-v25-compatibility.md)). Zero unresolved semantic decisions remain.

### S1. Visibility of Current `Authority` in Program Evaluation (`View`) — **RESOLVED AT GATE D1.5 (Option A)**
- **Resolved in [`D1.5-composition.md`](D1.5-composition.md) §3.2 & [`D1.6-runtime.md`](D1.6-runtime.md) §3:** Dynamic $A_x$ is excluded from `View_agent`. Narrowing $A_x$ alone does not invalidate a computation snapshot (`rev(x)` does not advance on authority-only `restrict`), while every submitted Effect and authority-dependent operation MUST validate against **current** $A_x$ at `Commit`.

### S2. Registry Status Set and Transition Monotonicity — **RESOLVED AT GATE D1.4**
- **Resolved in [`D1.4-registry.md`](D1.4-registry.md):** `RegStatus = Registered | Published | Deprecated | Retired` (no `Disabled`); strictly monotonic transitions (`Registered → Published → Deprecated → Retired`, plus `Registered → Retired`); `Retired` keys never re-register; identical non-retired re-registration is idempotent without status change; different content under an allocated `DefKey` is forbidden.

### S3. Authenticated Replay, Rejection Integrity & Receipt Boundary — **RESOLVED AT GATE D1.6 (`S3-b` Option A)**
- **Resolved in [`D1.6-runtime.md`](D1.6-runtime.md) §3:**
  - Use authenticated replay followed by ordinary Engine `Commit` for fresh requests (**no global rejection-priority calculus**).
  - A `RequestKey` identifies a completed request evaluation (`S3-b` Option A): both **accepted commits** and **authenticated domain refusals** are durably recorded in `Receipts` (refusals preserve $\Sigma_{\mathrm{dom}}$ identically; retrying a completed refusal under changed conditions requires a new `RequestId`).
  - **Never recorded:** authentication failures and fresh stale-worker submissions.
  - **Mismatch / replay:** existing `RequestKey` with identical `ReqContent` (binding acting Execution + all semantically relevant content) replays cached `Reply`; mismatched `ReqContent` is refused `conflict` without overwriting its `Receipt`. Current authentication and response confidentiality govern all receipt access.
  - Permanent receipts without compaction in 0.0.2; `CommittedKeys := dom(Receipts)` derived. `Roots_J(Receipts)` retains only live reference-bearing response values (excluding `ReqContent` and refusal diagnostics, preserving `Valid_data`).

### S4. Structural Object Retention, Receipts, Archives & Opacity — **RESOLVED AT GATES D1.4 & D1.6 (`DERIVED` + `NORMALIZE`)**
- **Resolved in [`D1.1-domains.md`](D1.1-domains.md), [`D1.4-registry.md`](D1.4-registry.md) & [`D1.6-runtime.md`](D1.6-runtime.md) Part I:**
  - Reuse structural retention $\mathrm{Retained}(\Sigma) = \bigcup_{v \in \mathrm{Roots}(\Sigma)} \mathrm{Refs}(v) \cup \mathrm{Pins}$ with $\mathrm{Roots}(\Sigma) = \mathrm{Roots}_C(\Sigma_C) \cup \mathrm{Roots}_{\mathcal{J}}(\mathrm{Receipts})$ (retaining actual durable payloads including replayable receipt references).
  - No mandatory archive domain in Engine state (external archives or external templates retain objects via ordinary `Pins`).
  - Registry definitions (`ConfigContract.defaults` and registered $S_p$) remain strictly free of runtime `Ref(O)` ($\mathrm{Refs} = \varnothing$). Runtime data follows ordinary retention rules.
  - Objects are **opaque** to the Engine (immutable byte blobs stored externally in $\Omega$; no recursive inner-`Ref(O)` graph GC).

### S5. External Delivery Uncertainty, Provider Reconciliation & Administrative Cancellation — **RESOLVED AT GATE D1.6 (`NORMALIZE` + `DERIVED`)**
- **Resolved in [`D1.6-runtime.md`](D1.6-runtime.md) §2 & [`D2-operations.md`](D2-operations.md) §6.3–§6.4:**
  - **No independent `reconcile` or `decide` Engine semantics.** Reconciliation is Provider recovery computation verifying external status in $\Omega$ and submitting the verified outcome through existing authorized and fenced `Resolve(i, r)`. Administrative termination uses existing authorized cancellation (`Kill` / `RevokeScope`). Successful external outcomes (`Ok(v)`) are never fabricated administratively.
  - External uncertainty stays outside logical `Outcome`/`Phase`. `Delivery : I ⇀ (Dispatched(x, w, ep) | Uncertain)` stores only exact 4-tuple active dispatch bindings and durable `Uncertain` marks for crashed `NonRepeatable` external effects; `Settled` is derived from `Phase ≠ Open`, and absence from `Delivery` means **no currently recorded dispatch state** (never proves an external operation never physically occurred — obsolete `NotSent` semantics removed).
  - Recovery computation (leaving `Delivery(i) = Uncertain`) uses ordinary assignment and is strictly distinguished from re-executing a non-repeatable external operation (blocked by `BeginExternalDispatch`).

### S6. Resource Policy, Quotas & Mutable Accounting State — **RESOLVED AT GATE D1.6 (`CONTRACT`)**
- **Resolved in [`D1.6-runtime.md`](D1.6-runtime.md) §4:** Concrete resource accounting, budgets, rate limits, and quotas are **Provider/Runtime contracts**. No universal logical budget calculus is introduced into Engine state.

### S7. Effect of `restrict` Below a Live Execution's Declared Requirements — **RESOLVED AT GATE D1.5 (Option A)**
- **Resolved in [`D1.5-composition.md`](D1.5-composition.md) §1.2 & [`D1.6-runtime.md`](D1.6-runtime.md) §2:** `restrict` is permitted without auto-killing $x$ or refusing the restriction; subsequent disallowed operations and new physical dispatches are blocked (`Dispatchable` fails), while authorized settlement/cleanup remains permitted.

### S8. `EngineHandle` Removal and Runtime-Only Worker Faults — **RESOLVED AT GATE D1.3**
- **Resolved in [`D1.3-provider.md`](D1.3-provider.md):** Removed custom `EngineHandle` ($\Phi_e$) in favor of `EngineDefault`; repeated Worker faults, retries, and backoff belong strictly to L4 Runtime without terminating logical executions or discarding committed Context.

### S9. `Value` Constructors, Numeric/String Canonical Domains, and Schema Compatibility — **RESOLVED AT GATE D1.1**
- **Resolved in [`D1.1-domains.md`](D1.1-domains.md):** Only `Ref(O)` is primitive in $V$; $\mathcal{N} = \mathbb{F}_{64}^{\mathrm{finite}} / (-0 \sim 0)$; $\mathcal{S} = \mathrm{UnicodeScalar}^*$; semantic subtyping $s \sqsubseteq t \iff \llbracket s \rrbracket \subseteq \llbracket t \rrbracket$; `Lit(v)` forbids `Ref(O)`. *(Wire decoder unsafe-integer policy remains in `spec/types/`.)*

### S10. Historical v2.5 Theorem Reconciliation (`6593c1d`) — **APPROVED AT GATE R (Expressiveness Policy)**
- **Frozen in [`annex/R-v25-compatibility.md`](annex/R-v25-compatibility.md) & [`formal/core/guarantees.md`](../../formal/core/guarantees.md) (`G-d2-9`):** Neither raw nor broadly filtered v2.5 trace inclusion is required; D1–D2 is the sole normative source. Intended product expressiveness is established through explicit D2 expressiveness witnesses (`TR-1`–`TR-22`). Audited historical v2.5 Lean/TLA+ theorems are classified strictly as `PRESERVE` / `ADAPT` / `REPLACE` / `RETIRE` (including `dispatch_at_most_once` → `REPLACE`, structural vs. substantive conservation, and 5-stage liveness), with all intentional divergences documented explicitly.

### S11. `Definition` Equality, Versioning, and `DepSpec` — **RESOLVED AT GATE D1.4**
- **Resolved in [`D1.4-registry.md`](D1.4-registry.md):** Syntactic schema equality $=_{\mathrm{syn}}$ + explicit stable equality on $S_p$; unique immutable `Definition` per `DefKey`; unified `DepSpec = CallContract × Cardinality`.

### S12. Dead-Target Behavior & `KILL` — **RESOLVED AT GATE D1.6 (`DERIVED`)**
- **Resolved (for D2 formalization):** Derived directly from `Destination` (`Existing(y)`) liveness ($y \in L(\Sigma_X)$) and permanent identity death (`Dead` is permanent, [`D1.2-execution.md`](D1.2-execution.md)). `Fresh` realization creates a new identity only when permitted by the Effect contract; `KILL` never creates executions and cannot target dead executions (preventing cross-execution existence leaks under `S3` confidentiality).

### S13. `Withdraw` Over Live `EffectRef` Domain (`Open` vs. `Pending`) — **RESOLVED AT GATE D1.6 (`NORMALIZE`)**
- **Resolved (for D2 formalization):** Normalized over the existing live `EffectRef` domain $E_{\mathrm{live}}(x)$ (`Open ∪ Pending`): `Open` settles the original interaction as `Cancelled`; `Pending` preserves its already-settled result and accepts the withdrawal without modifying the original interaction, while applying ordinary Engine Effect semantics to the withdrawal Effect itself (`AF2`).

### S14. L1 Signals Elimination, `Forward`, Post-`Withdraw` Messages & Event Causality — **RESOLVED AT GATES D1.2 & D1.6 (`NORMALIZE` + `DERIVED`)**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) (Gate D1.2):** Eliminated `Control` and `Mode` from L1; cooperative signals use `MsgEv` handlers; `KILL(x) := CancelAll(R(x)) ; Collect`.
- **Resolved at Gate D1.6 (for D2 formalization):**
  - *Forward (`NORMALIZE`):* Expressed via existing `Transfer` + `Deliver` transformations; preserves interaction identity `i` and original requester `owner(i)`; permits an explicitly supplied forwarded payload subject to the target contract; records the **immediate sender** in `MsgEv`; retains **no** independent forwarding history.
  - *Post-withdraw `KeepMsg` (`DERIVED`):* Preserves already-queued `MsgEv` according to the approved frame condition; former `EventRef` authority disappears automatically through ordinary `Phase` semantics (`refOf = none`).
  - *Event causality (`DERIVED`):* Derived from existing Queue ($Q$) and `EvId` identities; D2 specifies only explicit ordering constraints not already implied by queue selection semantics.

### S15. Snapshot Validity & Revision Witness Placement — **RESOLVED AT GATES D1.2/D1.3 & D1.6**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) §8 & [`D1.6-runtime.md`](D1.6-runtime.md) §3:** Universal Engine state stays minimal ($\Sigma_E = (\Sigma_X, \mathcal{K})$). `rev : X ⇀ ℕ` (`dom = L`) in D1.6 $\mathcal{J}$ is a snapshot-validation witness for observable execution state (`View(x)`/queue) only, preserving `S1` (unchanged by authority-only `restrict`); Engine validates current authority and cross-execution dependencies independently at `Commit`.

### S16. Agent State-Graph Enforcement ($G_A$ / $R_h$) — **RESOLVED AT GATE D1.3 (Option A)**
- **Resolved in [`D1.3-provider.md`](D1.3-provider.md) §1:** Engine `Commit` enforces declared structural constraints $(S, S') \in G_A$ / $R_h$ via the bound Provider specification without re-executing Worker computation.

### S17. Minimality Decisions — **RESOLVED AT GATES D1.2/D1.3**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) & [`D1.3-provider.md`](D1.3-provider.md):** Zero-payload `Phase.Finished` + proof-only ghost history (`S17a`); Agent `Option(Proposal)` (`S17b`); Auth Provider hosts authentication & User-proxy specs (`S17c`); atomic multi-effect transactions with per-boundary reachability closure (`S17d`, deferred physical collection only if proved equivalent in D2).

### S18. Linking Ambiguity & Executable Subtyping Checker — **RESOLVED AT GATE D1.5**
- **Resolved in [`D1.5-composition.md`](D1.5-composition.md) §2:** Reject ambiguous single-target matches unless `LinkSpec` resolves them (`S18a`); sound, potentially incomplete checker $s \le_{\mathrm{check}} t \implies s \sqsubseteq t$ for 0.0.2 (`S18b`).

### S19. Minimal Dynamic Cross-Execution Access Relation (`G`) — **RESOLVED AT GATE D1.5**
- **Resolved in [`D1.2-execution.md`](D1.2-execution.md) & [`D1.5-composition.md`](D1.5-composition.md) §1.2:** Single revocable $G \subseteq_{\mathrm{fin}} X \times X \times \mathrm{AccessRight}$ in $\Sigma_X$, bounded by recipient ceiling and grantor authority, pruned on `Collect`.

---

## Part B — Open Non-Observable Formalization & Encoding Choices (Deferred to Phases E / C / X)

These items concern proof engineering and Lean/TLA+/oracle representation only. They MUST faithfully preserve the observable semantics approved in `spec/semantics/`. *(Obsolete `FC7` D1 compression candidates have been removed—all adopted or superseded in `D1.1–D1.6`.)*

### FC1. Representation of Atomic Transactions vs. Primitive Steps *(Target: Phase E)*
- Whether to formalize multi-effect transactions via big-step `Transaction`, small-step `Step*` with commit boundary, or both linked by refinement (must preserve mandatory atomic commit and `S17d` per-boundary closure).

### FC2. Separation of `Σ_dom` and `Σ_proto` in Lean *(Target: Phase C)*
- Whether to encode $\Sigma_{\mathrm{full}} = \Sigma_{\mathrm{dom}} \times \Sigma_{\mathrm{proto}}$ as two paired Lean structures with projection $\pi_{\mathrm{dom}}$, or layered state machines linked by refinement.

### FC3. Multi-Program Provider Parameterization *(Target: Phase E / C)*
- How to lift heterogeneous multi-Provider/multi-program runs (`K(x) = (p_x, s_x, c_x)`) without duplicating single-program theorems (`AF7`).

### FC4. Encoding of `Legal`, `Admissible`, Replies, Nondeterminism & Executable Oracles *(Target: Phase C / X)*
- Structuring independent `Legal(Σ, op)` and relational `Admissible(Σ, op, Σ', reply)` in Lean for non-circular soundness, acceptance completeness, refusal correctness, and determinacy where specified.

### FC5. TLA+ Abstraction Boundaries for Concurrent/Distributed Engine *(Target: Phase E / Post-X)*
- Exact finite bounds, worker/crash parameters, and store abstractions so live epoch fencing (`AF14`), retried dispatch, `NonRepeatable` crash recovery (`AF8`), and handler mutation (`M5`) are exercised non-vacuously within tractable TLC runtime.

### FC6. Common Acceptance Relation & Separate Safety/Refinement Obligations — **CLOSED ARCHITECTURALLY AT GATE R**
- **Architectural resolution:** One common Engine acceptance relation (`Step`), with strictly separate proof obligations for **Kernel Safety** ($\forall$ submissions, zero Worker honesty/purity assumptions), **Faithful Heterogeneous Provider Refinement**, and **Deterministic Agent Evaluation & Replay** (`R-v25-compatibility.md` §3). Only non-observable Lean proof-engineering representations remain open during Phases E and C.
