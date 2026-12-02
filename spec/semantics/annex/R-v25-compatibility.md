# Phase R — Historical Theorem Reconciliation (`S10`), Single-Model Architecture & Verification Plan

Status: **APPROVED — GATE R (Phase R Audit Frozen)**  
Normative authority: [`D1.0-constitution.md`](../D1.0-constitution.md)–[`D1.6-runtime.md`](../D1.6-runtime.md), [`D2-operations.md`](../D2-operations.md), [`traces/required.md`](../traces/required.md), and [`traces/forbidden.md`](../traces/forbidden.md).  
Companion master matrix: [`formal/core/guarantees.md`](../../../formal/core/guarantees.md) (`187` obligations).  
Audited historical baseline (`6593c1d`, read-only): `formal/lean/Entelia/Model/*`, `formal/tla/*`.

---

## 1. Resolution of `S10` — Expressiveness-Based Policy (No Historical Trace Inclusion)

**Normative policy:**
- **Neither raw nor broadly filtered historical v2.5 trace inclusion is required.** `D1.0–D2` is the sole normative source of truth.
- Historical v2.5 traces and proofs serve strictly as **reusable evidence, proof-pattern references, and regression baselines**—never as normative constraints on the 0.0.2 model.
- Intended product expressiveness is established through **explicit expressiveness witnesses proved directly over the approved D2 transition system** (in Phase E/C, aligned with `TR-1`–`TR-22`):
  1. Message passing & request–response (`TR-1`, `TR-2`),
  2. Dynamic child creation via `CreateRoot` and frozen `InvokeBinding` (`TR-1`, `TR-14`, `TR-19`),
  3. Agent `Rest`/`Defer` (`Option(Proposal)`) and await/resume on `Ready` results (`TR-1`, `TR-5`),
  4. `Existing` and tail-call `Fresh` `Forward` with distinct provenance vs. obligation ownership (`TR-7`),
  5. Cooperative Provider signal handling via `MsgEv` handlers (`D1.2` §5, `D1.3` §1),
  6. `Withdraw` on `Open` and unobserved-race `Pending` (`TR-6`),
  7. `NonRepeatable` crash recovery via reused `AssignWorker` and verified fenced `Resolve` (`TR-9`),
  8. Multi-obligation cancellation and reachability collection (`TR-8`, `TR-22`).

### Intentional Semantic Divergences (Including Observable Differences in Authorized Historical Scenarios)

| Historical v2.5 Behavior (`6593c1d`) | Approved 0.0.2 Behavior (`D1.0–D2`) | Witness |
|---|---|---|
| `KILL` on an already-ended target succeeded as a no-op (even skipping `.ctl` authority, `AF1`) | `Kill` requires live $y \in L \setminus \{\rho\}$ and authorization; `Dead` targets are refused (`forbidden` if unauthorized, `unknown` if authorized, `S12`) | `TR-8`, `TF-9` |
| `Withdraw` racing unreflected `Pending` (`Loc.comp`) refused the entire Agent batch (`AF2`) | Normalized over `E_live(x)`: `Withdraw` on `Pending(r, obs)` is **accepted**, allocates withdrawal interaction $j$, and preserves `Pending(r, obs)` unchanged (`S13`) | `TR-6`, `TF-16` |
| `Control` (`STOP`/`CONT`/`TERM`) and `Life` (`Active`/`Stopped`/`Ending`/`Ended`) were L1 engine primitives (`AF6`) | Eliminated from L1 (`S14a`): existence is $L = \mathrm{Reach}_\to(\rho)$ vs permanent `Dead`; cooperative signals run in Provider `Handler(MsgEv)` | `TR-5`, `TR-8` |
| Custom `EngineHandle` ($\Phi_e$) ran arbitrary handler logic on undeclared events (`AF6`) | Removed (`S8a`): replaced by fixed conservation-preserving `EngineDefault` (settling undeclared `EventRef` as `(Rejected, none)` and reflecting `CompEv`) | `TR-5`, `TF-13` |
| `doForward` dropped message `body` (`AF6`) and imposed no output-subtyping or `Delivery` guard | `Forward` permits explicit payload subject to target input contract, requires $\mathrm{out}(y) \le_{\mathrm{check}} \mathrm{out}(x)$, refuses `i ∈ dom(Delivery)`, and supports tail-call `Fresh` `Forward` where `y = child(j)` survives parent death | `TR-7`, `TF-5` |
| `parent_open` / `creation_ref_held` required parent alive whenever child alive (`Close.lean`) | Replaced by reachability `Collect_full`: tail-call `Fresh` `Forward` allows `y` to stay alive via `owner(i) → y` after `parent(y)` is collected | `TR-7`, `TR-22` |
| Unconditional `dispatch_at_most_once` (`c.exec x ≤ 1`) disallowed physical retries | `EffectPolicy` permits physical retries for `ReadOnly`/`Idempotent`/`Deduplicated` while protecting `Uncertain` `NonRepeatable` effects via `Delivery` | `TR-9`, `TR-10`, `TF-6` |
| `SendRef` primitive + `Principal` (`User` vs `Exec`) | Uniform `ExecId` $X = \mathbb{N}^*$, $\rho = []$; unified D1.2 `Authorized`, D1.5 ceilings $\mathcal{A}$, frozen `Bindings`, and revocable $G$ (`S17c`, `S19`) | `TR-1`, `TR-15` |

---

## 2. Audited Historical Theorem Classification (`formal/lean/Entelia/Model/` & `formal/tla/`)

> **Strict Classification Vocabulary:** Every historical theorem family is assigned **one** of **`PRESERVE`**, **`ADAPT`**, **`REPLACE`**, or **`RETIRE`** based on direct inspection of actual Lean theorem signatures in `6593c1d`. **A theorem classified `PRESERVE` or `ADAPT` is NOT yet proved for D1–D2** (all D1–D2 Lean proofs start `Pending` in Phases E and C). **Finite TLA+ model checking is bounded verification, never an unrestricted mathematical proof.**

### 2.1 Lean Theorem Families (`formal/lean/Entelia/Model/`)

| Module (`6593c1d`) | Audited Theorem Signatures | Class | Phase | Exact 0.0.2 Proof Obligation & Correction Notes |
|---|---|---|---|---|
| `Invariant.lean` | `ExecId.creation_owner`, `child_creation`, `creation_child`, `creation_injective` | **`PRESERVE`** | Phase E | Exact bijection $I \cong X \setminus \{\rho\}$ over $X = \mathbb{N}^*$ (`D1.1` §1.2). |
| `Invariant.lean`, `Locations.lean`, `Frame.lean` | `inv_init`, `Conserved.transfer`, `Born_tick`, `fresh_unborn`, `At_*`, `Live_*`, `stripE_ref`, queue framing | **`ADAPT`** | Phase E | Adapt to genesis $\Sigma_{\mathrm{full},0}$ (`D1.6` Part IV §2), 4-constructor `Phase`, total `Realize*` constructors, and unified `ProcessEvent` (`D2` §1.5). |
| `GlobalValidity.lean`, `Preserve.lean` | `inv_step`, `inv_reach`, `structural_validity`, `resource_conservation`, `effect_ref_correspondence` | **`ADAPT`** | Phase E / C | **Distinguish structural vs. substantive conservation:** 4-way partition $r(i)+c(i)+d(i)+z(i)=1$ is definitional on `Phase`; **substantive conservation obligations** proved across `Step` are: allocation integrity ($\mathrm{dom}(\mathcal{I}) = \{(x,n) \mid x \in \mathrm{Born} \land n < N(x)\}$), interaction linearity (unique `Open` holder, fixed `owner(i)`, zero ref duplication/forging), bidirectional queue–phase correspondence, settlement finality, and `Collect_full` integrity. |
| `Causal.lean`, `Integrity.lean` | `causal_step`, `globalInv_step`, `completion_matches_resolution`, `ready_matches_resolution`, `held_unresolved`, `outcome_immutable`, `consumed_is_resolved` | **`ADAPT`** | Phase E | Adapt `outcome_immutable` (settlement finality) via external proof-only ghost history (`S17a`); strengthen with per-interaction `ObsEv < CompEv` causality (`Selectable`, `TF-20`). |
| `Close.lean` | `close_node`, `inv_close`, `Conserved.close`, `BoxWF.empty'` | **`REPLACE`** | Phase E | Replace subtree `closeSubtree` with 1-step idempotent reachability `Collect_full` (`D1.2` §5, `D2` §1.5): zero zombie cycles, ghost preservation of previously settled outcomes (`TR-22`), and `S17d` deferred-collection equivalence (`G-d2-4`). |
| `Guarantees.lean` (monotonicity & dead) | `complete_fin_mono`, `fin_mono`, `resolved_never_reopens`, `ended_final`, `ended_requests_nothing`, `grants_authorized` | **`ADAPT`** | Phase E | Adapt to `Phase.Finished` monotonicity, ghost finality, permanent `Dead` inactivity (`N(x)` frozen on `Dead`), and $G$ confinement (`S19`). |
| `Guarantees.lean` (parent/subtree) | `creation_ref_held`, `parent_open`, `close_ends_subtree` | **`RETIRE`** | — | Superseded by reachability `Collect_full` and tail-call `Fresh` `Forward` (`TR-7`). |
| `Cancellation.lean` | `withdraw_records`, `withdrawQ_records`, `withdrawn_final`, `withdraw_by_requester` | **`ADAPT`** | Phase E | Adapt to `S13` `Withdraw` over `E_live(x)` (`Open → Cancelled`, `Pending` preserves settled result, `TR-6`, `TF-16`; fixes `AF2` & `AF5` owner check). |
| `EndValue.lean` | `finish_records`, `close_records`, `kill_records_none`, `agent_end_value` | **`RETIRE`** | — | Separate `EndValue` lifecycle field eliminated; results belong strictly to Interactions (`D1.2` §3) with ghost `(Cancelled, none)` on `Kill`/collection of `Open` interactions (`TR-22`). |
| `SendRefs.lean`, `Authority.lean` | `rightsOf_can`, `sent_authorized`, `reachable_sent_authorized`, `end_authorized` | **`REPLACE`** | Phase E / C | Replace `SendRef` authority with D1.2 `Authorized`, D1.5 semilattice attenuation ($A_{\mathrm{child}} \preceq A_{\mathrm{parent}}$), non-amplifying $G$, and `Kill` authorization closing `AF1` (`S12`). |
| `Authority.lean` (`Control`) | `Control.apply_not_ended` | **`RETIRE`** | — | L1 `Control` eliminated (`S14a`). |
| `Actors.lean` | `ActorStep`, `ProtoStep`, `EndedAt`, `KeepMsg` | **`ADAPT`** | Phase E | Adapt `KeepMsg` frame condition (`TR-7`) and `Dead` permanence to the 3 operation classes (`Class E`, `Class I`, `Class M/P`). |
| `Agent.lean` (core batch & view) | `applyReqs_*`, `view_queue_independent`, `default_never_invents_success`, `state_follows_graph`, `consume_not_twice`, `retry_creates_nothing` | **`ADAPT`** | Phase E / C | Lift from single global `Program` to heterogeneous multi-Provider $\mathcal{K}(x) = (p_x, s_x, c_x)$ (`AF7`, `FC3`) and unified `ProviderCommit` (`D2` §3.1): strictly separate **Kernel Structural Safety** ($\forall$ submissions, incl. $G_A$/$R_h$) from **Faithful-Worker Refinement**. |
| `Agent.lean` (`EngineHandle`) | `Phi_restores`, `engine_handling_contract`, `beginEnd_not_twice` | **`RETIRE`** | — | Custom `EngineHandle` (`S8a`) and L1 `Ending` (`S14a`) eliminated; `EngineDefault` proves `default_never_invents_success` (`TF-13`). |
| `Concurrent.lean` (`dispatch_at_most_once`) | `dispatch_at_most_once` (unconditional `c.exec x ≤ 1`) | **`REPLACE`** | Phase C | **Replaced** by five exact 0.0.2 guarantees (never claiming universal physical exactly-once execution): (1) logical settlement uniqueness (ghost finality), (2) authorized dispatch (`BeginExternalDispatch` checks full current authority, `TF-21`), (3) fencing integrity (`Assign(x) = (w, ep)`, monotonic `NextEpoch`, `TF-8`), (4) prevention of unauthorized redispatch of `Uncertain` `NonRepeatable` effects (`i ∈ dom(Delivery)` refusal, `TF-6`, `TF-22`), and (5) conditional external deduplication (`EffectPolicy` `CONTRACT`). |
| `Concurrent.lean` (refinement & ABA) | `cstep_refines`, `concurrent_refines`, `concurrent_validity`, `CStep.rev_le`, `concurrent_no_aba`, `stale_view_never_commits`, `independent_commit_keeps_view` | **`ADAPT`** | Phase E / C | Fix `AF3`/`AF4`/`AF16`: prove strict `Assign(x) = (w, ep)` fencing, `snapRev = rev(x)` ABA protection across **all** `ProviderCommit` modes (including `Event(e)`), `S1`/`S13` `rev` witness preservation, and honestly scoped `independent_commit_keeps_view` (non-interfering commits only). |
| `Durability.lean` | `crash_preserves_committed_state`, `recovery_idempotent`, `crash_loses_only_volatile`, `runtime_refines`, `recovery_preserves_validity`, `reexecution_preserves_identity`, `crash_transparent` | **`ADAPT`** | Phase E / C | Prove `RecoverCrash` preserves $\Sigma_{\mathrm{dom}}$, `Sessions`, `NextEpoch`, `rev`, `Receipts`, and $\mathrm{Valid}_{\mathrm{full}}(\Sigma')$ while marking `NonRepeatable` `Dispatched` entries `Uncertain` (`TR-18`, `AF8`/`AF12`). |
| `Progress.lean`, `Liveness.lean` (active) | `wf_leads_to`, `run_reach`, `completion_reflectable`, `held_resolvable`, `ready_consumable`, `deferred_event_nonblocking`, `rest_does_not_block_input`, `new_input_enables_handling`, `completion_eventually_reflected`, `queued_eventref_leaves`, `intent_eventually_dispatched`, `undeclared_message_leaves` | **`ADAPT`** | Phase E | Fix `AF5` (`IsRun`/`IsCRun` wiring) and **decompose liveness explicitly into five distinct stages** under explicit D2 enabledness, Provider behavior, worker availability, and weak-fairness `ASSUMED` hypotheses: (1) *queue removal*, (2) *actual reflection* (`Pending → Ready`, subject to `ObsEv < CompEv` `Selectable`), (3) *result availability* (`Ready → Consume`), (4) *settlement* (`Open → Pending`), and (5) *execution collection* (`Dead` pruning via `Collect_full`). |
| `Progress.lean` (`Ending`) | `ending_finishable`, `ending_not_blocked` | **`RETIRE`** | — | L1 `Ending` lifecycle mode eliminated (`S14a`). |
| `Safety.lean`, `Uniformity.lean` | `system_safety`, `runs_safe`, `step_uniform`, `reach_uniform` | **`ADAPT`** | Phase E / C | Adapt to unified D2 `Step` safety over $\Sigma_E$ (Phase E) and $\Sigma_{\mathrm{full}}$ (Phase C) with uniform Provider-agnostic Kernel rules. |
| `Expressiveness.lean` | `message_passing`, `dynamic_spawn`, `request_response`, `await_rests`, `await_resumes`, `awaitAll_rests`, `awaitAll_resumes` | **`ADAPT`** | Phase E | Prove expressiveness witnesses directly over D2 `Step` (replacing historical trace inclusion per §1, aligned with `TR-1`–`TR-22`). |

### 2.2 Historical TLA+ Models (`formal/tla/` — Bounded Model Checking Only)

| Model (`6593c1d`) | Class | Phase | Bounded Verification Scope (`AF14`, `FC5`) |
|---|---|---|---|
| `AbstractV24.tla` | **`REPLACE`** | Phase E | Bounded check of D1.2/D2 `Phase`, `Q`, `Collect_full`, `S13`, `S17d`, and `Selectable` (`ObsEv < CompEv`) over finite executions/interactions. |
| `DurableV24.tla` | **`REPLACE`** | Phase E | Bounded check of live epoch fencing (removing vacuous `lease = i => epoch = w[i].ep`), stale-epoch rejection (`TF-8`), `DisconnectWorker`/`ReleaseAssignment` retried dispatch (`TR-10`), `NonRepeatable` crash → `Uncertain` → `AssignWorker` → recovery `Resolve` (`TR-9`, `TF-6`), post-assignment `Restrict` blocking `BeginExternalDispatch` (`TF-21`), and context-mutating `Handler` commits (`M5`, `AF3`). |

---

## 3. Single Formal Model Architecture (`Phase E ↪ Phase C ↪ Phase X`)

Phase E and Phase C MUST formalize **one unified model**—never two incompatible operational semantics:

```mermaid
flowchart TD
    E1["Phase E — Layer 1: Execution & Provider Kernel (Σ_E = (Σ_X, K))"] --> E2["Phase E — Concurrency, Fencing, Durability & Liveness"]
    E1 --> C1["Phase C — Full Unified State (Σ_full = Σ_dom × Σ_proto)"]
    E2 --> C2["Phase C — Core Registry, Linking, Authority, Data, Receipts & Delivery"]
    C1 --> C2
    C2 --> C3["Phase C — Projection & Refinement Theorem: π_E(Step_full) ⊆ Step_E ∪ Stutter"]
    C3 --> X1["Phase X — Verified Lean Oracle + Rust Core + 45-Trace Differential Parity"]
    X1 --> PX["Post-X — SDKs, Stdlib, Durable Store, Workspace, Distributed Engine"]
```

- **Exact Projection & Stuttering Refinement (`Phase C → Phase E`):**
  Let $\pi_E : \Sigma_{\mathrm{full}} \to \Sigma_E$ project $(\Sigma_{\mathrm{dom}}, \Sigma_{\mathrm{proto}}) \mapsto (\Sigma_X, \mathcal{K})$. Every full D2 transition $\mathrm{Step}_{\mathrm{full}}(\Sigma, q, \Sigma', \mathrm{reply})$ MUST satisfy:
  $$\mathrm{Step}_{\mathrm{full}}(\Sigma, q, \Sigma', \mathrm{reply}) \;\implies\; \pi_E(\Sigma') = \pi_E(\Sigma) \;\lor\; \mathrm{Step}_E(\pi_E(\Sigma), \bar{q}, \pi_E(\Sigma'))$$
  - **Stuttering steps ($\pi_E(\Sigma') = \pi_E(\Sigma)$):** Every refused request (`Refused`), every authorized replay (`Receipts`), every Registry operation (`Register`, `Publish`, `Deprecate`, `Retire`, `Preview`), every Data operation (`PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject`), `CreateScope`, `Restrict` (when no $G$ pruned), and every Runtime protocol operation (`Authenticate`, `RevokeSession`, `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash`).
  - **Execution steps ($\mathrm{Step}_E$):** Every accepted Class E Effect, Class I transformation (`ProcessEvent`, `EngineDefault`, `Collect_full`), `ProviderCommit`, `GrantAccess`/`RevokeAccess`, `Restrict` (with $G$ pruning), and `RevokeScope` (`CancelAll ; Collect_full`).
- **Three Strictly Distinct Proof Obligations (Preserved Throughout E and C):**
  1. **Kernel Safety ($\forall$ submissions):** Conservation, linearity, `Valid_full`, authority confinement, structural $G_A$/$R_h$, fencing, `Valid_data`, refusal integrity — holds unconditionally even for buggy/malicious Workers (`G-prog-16`).
  2. **Faithful Heterogeneous Provider Refinement:** Conditioned on honest Worker evaluation (`G-prog-21`, `G-sec-11`) across heterogeneous $\mathcal{K}(x) = (p_x, s_x, c_x)$ (`AF7`, `FC3`).
  3. **Deterministic Agent Evaluation & Replay:** Conditioned on pure, deterministic, terminating Agent `Transition_s`/`Handler_s` (`G-prog-20`, `G-prog-22`) + Engine ACID & Robustness.

---

## 4. Phase E, C, X & Post-X Verification Plan

*(Exact per-phase and per-status obligation counts are derived programmatically from [`formal/core/guarantees.md`](../../../formal/core/guarantees.md) rather than maintained as independent manual totals.)*

| Phase | Scope & Core Deliverables | Exit Criteria |
|---|---|---|
| **Phase E** | Normalized `Entelia.Kernel` in Lean (`Σ_E = (Σ_X, K)`: `Domains`, `State`, `Ops`, `Preservation`, `Safety` — zero `sorry`/`admit`/untracked axioms) + replaced bounded TLA+ models (`Abstract002.tla`, `Durable002.tla` fixing `AF14`). | All Phase E Lean obligations (`Σ_E`-scoped) transition from `PENDING (Lean Proof)` to `PROVED`, and bounded TLA+ obligations (`G-disp-9`, `G-dur-9`, `G-sched-5`) transition to `MODEL_CHECKED (Bounded)`. Deferred physical collection (`G-d2-4`) remains optional and non-blocking. |
| **Phase C** | Unified `Entelia.Core` extending `Entelia.Kernel` over $\Sigma_{\mathrm{full}}$ (`Registry`, `Link` + sound $\le_{\mathrm{check}}$, `BuildEnv`, $(\mathcal{A}, \preceq, \wedge)$, $G$, `Objects`/`Retained`/`GC`, `Sessions`, `Workers`/`Assign`/`NextEpoch`/`Delivery`, `rev`, `Receipts` `S3-b` Option A, `RecoverCrash`, totality/soundness/completeness/refusal-integrity, projection/stuttering theorem `π_E`). | All Phase C Lean obligations transition to `PROVED`. |
| **Phase X** | Independent Lean Core oracle verification (`G-d2-10`: oracle soundness against `Admissible`, fresh-legal acceptance completeness, refusal correctness & integrity, totality, determinacy where specified, admissible-result membership for relational ops) + refcount refinement (`G-ret-2`) + Rust `core/kernel/` differential parity across all 45 traces (`TR-1`–`TR-22`, `TF-1`–`TF-23`), triaged mutations, `MemStore` receipt durability (`AF12`), reference driver conformance, and formal docs regenerated from discharged Phase R matrix (`AF16`). | All Phase X Lean proofs, differential/mutation tests, and reference Store/driver contract evidence discharged. |
| **Post-X** | Cross-language SDKs, stdlib/`agent:general` harness (`AF17`), persistent SQL/WAL store fault-injection, Workspace CAS/containment/sandbox isolation, and distributed multi-engine runtime. | Post-X `CONTRACT` evidence and platform test suites discharged. |

*(Zero contradictions in approved D1–D2 were discovered during Phase R reconciliation.)*
