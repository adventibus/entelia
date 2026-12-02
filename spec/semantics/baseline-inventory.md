# Pre-D0 Baseline Inventory and Non-Destructive Preservation Record

Status: **RECORDED (P0 — Non-Destructive Baseline Isolation)**  
Base commit on `0.0.2-dev`: `6593c1d`  
Local preservation snapshot branch: `chore/pre-d0-snapshot` → commit `29b4739708b2656ff9eb9b439d23a62e3d404f34` (local-only, not pushed, no tags created)

---

## 1. Purpose

This document isolates the pre-D0 baseline **without deleting historical evidence**. Its purpose is to:

1. Record the recoverable snapshot of all committed, uncommitted, and relevant untracked work prior to D0.
2. Remove **normative authority** from historical, superseded, and legacy artifacts so no formalization, implementation, or review agent treats obsolete code, proofs, or plans as the definition of intended semantics.
3. Preserve all existing Lean, TLA+, Rust, Python, paper, audit, and plan files unchanged pending future gated phases (`D1 → D2 → R → E → C → X`).

---

## 2. Preservation Snapshot Verification

`chore/pre-d0-snapshot` (`29b4739708b2656ff9eb9b439d23a62e3d404f34`, parent `6593c1d`) was created via an isolated temporary index without modifying `0.0.2-dev`, `.git/index`, or the working tree. No credentials or secrets were included.

| Preserved File | State at Snapshot | Verified SHA-256 |
|---|---|---|
| `reference/runtime/driver/engine.py` | Modified (uncommitted) | `4c277489f51134c141252ce734e92d953b4fc6a7e7d72896075c06905acd335c` |
| `reference/runtime/kernel/CoreLib.lean` | Modified (uncommitted) | `58dcf21bbbd3c46b325f2a9c55427fbef13bd030ebcc328fbe78ece6380dfb19` |
| `docs/plans/0.0.2-formal-v3.md` | Untracked | `1bd5eb3b4335386904bfc07f1890fdf1e422b34f5ce58311a437aa2ce51b1f22` |
| `formal/core/definitional-audit.md` | Untracked | `e6dc9e2dcce11f239ecd9c72ddbb10b02592dc923bb18f4ad7c4014630ab9ba5` |
| `formal/core/guarantees.md` | Untracked | `1e6290060d8f2c75089e37daf494f43388cd3a2358dbdb64126f4f420120035f` |

**Inspected untracked directory — left untouched:**
- `eng/` — contains 24 leftover 0.0.1 demo/supervisor runtime result JSON files (`eng/workspaces/objects/results/{job-1,sup-1}/.../{1..4}.json`, dated `2026-12-01 00:30`). Excluded from the preservation commit and left untouched in the working tree.

---

## 3. Artifact Classification

| Classification | Normative Authority | Scope & Handling |
|---|---|---|
| **Normative (Proposed / Approved)** | **Sole source of truth once designer-approved** | Authoritative under `formal/AGENTS.md`. Frozen per designer gate. |
| **Active Design Input** | **None (input material only)** | Product and requirements context for D0–D2 and Phase R. Contradictions are resolved explicitly by the designer, never silently. |
| **Historical Baseline** | **None** | Substantial mathematical foundation (v2.4/v2.5 execution calculus, proofs, model checks, paper, reference runtime), **not** an immutable specification. Each existing Execution/Agent definition is reviewed individually in D1 under `KEEP` / `NORMALIZE` / `CORRECT` / `EXTEND` (preserving sound structures without carrying over accidental implementation details or defective rules merely because old theorems depend on them). |
| **Superseded Attempt** | **None** | Earlier Core/oracle/Rust/plan attempts with known definitional or soundness gaps. Frozen from further patching; excluded from normative reference until replaced in Phases C and X. |
| **Legacy (0.0.1 Residual)** | **None** | Artifacts referencing deleted 0.0.1 paths or runtimes. Must not be used to guide 0.0.2 specification, formalization, or implementation. |

### 3.1 Inventory by Directory

| Path | Classification | Notes |
|---|---|---|
| `spec/semantics/D1.0-constitution.md` | **Normative (Approved — Gate D0 Amendment 1)** | Approved minimal D0 Semantic Constitution (Obligation-Driven Execution & Provider responsibility split). |
| `spec/semantics/D1.1-domains.md` | **Normative (Approved — Gate D1.1 Amendment 1)** | Approved D1.1 Common Mathematical Domains (`X = ℕ*`, `ρ = []`, `I ≅ X \ {ρ}`, representable `O`, `Value`, `Schema`, `References`). |
| `spec/semantics/annex/D1.1-domains-review.md` | **Non-Normative Review Annex** | Baseline comparison (`6593c1d`), Amendment 1 notes, minimality classifications, examples/non-examples, counterexamples, and design rationale for D1.1. |
| `spec/semantics/D1.2-execution.md` | **Normative (Approved — Gate D1.2 incl. Authority Amendment 2)** | Approved D1.2 Execution & Engine Calculus ($\Sigma_X = (N, \mathrm{evN}, \mathcal{I}, Q, G)$ with universal `Authorized` contract and minimal revocable access relation $G$). |
| `spec/semantics/annex/D1.2-execution-review.md` | **Non-Normative Review Annex** | Semantic change record vs. `6593c1d`, eliminated structures, v2.5 theorem reuse map, traces, and 1-step tentative-state `Collect` proof sketch. |
| `spec/semantics/D1.3-provider.md` | **Normative (Approved — Gate D1.3 incl. Amendment 1)** | Approved D1.3 Provider Specialization (Agent, Effect + Workspace specialization, Auth boundary, Bootstrap $\kappa_{\mathrm{boot}}$). |
| `spec/semantics/annex/D1.3-provider-review.md` | **Non-Normative Review Annex** | Baseline comparison (`6593c1d`), end-to-end Bootstrap→Auth→User→Agent→Effect trace, `AF3`/`AF7`/`AF8` analysis, and resolved Gate D1.3 decisions (`S8`, `S15–S17`). |
| `spec/semantics/D1.4-registry.md` | **Normative (Approved — Gate D1.4)** | Approved D1.4 Core Definition & Registry (`Definition = Interface × Implementation`, `Deps : Name ⇀ CallContract × Cardinality`, `RegStatus = Registered | Published | Deprecated | Retired`, monotonic transitions, zero runtime `Ref(O)`). |
| `spec/semantics/annex/D1.4-registry-review.md` | **Non-Normative Review Annex** | First-principles rationale, `6593c1d` (`AF9`/`AF13`) comparison, minimality analysis, counterexamples, proof obligations, and resolved Gate D1.4 decisions (`S2`, `S11`, `S4c`). |
| `spec/semantics/D1.5-composition.md` | **Normative (Approved — Gate D1.5)** | Approved D1.5 Core Composition (meet-semilattice authority ceilings instantiating D1.2 `Authorized` & constraining $G$, `ScopeId` revocation, unambiguous `Link` + sound checker, `Env = (F_x, A_x)`, `BuildEnv`; `S1`, `S7`, `S18`, `S19` resolved). |
| `spec/semantics/annex/D1.5-composition-review.md` | **Non-Normative Review Annex** | First-principles rationale, `6593c1d` (`AF9`/`AF13`) comparison, minimality analysis, counterexamples, proof obligations, and resolved Gate D1.5 decisions (`S1`, `S7`, `S18`, `S19`). |
| `spec/semantics/D1.6-runtime.md` | **Normative (Approved — Final Gate D1.6)** | Approved minimal D1.6 Data & Runtime Realization ($\Sigma_{\mathrm{full}} = \Sigma_{\mathrm{dom}} \times \Sigma_{\mathrm{proto}}$, 13 domain + 7 protocol components: opaque `Objects`/`Allocated_O`/`Pins`, `Sessions ⊆ ActorId × X`, `Workers`/`Assign`/`NextEpoch` (`dom=L`)/2-state `Delivery`, `S1`-compatible `rev` witness, permanent durable `Receipts` with `S3-b` Option A, genesis & lifecycle coupling, Store/Quota/Workspace/physical-credential contracts). |
| `spec/semantics/annex/D1.6-runtime-review.md` | **Non-Normative Review Annex** | First-principles decision classification (`S3–S6`, `S10`, `S12–S14`), `6593c1d` baseline comparison (`AF3`/`AF4`/`AF8`/`AF9`/`AF11`/`AF12`/`AF14`), architectural component justification, counterexamples, and proof obligations. |
| `spec/semantics/D2-operations.md` | **Normative (Approved — Gate D2)** | Approved unified operational semantics over $\Sigma_{\mathrm{full}}$ (3 disjoint operation classes + `ProviderCommit` envelope, 6 integrated parts, non-circular `AuthOK`/`Legal`/`Admissible`/`Step`, lossless Value encodings, total realization constructors, `Fresh` Forward with transitivity, unified `ProcessEvent`, strict `snapRev = rev(x)` validation, existing D1 authority/reference contracts, dispatch-boundary auth, recovery assignment after restriction, `ReleaseAssignment`). |
| `spec/semantics/traces/required.md` | **Normative Trace Suite (Approved — Gate D2)** | 22 independent positive witness traces (`TR-1`–`TR-22`) covering all 6 operational groups and Gate D2 regression cases. |
| `spec/semantics/traces/forbidden.md` | **Normative Trace Suite (Approved — Gate D2)** | 23 independent negative/forbidden witnesses (`TF-1`–`TF-23`) guarding constitutional laws, security boundaries, `AF1–AF14`, and Gate D2 regressions. |
| `spec/semantics/annex/D2-operations-review.md` | **Non-Normative Review Annex** | Integrated operational coverage table, `Forward` D1 derivability report, `S17d` deferred-collection equivalence analysis, regression/`AF1–AF14` matrix, and formal proof obligations. |
| `spec/semantics/annex/R-v25-compatibility.md` | **Phase R Audit Deliverable (Approved — Gate R)** | Frozen `S10` expressiveness policy (no historical trace inclusion), audited v2.5 Lean/TLA+ theorem map (`PRESERVE`/`ADAPT`/`REPLACE`/`RETIRE`), unified single-model E→C projection/stuttering architecture, and Phase E/C/X verification plan. |
| `formal/AGENTS.md` | **Governance (Active)** | Formalization and implementation semantic authority rules (applies repository-wide). |
| `spec/semantics/baseline-inventory.md` | **Governance / Record (Active)** | This non-destructive baseline classification record. |
| `spec/semantics/open-decisions.md` | **Non-Normative Register (Active)** | Semantic decision register (`S1–S19` all approved & frozen; `FC6` architecturally closed; non-observable encoding choices `FC1–FC5` deferred to Phases E/C/X). |
| `docs/plans/0.0.2-formal-v4.md` | **Coordination Plan (Active, Non-Normative)** | Master formalization & verification coordination plan (`P0 → D0 → D1.1–D1.6 → D2 → R → E → C → X → Post-X`) and historical audit findings register (`AF1–AF17`). Not an independent normative semantic specification. |
| `docs/plans/0.0.2-whitepaper.md` | **Active Design Input** | Platform design vision and requirements context (contains open items M7–M20, M23). |
| `docs/plans/0.0.2-agent-general.md` | **Active Design Input** | Reference agent harness design requirements. |
| `formal/core/guarantees.md` | **Phase R/E Master Matrix (Approved — Gate E Frozen)** | 187-row Master Guarantee & Obligation Matrix (`177/177` historical `G-*` rows preserved + `10` `G-d2-*`); Phase E obligations discharged (`27` Lean `PROVED`, `3` TLA+ `MODEL_CHECKED (Bounded)`, `2` `ASSUMED (Boundary)`); Phase C/X/Post-X rows remain pending. |
| `formal/lean/Entelia/Kernel/{Domains,State,Ops,Preservation,Safety}.lean` | **Phase E Formalization (Approved — Gate E Frozen)** | Machine-checked 0.0.2 Execution & Provider Kernel over `Σ_E = (Σ_X, K)` (`D1.1–D1.3`, `D2` Parts 1–3): 0 errors, 0 warnings, 0 `sorry`/admit/custom axioms (`#print axioms` audited). |
| `formal/tla/{Abstract002,Durable002}.{tla,cfg}` | **Phase E Bounded Model Checks (Approved — Gate E Frozen)** | Bounded 0.0.2 TLA+ abstract & durable models verified via TLC 2.19 (347,033 distinct states, 0 errors, `RefinesAbstract002`, `EventuallyAssigned`/`EventuallyReflected`/`UncertainEventuallyRecovered`, 7/7 reachability witnesses, 5/5 planted-bug mutations caught; resolves `AF14`). |
| `spec/types/types.md`, `spec/sdk/agent-sdk.md` | **Active Design Input** | Wire-encoding and SDK draft contracts; subordinate to `spec/semantics/` once D1–D2 are approved. |
| `AGENTS.md`, `README.md`, `CONTRIBUTING.md`, `spec/README.md`, `runtime/README.md`, `docs/plans/0.0.2.md` | **Repository Navigation / Governance** | Top-level rules and entry points (`AGENTS.md` binds all agents to `formal/AGENTS.md`). |
| `formal/execution/core.md`, `formal/execution/v2.5.md` | **Historical Baseline** | v2.4/v2.5 execution model text; preserved as baseline for D1 normalization and Phase E. |
| `formal/lean/Entelia/Model/*`, `formal/lean/ModelChecks.lean`, `formal/lean/mutations-model.sh`, `formal/lean/Entelia.lean`, `formal/lean/lakefile.toml`, `formal/lean/lake-manifest.json`, `formal/lean/lean-toolchain` | **Historical Baseline** | Verified v2.4/v2.5 Lean execution/agent/concurrent/liveness baseline (unchanged in P0/D0; contains known findings `AF1–AF7`, `AF15` to address in D1/D2/R/E). |
| `formal/tla/*` | **Historical Baseline** | v2.4 TLA+ models (`AbstractV24.tla`, `DurableV24.tla`, matrix, mutations; unchanged in P0/D0; `AF14` deferred to D1.6/D2/R/E). |
| `formal/paper/*`, `formal/property-map.md`, `formal/README.md`, `formal/lean/README.md`, `formal/core/README.md` | **Historical Baseline** | Pre-v4 documentation/paper artifacts (contain v2.4 drift and stale counts; `AF16` preserved untouched, non-normative). |
| `reference/runtime/kernel/{Main,KernelLib,KernelCodec}.lean`, `reference/runtime/driver/{engine,kernel,sdk}.py`, `reference/programs/agent-general/*`, `reference/providers/*`, `reference/scenarios/*`, `reference/runtime/README.md`, `reference/README.md` | **Historical Baseline** | Executable v2.5 reference runtime and `agent:general` harness (unchanged in P0/D0; `AF17` deferred to Phase X / Post-X). |
| `formal/lean/Entelia/Core/Core.lean`, `formal/lean/mutations-core.py` | **Superseded Attempt (Removed from `0.0.2-dev`)** | Pre-v4 Core formalization (`AF8–AF9`). Removed in post-D0 cleanup; recoverable from `chore/pre-d0-snapshot` (`29b4739`) / `6593c1d`. |
| `formal/core/semantics.md`, `formal/core/definitional-audit.md` | **Superseded Attempt (Removed from `0.0.2-dev`)** | Earlier Core drafts/audits; removed in post-D0 cleanup; recoverable from `chore/pre-d0-snapshot` (`29b4739`). |
| `formal/STATUS.md` | **Superseded Attempt** | Temporary pre-v4 status note; preserved for audit trail only, non-normative. |
| `reference/runtime/kernel/CoreLib.lean`, `reference/runtime/kernel/CoreMain.lean` | **Superseded Attempt (Removed from `0.0.2-dev`)** | Pre-v4 Core oracle (`AF10`). Removed in post-D0 cleanup; recoverable from `chore/pre-d0-snapshot` (`29b4739`). |
| `core/kernel/*`, `Cargo.toml`, `Cargo.lock` | **Superseded Attempt (Removed from `0.0.2-dev`)** | Premature Rust Core port (`AF11–AF13`). Removed in post-D0 cleanup; recoverable from `chore/pre-d0-snapshot` (`29b4739`) / `6593c1d`. |
| `docs/plans/0.0.2-formal-v3.md` | **Superseded Attempt (Removed from `0.0.2-dev`)** | Superseded v3 plan; removed in post-D0 cleanup; recoverable from `chore/pre-d0-snapshot` (`29b4739`). |
| `docs/plans/0.0.2-formal.md`, `docs/plans/0.0.2-semantics.md`, `docs/plans/0.0.2-implement.md` | **Superseded Attempt** | Superseded v2.1/v2.4 plans; preserved non-normative for traceability. |
| `spec/sdk/vectors/agent-general-trace.json`, `spec/operations/README.md`, `spec/protocol/README.md`, `spec/stdlib/README.md` | **Superseded Attempt** | Non-replayable pre-v4 vectors and empty 3-line stubs; non-normative. |
| `.claude/agents/*`, `.claude/skills/*` | **Legacy (Removed from `0.0.2-dev`)** | 0.0.1 reviewer prompts referencing deleted 0.0.1 paths; removed in post-D0 cleanup (recoverable from `6593c1d`). |
| `eng/` | **Legacy (Removed from working tree)** | Leftover 0.0.1 demo output JSON files; removed in post-D0 cleanup. |
| `.entelia/`, `.venv/`, `.ruff_cache/`, `.hypothesis/` | **Local Tooling** | Gitignored local caches; left untouched. |
