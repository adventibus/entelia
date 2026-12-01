# Entelia Semantic Constitution (D0)

Status: **APPROVED — GATE D0 AMENDMENT 1 (Obligation-Driven Execution & Provider Architecture)**  
Scope: Fundamental architectural principles only. Detailed workflow, gate procedures, and artifact classification live in [`docs/plans/0.0.2-formal-v4.md`](../../docs/plans/0.0.2-formal-v4.md), [`formal/AGENTS.md`](../../formal/AGENTS.md), and [`spec/semantics/baseline-inventory.md`](baseline-inventory.md). Unresolved semantic decisions and open representation/formalization choices live in [`spec/semantics/open-decisions.md`](open-decisions.md).

---

## 1. World

Entelia distinguishes the durable logical system from the external world:

$$\mathcal{U} = \Sigma \times \Omega$$

- **The logical system ($\Sigma$)** is the durable, engine-managed state governed exclusively by atomic engine transactions. Logical invariants apply strictly to $\Sigma$.
- **The external world ($\Omega$)** — outside processes, networks, file bytes, LLM providers, sandboxes, remote services, humans, and physical clocks — is unmanaged and outside logical atomicity.

Physical failure (process crash, worker disconnect, API logout, lost reply, network partition) does **not** itself constitute logical execution termination. External execution, physical effects, persistent store durability, and concrete implementation conformance are governed by explicit contracts.

---

## 2. Execution

All logical participants — Auth, User, Agent, and Native executions — share one uniform Execution calculus rooted at a single bootstrap execution $\rho$. Except for $\rho$ (initial condition), every execution is created by an accepted Effect. They differ in how computation is performed (Provider contract), not in their logical resource obligations. Long-running executions are permitted.

Execution existence is **obligation-driven**: an execution is alive iff it is reachable from $\rho$ through live settlement obligations (`EventRef`s). Cooperative signals (such as pause or graceful drain) belong to Provider handlers, while forced termination acts through atomic cancellation of obligations and reachability collection; death is permanent (no resurrection), while logical finality does not prohibit archival, retention, or metadata management.

Three structural relations are strictly distinct:
- **Creation hierarchy** — derived from execution identity (historical provenance only; does not by itself force mortality).
- **Obligation graph** — derived from live `EventRef` ownership (governs execution existence and resource closure).
- **Authority scope** — governed by Core environments (enforces capability/data confinement and scope revocation).

Results belong to **Interactions**, not executions. Interactions pair a fixed requester resource (`EffectRef`) with a single linear settlement obligation (`EventRef`). Four planes remain strictly distinct: **Identifiers** (never confer authority), **Logical resources**, **Authority**, and **Physical representations** (witness or implement logical entities but never define identity or override validity).

*(Concepts named in Sections 2–4 identify semantic phenomena that D1 must account for; they are **not** a mandated list of independent mathematical primitives.)*

---

## 3. Composition

Definitions and Providers describe executable behavior and its contracts. Registration establishes stable definition identity independent of physical hashes. Linking and configuration resolve definitions into execution environments.

An execution's frozen environment fixes its program/provider binding, configuration, bindings, and authority scope across execution and recovery; management mutations never retroactively alter frozen meanings.

Execution capability and data-access ceilings may only narrow after creation; revoking an authority scope halts execution under that scope even when obligations from other executions exist. Interaction resources and delegated access rights are distinct from execution ceilings. Permission to report an existing result is distinct from permission to initiate new work. Narrowing logical authority or revoking logical grants does not by itself stop physical external work already in flight.

---

## 4. Computation and Commit

Providers define registration, computation, and execution-control contracts: registrars validate and freeze executable contracts, controllers coordinate execution and context, and workers perform computation. Only the execution kernel authorizes and commits logical state changes. Recoverable execution state MUST NOT depend on a particular worker instance. External API sessions represent authentication authority for an external actor to act on behalf of a long-lived logical User execution, never the execution's own lifetime.

Trust boundaries establish **distinct verification obligations** (without mandating duplicate transition systems if one acceptance semantics expresses them cleanly):
1. **Kernel safety** — logical invariants, resource conservation, authority confinement, and closure integrity MUST hold for *any* submitted proposal, independent of worker/controller proposal correctness (subject to store and implementation contracts).
2. **Provider refinement** — general execution behavior refines the bound Provider's contract (including non-deterministic external Effect and Auth providers under their respective contracts).
3. **Deterministic replay equivalence (Agent specialization)** — pure, deterministic evaluation under a bound Agent provider preserves replay equivalence across recovery.

Every committed transaction is atomic: it takes effect wholly or not at all, with no observable intermediate domain state (independent of formal representation). Protocol state is conceptually distinct from domain state so refused requests preserve domain state while recording protocol outcomes.

Retries must not duplicate logical settlements; a reused `RequestId` with different operation content MUST NOT be treated as a successful replay of the original request. Stale worker instances must not commit unauthorized changes.

---

## 5. Fundamental Laws

Core logical integrity rests on ten architectural laws (additional functional requirements, product features, and external contracts are specified separately):

1. **Identity integrity** — identities are uniquely allocated, never reused, and never change meaning.
2. **Resource conservation and settlement finality** — every interaction's requester result resources and settlement obligation obey one closed conservation law: every unsettled interaction has **exactly one** outstanding settlement obligation (existence and uniqueness); settlement discharges that obligation irreversibly; completion, ready result, and finished states neither lose, duplicate, nor forge resources.
3. **Authority confinement** — no operation takes effect without required authority; delegation only attenuates; execution capability and data-access ceilings never widen after creation; scope revocation prevents continued execution under revoked authority.
4. **Existence, finality, and closure integrity** — live executions are exactly those reachable from $\rho$ via live obligations (preventing unreachable cyclic leaks); dead executions are never resurrected and admit no further logical execution behavior; death and revocation atomically close all remaining resources.
5. **Atomic transaction semantics** — every logical operation and multi-request transaction commits wholly or not at all, with no observable partial domain state.
6. **Environment integrity** — frozen definitions, configurations, bindings, and scopes remain fixed across execution and recovery.
7. **Referential integrity** — every object referenced by a designated retention root must exist. Garbage collection must preserve this property.
8. **Execution isolation** — no computation directly mutates another execution's context or acts in another execution's name without authorized interaction or authentication.
9. **Recovery and replay integrity** — crashes, restarts, and retries preserve committed domain state, never duplicate logical settlements, and never treat a mismatched reused `RequestId` as a successful replay.
10. **Conditional progress** — under explicitly stated fairness and environment assumptions, enabled engine obligations and authorized legal operations can make progress. Safety must never be obtained by excluding legitimate behavior.

---

## 6. Mathematical Minimality

Entelia seeks the **smallest coherent mathematical model** sufficient to express its intended semantics and guarantees.

A concept is primitive only when it cannot be faithfully derived from existing concepts without losing required behavior, guarantees, or semantic distinctions:

- Prefer derived relations over independent state.
- Prefer structural invariants over duplicated bookkeeping.
- Prefer common transformations over unrelated special-case rules.
- Prefer concrete mathematical constructions over unnecessary abstract interfaces.
- Do not introduce a new object, state variable, transition, or axiom without identifying the semantic necessity it addresses.
- Eliminate redundant concepts and derive expressible concepts from simpler foundations.
- Preserve all distinctions required for authority, conservation, causality, observability, atomicity, and recovery.

Simplification MUST preserve intended semantics—never obtain apparent simplicity through opaque predicates, hidden assumptions, weakened semantics, or relocated complexity. Mathematical minimality is judged by the number and complexity of independent concepts, state components, transition rules, and assumptions, not by document length alone.

---

## 7. Semantic Authority and Layering

- **Sole source of truth:** Designer-approved documents in `spec/semantics/` define intended semantics. Formal models, proofs, implementations, and tests conform to them under [`formal/AGENTS.md`](../../formal/AGENTS.md).
- **Acyclic layering:** Common mathematical domains (`D1.1`) feed four acyclic semantic layers — **Execution** (`L1`: obligation-driven existence), **Provider & Proposal** (`L2`: computational contract), **Core Domain** (`L3`: composition, instantiation, and authority scope), and **Runtime & Recovery** (`L4`: physical realization, authentication, fencing, and receipts) — connected through explicit interfaces without circular dependencies.
- **Normalization & first-principles construction:** Sound structures from the historical calculus are reused where applicable (`KEEP` / `NORMALIZE`), defective ones corrected (`CORRECT`), redundant ones derived or removed (`DERIVE` / `ELIMINATE`), and missing ones added (`EXTEND`). Core semantics are defined from first principles rather than from pre-v4 guards or Rust structs.
- **Strict ordering:** Definitions (`D1`) precede operational rules (`D2`), which precede obligation freeze (`R`) and formalization/implementation (`E → C → X`). Unresolved semantic decisions require explicit designer approval and remain outside approved normative text (`spec/semantics/open-decisions.md`).
- Historical, superseded, and legacy artifacts recorded in [`spec/semantics/baseline-inventory.md`](baseline-inventory.md) carry zero normative authority.
