# Entelia Semantic Constitution (D0)

Status: **APPROVED — GATE D0 (Normative Foundation)**  
Scope: Fundamental architectural principles only. Detailed workflow, gate procedures, and artifact classification live in [`docs/plans/0.0.2-formal-v4.md`](../../docs/plans/0.0.2-formal-v4.md), [`formal/AGENTS.md`](../../formal/AGENTS.md), and [`spec/semantics/baseline-inventory.md`](baseline-inventory.md). Unresolved semantic decisions and open representation/formalization choices live in [`spec/semantics/open-decisions.md`](open-decisions.md).

---

## 1. World

Entelia distinguishes the durable logical system from the external world:

$$\mathcal{U} = \Sigma \times \Omega$$

- **The logical system ($\Sigma$)** is the durable, engine-managed state governed exclusively by atomic engine transactions. Logical invariants apply strictly to $\Sigma$.
- **The external world ($\Omega$)** — outside processes, networks, file bytes, LLM providers, sandboxes, remote services, humans, and physical clocks — is unmanaged and outside logical atomicity.

Physical failure (process crash, worker disconnect, lost reply, network partition) does **not** itself constitute logical execution termination. External execution, physical effects, persistent store durability, and concrete implementation conformance are governed by explicit contracts.

---

## 2. Execution

Agents and native executions share one uniform interaction semantics; they differ in how computation is performed, not in their logical resource obligations. Long-running executions are permitted.

Executions have stable identities, immutable parentage in a rooted hierarchy, and a governed lifecycle distinguishing `Ending` (an active draining phase) from `Ended` (logical execution finality, admitting no further logical execution behavior; finality does not prohibit archival, retention, or metadata management).

Interactions connect logical principals (users and executions) through requester resources and settlement obligations.

Four planes are strictly distinct:
1. **Identifiers** — names denoting logical entities; copying or transmitting an identifier never duplicates a resource or confers authority.
2. **Logical resources** — engine-owned obligations and result handles.
3. **Authority** — rights validated against current logical state at commit time.
4. **Physical representations** — processes, hosts, cryptographic hashes, object bytes, storage engines, and short-lived credentials; physical artifacts witness or implement logical entities but never define logical identity or override logical validity.

*(Concepts named in Sections 2–4 identify semantic phenomena that D1 must account for; they are **not** a mandated list of independent mathematical primitives.)*

---

## 3. Composition

Definitions describe executable behavior and its contracts. Registration establishes stable definition identity independent of physical hashes. Linking and configuration resolve definitions into execution environments.

An execution's frozen environment fixes its definition, configuration, and bindings across execution and recovery; management mutations never retroactively alter frozen meanings.

Execution capability and data-access ceilings may only narrow after creation. Interaction resources and delegated rights are distinct from execution ceilings and may be acquired only through authorized operations. Permission to report an existing result is distinct from permission to initiate new work. Narrowing logical authority or revoking logical grants does not by itself stop physical external work already in flight.

---

## 4. Computation and Commit

Computation proposes logical changes; only the engine validates and commits them.

Trust boundaries establish **two distinct verification obligations** (without mandating duplicate transition systems if one acceptance semantics expresses both cleanly):
1. **Kernel safety** — logical invariants, resource conservation, authority confinement, and lifecycle integrity MUST hold for *any* submitted proposal, independent of host proposal correctness (subject to store and implementation contracts).
2. **Program refinement** — program-level refinement and replay equivalence hold *conditioned on* faithful, deterministic evaluation of the execution's bound program.

Every committed transaction is atomic: it takes effect wholly or not at all, with no observable intermediate domain state (independent of formal representation). Protocol state is conceptually distinct from domain state so refused requests preserve domain state while recording protocol outcomes.

Retries must not duplicate logical settlements; a reused `RequestId` with different operation content MUST NOT be treated as a successful replay of the original request. Stale worker instances must not commit unauthorized changes.

---

## 5. Fundamental Laws

Core logical integrity rests on ten architectural laws (additional functional requirements, product features, and external contracts are specified separately):

1. **Identity integrity** — identities are uniquely allocated, never reused, and never change meaning.
2. **Resource conservation and settlement finality** — every interaction's requester result resources and settlement obligation obey one closed conservation law: every unsettled interaction has **exactly one** outstanding settlement obligation (both existence and uniqueness); settlement discharges that obligation irreversibly; completion, ready result, and finished states neither lose, duplicate, nor forge resources.
3. **Authority confinement** — no operation takes effect without required authority; delegation only attenuates; execution capability and data-access ceilings never widen after creation.
4. **Lifecycle integrity and resource closure** — lifecycle transitions are well-ordered (`Ending` vs. `Ended`), children never outlive their parent, and ending closes owned interactions.
5. **Atomic transaction semantics** — every logical operation and multi-request transaction commits wholly or not at all, with no observable partial domain state.
6. **Environment integrity** — frozen definitions, configurations, and bindings remain fixed across execution and recovery.
7. **Referential integrity** — every object referenced by a designated retention root must exist. Garbage collection must preserve this property.
8. **Execution isolation** — no computation directly mutates another execution's context or acts in another execution's name without authorized interaction.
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
- **Acyclic layering:** Common mathematical domains (`D1.1`) feed four acyclic semantic layers — Execution (`L1`), Proposal & Program (`L2`), Core Domain (`L3`), and Protocol, Dispatch & Recovery (`L4`) — connected through explicit interfaces without circular dependencies.
- **Normalization & first-principles construction:** Sound structures from the historical Execution calculus are preserved (`KEEP` / `NORMALIZE`), defective ones corrected (`CORRECT`), redundant ones derived or removed (`DERIVE` / `ELIMINATE`), and genuinely missing ones added (`EXTEND`). Core semantics are defined from first principles rather than from pre-v4 guards or Rust structs.
- **Strict ordering:** Definitions (`D1`) precede operational rules (`D2`), which precede obligation freeze (`R`) and formalization/implementation (`E → C → X`). Unresolved semantic decisions require explicit designer approval and remain outside approved normative text (`spec/semantics/open-decisions.md`).
- Historical, superseded, and legacy artifacts recorded in [`spec/semantics/baseline-inventory.md`](baseline-inventory.md) carry zero normative authority.
