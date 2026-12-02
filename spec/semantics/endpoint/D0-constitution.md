# Entelia Semantic Constitution (D0) — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 2**  
Supersedes on approval: [`../D1.0-constitution.md`](../D1.0-constitution.md).

---

## 1. World

$\mathcal{U} = \Sigma \times \Omega$. The logical system $\Sigma$ changes only by atomic Engine transactions; the external world $\Omega$ is unmanaged. Physical failure is never logical termination. *(Unchanged.)*

## 2. Executions, Effects and endpoints

**Every logical participant is an Execution** — users' sessions, agents, external-effect performers, authentication services and the root alike. Executions differ only by their Provider binding, specification, environment and context; there are no specialized execution types.

**Executions request; the Engine issues.** An Effect is a request by an execution for an operation *external to itself*; ordinary self-calls do not exist. The Engine validates the request and realizes it. The Engine's authority to create identities and endpoints is represented logically by the root execution $\rho$: every endpoint pair is issued at $\rho$ and reaches the executions involved by transfer. $\rho$ is not a service that other executions converse with asynchronously; it is the logical place of issuance, and it is the least execution in management order.

Six notions are distinct: an **Effect request** (may be refused, has no identity), an **Effect identity** $e$ (allocated only when an operation needs a new endpoint pair), **creation provenance** (who requested $e$ — immutable), **endpoint resources** $e^+ = \mathrm{EffectRef}(e)$ and $e^- = \mathrm{EventRef}(e)$, **event identities**, and **result data**. No fixed cardinality links accepted Effects, allocated identities, created executions and created pipes: one accepted operation may allocate several identities and perform several internal transformations atomically; some accepted Effects allocate nothing.

**Both endpoints are transferable linear resources.** Each exists exactly once, at exactly one execution, and moves only by Engine transfer, keeping its identity. A **pipe** is the relation between the two endpoints of one identity while both exist — not an independent managed object. The holder of $e^+$ awaits an answer; the holder of $e^-$ owes it. Data flows in **both** directions through a pipe.

**Complementary endpoints that meet annihilate:** $e^+_x + e^-_x = 0$. Completion is a final response followed by this annihilation; cancellation and cleanup are the same law with an explicit outcome. Annihilating the endpoints never destroys data already delivered: a final response stays with its receiver until processed.

**Polarity decides the computation.** Data arriving through an `EffectRef` is a response to something the execution asked for and drives its *Transition*; data arriving through an `EventRef` is a request or control input (including root signals) and drives its *Handler*. Each endpoint has its own received-data sequence; data is the responsibility of whoever held the endpoint when it was delivered.

## 3. Management order

A dynamic **strict partial order** $\prec$ over live executions records management relationships: irreflexive, transitive, $\rho$ least. Every open pipe satisfies $\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-)$. The order is distinct from creation ancestry, from the direction of communication and from access authority; it is extended atomically when a legitimate relationship joins two incomparable executions, and a relationship that would reverse it is refused. Acyclicity of management is a consequence of the order's laws.

## 4. Root connectivity, existence and termination

**Every live non-root execution holds at least one `EventRef` whose `EffectRef` is held by $\rho$** — an ordinary pipe, established atomically when the execution is born. Signals are ordinary data sent by $\rho$ through such pipes.

Let $P(x)$ be the endpoints (of either polarity) that $x$ holds and $P_\rho(x) \subseteq P(x)$ those whose counterpart is held by $\rho$. A non-root execution is **terminated** exactly when it holds nothing but root connections:
$$\mathrm{Terminated}(x) \iff x \neq \rho \land P(x) = P_\rho(x).$$
A terminated execution's remaining root connections are joined and it is collected; an execution whose root connections are gone (killed, revoked) is collected and its remaining endpoints are closed with explicit outcomes. Death is permanent. Because management is acyclic, no cycle of executions can keep itself alive. An execution meant to run long must therefore hold some non-root endpoint — an obligation it owes or a request it awaits.

## 5. Composition, authority and attribution

Frozen environments, monotone narrowing of ceilings, scopes and revocation are unchanged. Every execution operates under an authorization that records its **attribution** (the authenticated subject it acts for, or the system) and its **rights** (ceilings); derivation preserves attribution and attenuates rights. Execution identity confers no authority; endpoint possession confers only the rights over that endpoint; management order confers no authority at all.

## 6. Computation and commit

The Provider architecture `(Register, Controller, Worker)` and the Engine's sole ownership of logical state are unchanged. Providers never hold, forge, copy, move or destroy endpoints and have no transport of their own.

Semantics has two layers over one state space: the **algebra** — state transformations with their own preconditions, postconditions and frames, composed into operations that each close (normalize and collect) at their own boundary — and the **operational semantics** — the atomic commit of a proposal, which applies its operations in order and is accepted wholly or refused wholly. Commit atomicity does not substitute for the correctness of each operation.

## 7. Fundamental laws

1. **Identity integrity** — every identity is allocated fresh, never reused, never re-meant; provenance is immutable.
2. **Endpoint linearity and conservation** — an endpoint exists only in a complementary pair issued by the Engine; each endpoint is at one place; transfer preserves identity; annihilation is irreversible and only by `Join`.
3. **Order** — every committed open pipe is strictly ordered; management relationships are acyclic.
4. **Root connectivity, existence and termination** — every live non-root execution is root-connected and holds at least one non-root endpoint; an execution holding only root connections is terminated; dead executions are never resurrected and hold nothing.
5. **Settlement finality** — every pipe is joined at most once, with exactly one explicit final outcome delivered to the requester side; a delivered outcome is never changed or lost by annihilation.
6. **Authority confinement** — no operation without required authority; derivation attenuates rights and preserves attribution; transfer never amplifies authority or changes attribution.
7. **Atomic transactions and committed normal form** — a transaction commits wholly or not at all; every committed state satisfies all invariants.
8. **Environment integrity**, 9. **Referential integrity**, 10. **Execution isolation**, 11. **Recovery and replay integrity**, 12. **Conditional progress** — unchanged in meaning (isolation: endpoint communication is the only cross-execution data path).

## 8. Mathematical minimality and authority of documents

Unchanged principles. Applied here: endpoints are entries of one table; phases that queues already determine are derived; one annihilation law covers completion, cancellation and cleanup; signals and user interaction use ordinary pipes and births.
