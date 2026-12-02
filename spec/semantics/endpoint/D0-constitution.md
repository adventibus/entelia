# Entelia Semantic Constitution (D0) — Endpoint Revision

Status: **CANDIDATE — PHASE D**  
Supersedes on approval: [`../D1.0-constitution.md`](../D1.0-constitution.md) (Gate D0 Amendment 1). Sections 1, 3, 6 and 7 of the approved constitution are retained verbatim in meaning; Sections 2, 4 and 5 are restated below over complementary endpoints.

---

## 1. World (unchanged)

$\mathcal{U} = \Sigma \times \Omega$. The logical system $\Sigma$ is changed only by atomic Engine transactions; the external world $\Omega$ is unmanaged. Physical failure is not logical termination.

## 2. Execution and Effects

All logical participants share one Execution calculus rooted at the bootstrap execution $\rho$. Except for $\rho$, every execution is created by an accepted Effect.

**Effects are requests for operations external to the issuing execution.** An execution never asks itself to do work: there are no ordinary self-calls (a self-call would place both endpoints at one execution, which is a Join, not a pipe). An Effect is either *delegated* (another execution, strictly above the issuer, performs the work) or *Engine-realized* (the Engine performs it immediately: its endpoints are created at one place and joined at once).

**Every accepted Effect allocates exactly one fresh Effect identity** $e$, including Effects the Engine completes immediately. A refused request allocates nothing.

**Every Effect identity has two complementary endpoints**, created together and never otherwise:
- $e^+ = \mathrm{EffectRef}(e)$ — the requester side (awaits the answer);
- $e^- = \mathrm{EventRef}(e)$ — the performer side (the obligation to answer).

Both endpoints are **transferable linear resources**: each is at exactly one location at a time and moves only by Engine `Transfer`, keeping its identity. An **Interaction** (an *open pipe*) is not an independent object: it is the relation formed by $e^+$ and $e^-$ while both exist.

**Execution order.** Executions carry a strict partial order $(X, \prec)$: irreflexive, transitive, with $\rho$ least and every fresh child strictly above its creator. Arbitrary executions need not be comparable, and the order is not creation ancestry. Every committed open pipe satisfies
$$\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-).$$
The order constrains which executions an endpoint *relationship* may connect, never the direction of data: both sides may send through an open pipe. After any tentative transfer, strictly ordered endpoints keep the pipe, endpoints at the same execution are joined (annihilated), and reversed or incomparable endpoints make the whole transaction refused.

Execution existence is obligation-driven: an execution is alive iff it is reachable from $\rho$ along "the holder of $e^+$ supports the holder of $e^-$". Because every support edge goes strictly up in $\prec$, the support graph has no cycles (a consequence of irreflexivity and transitivity — no separate cycle detection exists). Death is permanent; death and revocation close all remaining endpoints atomically.

Four structural relations remain distinct: **creation provenance** (derived from identity, immutable, independent of where endpoints currently are), **execution order** $\prec$, **support graph** (derived from open pipes), **authority scope** (Core environments). Results belong to Effect identities, not to executions. Identifiers never confer authority.

## 3. Composition (unchanged)

Frozen environments, monotone narrowing of ceilings, scope revocation, distinction between interaction resources and delegated access rights, and between reporting a result and initiating new work — as in the approved constitution §3.

## 4. Computation and Commit

The Provider architecture $(\mathrm{Register}, \mathrm{Controller}, \mathrm{Worker})$ and the Engine's sole ownership of logical state are unchanged.

> **Endpoints, Events and logical resources are created, transferred and annihilated exclusively by the Engine.** Providers request operations; they never hold, forge, copy, move or destroy an endpoint, and they introduce no transport of their own.

Trust boundaries (Kernel safety, Provider refinement, Agent replay equivalence), durability independent of Provider robustness, refusal integrity and replay integrity are unchanged.

Every committed transaction is atomic and leaves the system in **committed normal form** (D1.2 §6): no observable state contains a half-performed algebra step.

## 5. Fundamental Laws

1. **Identity integrity** — execution, Effect, event and object identities are uniquely allocated, never reused, never re-meant. Every accepted Effect allocates one fresh Effect identity.
2. **Endpoint conservation, order and settlement finality** — endpoints exist only in complementary pairs created by one Engine `Split`; at every committed state each open pipe has exactly one $e^+$ and exactly one $e^-$, each at one location, with $\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-)$; endpoints change location only by Engine `Transfer`, preserving identity; they disappear only by Engine `Join` (when a transfer brings them to the same execution) or by collection of a dead $e^+$ holder. Settlement is a Join carrying a result; it happens at most once and is irreversible. Settled result data is neither lost, duplicated nor forged until consumed.
3. **Authority confinement** — unchanged: no operation takes effect without required authority; delegation only attenuates; ceilings never widen; scope revocation stops execution under the revoked scope.
4. **Existence, finality and closure integrity** — live executions are exactly those reachable from $\rho$ along open pipes; support cycles cannot exist (derived from the order law); dead executions are never resurrected and do nothing further; death closes every remaining endpoint atomically.
5. **Atomic transactions and normalization** — every operation and multi-Effect transaction commits wholly or not at all, and every committed state is in normal form.
6. **Environment integrity** — unchanged.
7. **Referential integrity** — unchanged: every object referenced by a retention root exists.
8. **Execution isolation** — unchanged: no computation mutates another execution's context or acts in another execution's name without an authorized interaction or authentication. Endpoint communication is the only cross-execution data path.
9. **Recovery and replay integrity** — unchanged.
10. **Conditional progress** — unchanged.

## 6. Mathematical Minimality (unchanged)

Applied here as: endpoints are not independent objects (they are the two sides of one table entry); interaction phases that can be derived from the event queue are derived; immediate completion uses the same algebra as delegation (a Split at equal locations); acyclicity is derived from the order law, not checked.

## 7. Semantic Authority and Layering (unchanged)

The four layers (Execution, Provider, Core, Runtime) and the gate order D → R → E → C → X are retained.
