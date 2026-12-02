# Endpoint Resource Algebra — Phase D Candidate Specification

Status: **CANDIDATE — PHASE D, revision 4 (pending designer review; not normative)**  
Baseline: approved D0–D2 and Phase C.3 verification at `c0bed1e220a587b2e9fa68c615f4c79d60d419a4` — unchanged and still the source of truth ([`formal/AGENTS.md`](../../../formal/AGENTS.md)).  
Replaces: candidate revisions 1 (`33f3a88`), 2 (`ae03353`) and 3 (`e38817a`) entirely.

## The idea in one paragraph

**Creation is the Root's authority, a relationship is a placement of owned refs, communication is the exercise of ownership, and termination is giving the refs back.** Only the root $\rho$ — the logical authority of the Engine — creates executors (`Create`) and issues complementary ref pairs $e^+ + e^-$ (`Issue`). A pipe is not an object: it is the placement of the two refs of one identity at two executors. Refs move only by `Transfer`, along existing pipes in either direction, under the Provider runtime's judgement (authorization, the counterpart's acceptance); management order, pair uniqueness and root connectivity are conditions on each committed result. Fresh pairs are issued only when a fresh executor is created. Both refs communicate identically (`Send`); a ref returned to its complement annihilates with it (`Join`) while delivered data stays queued. An executor that owns no ref is collected (`Collect`). Executions request; the Engine realizes each request as a composition of these primitives, and a commit is the atomic application of a proposal followed by normalization ($\mathrm{NF}$: all joins and collections). The management order is derived from current pipes ($\prec = R^+$).

## Documents

| Document | Content |
|---|---|
| [`D0-constitution.md`](D0-constitution.md) | Foundational principles and laws |
| [`D1.1-domains.md`](D1.1-domains.md) | Identities, refs, data items, attribution |
| [`D1.2-execution.md`](D1.2-execution.md) | Canonical state $(X, P, Q, C, A)$, invariants, the six primitives, normal form |
| [`D1.3-provider.md`](D1.3-provider.md) | Received data, Handler (receives) and Transition (sends), `ProviderCommit`, Providers |
| [`D1.4-registry.md`](D1.4-registry.md) | Registry delta: one bidirectional pipe contract |
| [`D1.5-composition.md`](D1.5-composition.md) | Composition and authority delta: authorization, attribution, transfer authority |
| [`D1.6-runtime.md`](D1.6-runtime.md) | Data and runtime delta: sessions, retention, delivery, revisions, recovery |
| [`D2-operations.md`](D2-operations.md) | Operations as compositions; commit; every operation's contract |
| [`traces.md`](traces.md) | Required traces and negative traces |
| [`differences.md`](differences.md) | Representational simplifications vs semantic changes vs new capabilities |
| [`decisions.md`](decisions.md) | Choices made, and the open decisions with competing outcomes |

Reading order: D0 → D1.1 → D1.2 → D1.3 → D2 → traces → differences → decisions; D1.4–D1.6 are short deltas against the approved documents (everything they do not mention is unchanged).

Out of scope: Phase R (guarantee reconciliation), Lean proof repair (E, C), implementation (X).
