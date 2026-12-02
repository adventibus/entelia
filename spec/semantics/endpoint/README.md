# Endpoint Resource Algebra — Phase D Candidate Specification

Status: **CANDIDATE — PHASE D, revision 2 (integrated; pending designer review; not normative)**  
Baseline: approved D0–D2 and Phase C.3 verification at `c0bed1e220a587b2e9fa68c615f4c79d60d419a4` — unchanged and still the source of truth ([`formal/AGENTS.md`](../../../formal/AGENTS.md)).  
Replaces: candidate revision 1 (`33f3a88`) entirely. All earlier endpoint plans and amendments are superseded; this is one coherent specification.

## The idea in one paragraph

Execution semantics is derived from a **resource algebra**, not from a lifecycle state machine. Every Effect identity $e$ has two complementary, transferable, linear endpoints $e^+$ (`EffectRef`) and $e^-$ (`EventRef`); a *pipe* is just the relation between them. The Engine — represented logically by the root execution $\rho$ — issues pairs (`Split`); executions only request. Data flows both ways through a pipe (`Send`); endpoints move with their identity (`Transfer`); complementary endpoints that meet at one execution annihilate (`Join`). A dynamic strict partial order $\prec$ records management relationships and keeps every open pipe directed ($\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-)$). Every live execution keeps an ordinary pipe from $\rho$, through which signals arrive. Semantic operations (Birth, Call, Resolve, …) are compositions of the algebra with explicit contracts, each closed (collected) at its own boundary; a commit applies a proposal's operations in order and is accepted or refused wholly.

## Documents

| Document | Content |
|---|---|
| [`D0-constitution.md`](D0-constitution.md) | Principles and fundamental laws |
| [`D1.1-domains.md`](D1.1-domains.md) | Identities, endpoints, events, results, attribution |
| [`D1.2-execution.md`](D1.2-execution.md) | **Canonical state**, invariants (WF vs Valid), the algebra, management order, root connectivity, existence, `Collect` |
| [`D1.3-provider.md`](D1.3-provider.md) | Received data, polarity (Transition vs Handler), `ProviderCommit`, Providers |
| [`D1.4-registry.md`](D1.4-registry.md) | Registry delta: bidirectional call contracts |
| [`D1.5-composition.md`](D1.5-composition.md) | Composition and authority delta: authorization of the algebra, attribution, grants |
| [`D1.6-runtime.md`](D1.6-runtime.md) | Data and runtime delta: sessions, retention, delivery, revisions, recovery |
| [`D2-operations.md`](D2-operations.md) | Two layers (algebra operations, atomic commit); every operation's exact contract |
| [`traces.md`](traces.md) | 19 required traces + negative traces |
| [`differences.md`](differences.md) | Representational simplifications vs semantic changes vs new capabilities |
| [`decisions.md`](decisions.md) | Choices made, and the genuinely open decisions with competing outcomes |

Reading order: D0 → D1.1 → D1.2 → D1.3 → D2 → traces → differences → decisions; D1.4–D1.6 are short deltas against the approved documents (everything they do not mention is unchanged).

Out of scope: Phase R (guarantee reconciliation), Lean proof repair (E, C), implementation (X).
