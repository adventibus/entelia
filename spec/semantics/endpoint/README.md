# Endpoint Algebra Revision — Phase D Candidate Specification

Status: **CANDIDATE — PHASE D (pending designer approval; not normative)**  
Baseline: approved D0–D2 at commit `c0bed1e220a587b2e9fa68c615f4c79d60d419a4` (Phase C.3 verification baseline).  
Normative authority: until this candidate is approved, the approved documents in [`spec/semantics/`](../) remain the sole source of truth ([`formal/AGENTS.md`](../../../formal/AGENTS.md)). Nothing here changes them; the previous definitions, proofs, guarantees and trace witnesses are retained for semantic comparison.

The revision re-founds the Execution Kernel on **complementary Effect endpoints** and derives every operation from a four-operation Engine algebra. It integrates the **partial-order amendment** (both endpoints transferable; every open pipe satisfies $\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-)$ under a strict partial order on executions; after a tentative transfer: strictly ordered → keep, equal → Join, reversed/incomparable → refuse) and specifies **elevation** (reaching an upper execution through existing pipes) as a derived `Send` pattern. It changes the Kernel representation (`D1.2`) and the operations built on it (`D2`); the Provider, Registry, Composition, Authority, Data and Runtime models are preserved and only reconciled.

| Document | Content | Scope of change |
|---|---|---|
| [`D0-constitution.md`](D0-constitution.md) | Foundational laws | Revised (endpoint laws added, existing laws restated over endpoints) |
| [`D1.1-domains.md`](D1.1-domains.md) | Identity, endpoint, event, value, schema, reference domains | Revised (`E`, `e⁺`, `e⁻`, request vs identity vs endpoint vs event vs result) |
| [`D1.2-execution.md`](D1.2-execution.md) | Canonical state, endpoint algebra, normal form, existence, `Collect` | **Rewritten** |
| [`D1.3-provider.md`](D1.3-provider.md) | Event queue, Handler, Provider contracts | Revised (event queue, routing, ordering; Providers unchanged) |
| [`D1.4-registry.md`](D1.4-registry.md) | Definition and Registry | Delta only (`CallContract` gains endpoint data schemas) |
| [`D1.5-composition.md`](D1.5-composition.md) | Composition and Authority | Delta only (authorization of Split/Send/Transfer/Join) |
| [`D1.6-runtime.md`](D1.6-runtime.md) | Data and Runtime | Delta only (retention, delivery, revisions over endpoints) |
| [`D2-operations.md`](D2-operations.md) | Operational semantics | **Rewritten** (every operation derived from the algebra) |
| [`traces.md`](traces.md) | 12 representative complete state traces | New |
| [`differences.md`](differences.md) | Equivalences, intentional changes, new capabilities vs `c0bed1e` | New |
| [`decisions.md`](decisions.md) | Choices made in this candidate and genuinely open decisions | New |

Reading order: D0 → D1.1 → D1.2 → D1.3 → D2 → traces → differences → decisions. D1.4–D1.6 are short deltas.

Out of scope for Phase D: Lean proof repair (Phases E, C), guarantee reconciliation (Phase R), implementation (Phase X).
