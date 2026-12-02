# Decisions — Endpoint Revision

Status: **CANDIDATE — PHASE D**. Part A lists choices this candidate makes (each is reversible and flagged for designer confirmation). Part B lists genuinely open decisions; the candidate is written so that each can be settled without restructuring it.

---

## Part A — Choices made in this candidate (confirm or revise)

| # | Choice | Alternatives considered | Why this one |
|---|---|---|---|
| A-1 | One table `𝓘 : E ⇀ Open(l⁺, l⁻) \| Settled(x, r)`; Finished = absence | two maps (endpoints, results) | endpoint uniqueness and endpoint/result disjointness become structural |
| A-2 | Pending/Ready derived from the queue (`Comp(e)` present or not) | keep two constructors | they differed only by the queue fact; `Reflect` becomes plain event processing |
| A-3 | Immediate completion = `Split` at the issuer (equal positions → Join) | a transient `Returned` location; an Engine pseudo-execution | uses the amendment's own rule (equal → Join); no extra state, no Engine execution |
| A-4 | Per-relation FIFO as the only ordering rule | baseline's separate `ObsEv`/`CompEv` rule | one rule covers arrival-before-data, data-before-completion, and both directions |
| A-5 | Delivered events never move; after a move/join they are data-only (`KeepMsg` generalized) | migrate queued events with the endpoint | events are immutable deliveries; no cross-queue rewriting |
| A-6 | Join records the result at the execution where $e^+$ is (queued or held) | only at a held $e^+$ | keeps settlement total even right after an $e^+$ handover; per-relation FIFO orders `Comp` after the `Arrive` of $e^+$ |
| A-7 | `up`/`down` schemas in `CallContract`, defaults `Any`/`Never` | untyped bidirectional data | contracts stay checkable; defaults preserve existing definitions |
| A-8 | Order violations refuse with `invalid`; undrained moves with `conflict` | new refusal reasons | no change to the closed `RefusalReason` set |

## Part B — Open decisions

### O-1 — Instantiation of the execution order $\prec$ (blocking for Phase R)

The laws (D1.1 §1.3) are fixed; the order itself is not. Requirements: irreflexive, transitive, $\rho$ least, creator ≺ child; must admit the required cross-execution patterns.

| Candidate | Definition | Verdict |
|---|---|---|
| **Proper prefix (creation ancestry)** | $x \prec y \iff x$ is a proper prefix of $y$ | **Not adopted.** Satisfies the laws but admits pipes only from an ancestor to a descendant. Breaks required patterns: `TR-15` (`Call(a, Existing(b))` between root siblings), `TR-17` step 2 (`Call(u, Existing(b))`), `TR-7` step 1 (Existing `Forward` to an arbitrary live `y`), and any long-lived shared service called by executions it did not create. It also equates order with ancestry, which the amendment rejects. |
| Birth order | $x \prec y \iff x$ was born before $y$ (a global birth stamp) | Satisfies the laws and makes all pairs comparable, but needs a new state component and lets an execution call only executions **born after it** — a long-lived service created early could never be called by later agents. Not recommended. |
| **Rank fixed at birth** (recommended to evaluate) | each execution gets an immutable rank $\mathrm{rk}(y) \in \mathbb{N}$ at birth with $\mathrm{rk}(\mathrm{child}) > \mathrm{rk}(\mathrm{creator})$, $\mathrm{rk}(\rho) = 0$; $x \prec y \iff \mathrm{rk}(x) < \mathrm{rk}(y)$ | Satisfies the laws (a strict weak order; equal ranks are incomparable). Services placed at high rank can be called by any lower-ranked execution regardless of creation lineage; `TR-15`/`TR-17`/`TR-7` hold when ranks are chosen accordingly. Costs: one immutable value per frozen environment, and a rule for choosing it (e.g. `max(rk(creator)+1, d.iface.minRank)` from the Definition). Needs a designer decision on where the rank comes from. |

Until decided, the specification is parametric in $\prec$ and every trace states the order facts it assumes.

### O-2 — Stored latest observation
Keep the baseline's `obs` on open pipes (exposed in `View`) or rely on `Data` events only (this candidate, C-2). Keeping it costs one field and a rule for which `Data` direction updates it.

### O-3 — Events pending at a voluntary move or settlement
This candidate (C-4) requires the mover to have processed every event of $e$ delivered to it before `Forward`/`Resolve`. Alternatives: allow and leave them data-only (simpler, may strand downstream data), or migrate them with the endpoint (preserves data, needs cross-queue moves). Forced operations (`Withdraw`, `Kill`, `Collect`, `EngineDefault`) never wait in any option.

### O-4 — Handover that reunites the endpoints
The amendment says equal positions Join. This candidate refuses it for `Forward` (C-5), because a Join without an explicit answer would discharge an obligation with no result. Alternative: allow it and settle with a defined answer (e.g. `Ok` with the forwarded body, checked against `out`).

### O-5 — Automatic vs explicit elevation
Elevation (D2 §2.10) is specified as explicit relaying by each Handler using `Send`. Alternative: the Engine relays automatically when `target` names an execution other than the receiver. Automatic relaying would need a rule for choosing the upstream pipe and must not turn `target` into authority. Left open as requested.

### O-6 — Correlation identity for elevated requests
A reply must be linked to its question. Options: a payload-level correlation value chosen by the originator (this candidate's examples); or reuse of the Engine message number of the originating `Data` event (unique, but changes at every relay hop, so each relay must keep a mapping). No Engine state is added in either case.

### O-7 — Fresh handover of the request side
`Forward(x, e, +, Fresh(…))` is legal only if $\mathrm{child}(j) \prec \mathrm{at}^-(e)$. Under the rank candidate this holds only if the new child's rank is below the performer's. Decide whether to keep the form (order-checked) or exclude it.
