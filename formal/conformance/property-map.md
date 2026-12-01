# Property map — entelia 0.0.2 (core v2.1)

Grades: `PROVED` (Lean, all sizes) · `MODEL_CHECKED` · `BOUNDED_CHECKED` · `CONFORMANCE_TESTED` · `ENVIRONMENT_ASSUMPTION` ·
`UNVERIFIED`. System-owned properties may never be `ENVIRONMENT_ASSUMPTION`. "Mutation" names the planted weakening in
`lean/mutations.sh` that must break the proof.

## K1 — single agent (F1, started 2026-12-01)

| Property (core.md §13) | Lean theorem | Grade | Axioms used | Mutation caught |
|---|---|---|---|---|
| ContextIsolation (enqueue never changes \(x\)) | `enqueue_isolation` | PROVED | none | — (definitional) |
| ConcurrentArrivalPreservation | `arrivals_preserved` | PROVED | none | — (by construction of `Step.handle`) |
| HandlerNoInsert (snapshot dispositions only) | `handler_no_insert` | PROVED | none | `ValidH.queue` |
| Freshness invariant (ids ≥ counter unused) | `fresh_reach` | PROVED | standard | `ValidT.liveNew`, `ValidH.noEffect` |
| UnobservedDataRetention + SingleSettlement (a ready result stays, unchanged, until consumed) | `ready_retained` | PROVED | standard | `ValidH.pdata`, `ValidT.pdata`, `ValidT.liveNew` |
| ObservationSoundness (only \(t\) consumes, only non-live results) | `t_consumes_only_nonlive`, `h_keeps_ready` | PROVED | standard | `ValidT.pdata`, `ValidH.pdata` |
| Live handles retired only by completion | `live_until_completed` | PROVED | propext | `ValidH.liveKeep` |
| NoResurrection (an absent UUID never returns) | `absent_stays` | PROVED | standard | `ValidT.liveNew`, `ValidH.noEffect`, `ValidH.pdata` |
| DeterministicEffectCreation | `effects_deterministic`, `requested_in_range` | PROVED | none / propext | `ValidT.liveNew` |
| TerminalStability | `ended_stable` | PROVED | none | `ValidT.ended` |
| FixpointQuiescence (engine) | `idle_iff`, `fixpoint_no_rerun`, `rest_idle`, `rest_stable` | PROVED | standard | — (engine definitions) |
| NoLostWake (K1 form: memo current or empty) | `enqueue_wakes` | PROVED | standard | — |

"standard" = `propext`, `Classical.choice`, `Quot.sound` only.

**Scope of these proofs.** They hold for every `t` and `h`, because the engine commits only valid results. Mutations show
each proof depends on its validity conditions; they do not show the property is false without them — concrete
counterexamples come from model checking (F3). Not yet modelled in K1: frames' scheduling, lifecycle controls (STOP, CONT,
TERM, KILL), fault policies, queue selection and priorities, deferral marks. NoLostWake in general (any memo) needs unique
event identities — a K3 fact.

## K0 — executable objects (F1)

| Property | Lean theorem | Grade | Axioms used |
|---|---|---|---|
| The finite decision of `ValidT` is exactly `ValidT` | `validT_iff` | PROVED | propext, Quot.sound |
| The finite decision of `ValidH` is exactly `ValidH` | `validH_iff` | PROVED | propext, Quot.sound |
| Equality of meanings is decidable on finite contexts | `sameCtx_iff` | PROVED | propext, Quot.sound |

## K1 — MODEL_CHECKED (Veil spike, F0)

Instance: one agent, UUIDs {0,1,2}, queue ≤ 2, ≤ 2 requests; kernel `t`/`h` called directly, and the
specified engine commits by the kernel's own decision (`decide (ValidT ..)`, `decide (ValidH ..)`)
([`../spikes/veil`](../spikes/veil/README.md)). Outputs pinned by `#guard_msgs`.

| Property | Clause | Grade | Counterexample when the clause is removed |
|---|---|---|---|
| NoResurrection | `no_resurrection` | MODEL_CHECKED | `ValidH.pdata` removed + stray outcome → 3 steps |
| DeterministicEffectCreation (range) | `requested_in_range` | MODEL_CHECKED | `ValidT.liveNew` removed → 1 step |
| Live handles never change | `handle_stable` | MODEL_CHECKED | `ValidT.liveKeep` removed → 3 steps |

These complement the PROVED rows above: the proofs cover every agent, and the checks show that each clause is
needed by giving a concrete counterexample.

## K2, K3 — UNVERIFIED (F2, F3)

Callback responsibility conservation, ending resolves or transfers obligations, hierarchy, propagation; durability,
fencing, delivery, liveness and refinement.

## Findings from the formalisation

| # | Finding | Fixed in |
|---|---|---|
| L1 | `Valid_H` did not forbid a handler from **changing** a live handle (only from creating one); a handler could have redirected a live execution. Added: a handler never changes a live handle, it only retires it on completion. | core.md §4; `ValidH.liveKeep` |
| L2 | NoLostWake is false for an arbitrary evaluation memo when event identities may repeat; it holds when the memo is for the current state (K1), and in general given unique event identities (K3). | property scoped; K3 obligation |
