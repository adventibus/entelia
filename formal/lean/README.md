# Lean 4 proofs

The model of [`../core.md`](../execution/core.md) in Lean 4 (`leanprover/lean4:v4.35.0`, no Mathlib, Lean module system). No
`axiom` is declared: every guarantee is a theorem.

## `Entelia/Model/`

| File | Holds |
|---|---|
| `Types`, `Ops`, `Semantics` | Σ, boxes, refs, events; the 23 atomic rules (`Step`), `closeSubtree`, `Reach` |
| `Frame`, `Locations`, `Invariant` | how primitives move resources (`At`, `Live`); `Inv` = conservation + well-formed boxes + shape |
| `Preserve`, `Close`, `GlobalValidity` | one preservation theorem per rule; `structural_validity`; T2 (`resource_conservation`) |
| `Guarantees` | step guarantees: finality, children-end, KILL, delegation attenuates, an ended execution requests nothing |
| `Causal`, `Integrity` | ghost resolution record; `GlobalInv = Inv ∧ Causal`; **`global_validity_full` (T1)**; `outcome_immutable` |
| `Authority` | `sent_authorized`, `end_authorized` |
| `Safety` | `StepSafety`, `system_safety`, `runs_safe` |
| `Actors` | who acts: a principal's own steps (`ActorStep`) and the engine's protocol rules (`ProtoStep`), with frame lemmas |
| `Agent` | requests, batch commit, the view, programs, engine handling and defaults, revisions; T4 and the isolation theorems |
| `Durability` | runtime = persistent × volatile, crashes; `runtime_refines`, `recovery_preserves_validity` (T6) |
| `Progress` | nothing gets stuck; `idle_no_pending` (T7, Lean part) |
| `Uniformity` | T3: `step_uniform` |
| `Expressiveness` | T8: `request_response`, `dynamic_spawn`, `await` / `awaitAll` |
| `Concurrent` | T5: the concurrent engine over the abstract store, `concurrent_refines`, `commit_is_evaluated`, `dispatch_at_most_once` |
| `Liveness` | T7: weak fairness, `completion_eventually_reflected`, `intent_eventually_dispatched`, `alternation_no_starvation` |
| `ModelChecks.lean` | concrete runs firing all 23 rules, an agent program, an asynchronous resume, a crash run, concurrent-engine runs (non-vacuity) |
| `mutations-model.sh` | 49 single-rule weakenings; each must be caught by a *theorem* (49 / 49) |

```sh
lake build && ./mutations-model.sh
```
