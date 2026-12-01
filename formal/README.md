# entelia — the formal model

This directory holds the execution model of entelia 0.0.2 and its verification.

| Path | What |
|---|---|
| [`core.md`](execution/core.md) | **the model (v2.4)** — normative text: executions, effects, events and refs, conservation, authority, lifecycle, global validity, agents |
| [`STATUS.md`](STATUS.md) | the verification plan and its progress |
| [`paper/entelia-model.tex`](paper/entelia-model.tex) | **the formal account (v2.4)** — the model, its definitions as in Lean, and the theorems with their Lean names (build: `latexmk -pdf`) |
| [`property-map.md`](property-map.md) | every property: where it is proved or checked, its grade, and the planted bug that breaks it |
| [`lean/`](lean/README.md) | Lean 4 proofs: the v2.4 execution model, agents and recovery (`Entelia/Model/`) |
| [`tla/`](tla/README.md) | TLA⁺ models checked with TLC: store-backed execution (T5) and fair progress (T7) |

## What is established

### Lean — `lean/Entelia/Model/`

| Theorem | Result |
|---|---|
| T1 global validity | `GlobalInv = Inv ∧ Causal` holds in every reachable state (`global_validity_full`) |
| T3 uniformity | no rule reads an execution's kind (`step_uniform`) |
| T2 conservation | every interaction in exactly one place; EffectRef live ⇔ open (`resource_conservation`) |
| authority | every sent event authorized (`sent_authorized`); delegation attenuates; executions end only with authority (`end_authorized`) |
| causality | completions and results carry their resolution; outcomes immutable (`outcome_immutable`) |
| system safety | every step from a reachable state is safe (`system_safety`, `runs_safe`) |
| T4 agent refinement | every agent step is a run of execution steps, batch commits atomic; `t` sees the whole context; nobody acts as an agent (`agent_global_validity`, `agent_effect_requires_transition`, `agent_message_requires_handler`) |
| T5 durable refinement | the concurrent engine (leases, epochs, CAS, crashes, idempotent dispatch) refines the agent system, any number of workers (`concurrent_refines`, `commit_is_evaluated`) |
| T6 recovery (abstract store) | runtime traces refine agent traces; stale proposals never commit (`recovery_preserves_validity`, `stale_after_commit`) |
| T7 progress | enabledness, the two idles; under weak fairness: completions reflected, intents dispatched, no starvation by alternation (`completion_eventually_reflected`, `alternation_no_starvation`) |
| T8 expressiveness | message passing, dynamic creation, request/response from any state, waiting and joining (`request_response`, `awaitAll_resumes`) |
| non-vacuity, mutations | runs firing all 23 rules, an asynchronous resume, a crash run; 49 / 49 planted weakenings caught by a theorem |

### TLA⁺ — `tla/`

| Theorem | Result |
|---|---|
| T5 durable refinement | the store-backed concurrent engine (leases, epochs, CAS, crashes, outbox, idempotent provider, fenced reports) refines the atomic semantics; dispatch only after commit, at most once |
| T7 fair progress | intents execute, completions are reflected, messages are handled, the agent completes — also with endless messages |
| runs, mutations | 3 runs (1.26 M states), 5 reach witnesses; 13 / 13 planted engine bugs detected |

Lean results hold for every program and every size (T1–T8). TLC results, for a lower-level model, hold at the sizes stated in
[`property-map.md`](property-map.md).

**Open.** Conformance of the implementation: the Rust kernel and engine of 0.0.2 against the Lean definitions
(implementation plan, [`docs/plans/0.0.2-implement.md`](../docs/plans/0.0.2-implement.md)).

## Recheck

```sh
export PATH=$HOME/.elan/bin:$PATH
(cd lean && lake build && ./mutations-model.sh)                       # proofs, runs, 49 mutations
S=<skill-dir>   # the formal-verify skill of the agent-formal-verify plugin (pinned TLC v1.7.4)
bash $S/scripts/lean-check.sh "$PWD/lean"                             # axiom and sorry audit
bash $S/scripts/tlc-matrix.sh "$PWD/tla/DurableV24.matrix"           # 3 runs, 5 reach witnesses
python3 $S/scripts/mutate.py "$PWD/tla/DurableV24.mutations"         # 13 of 13
(cd paper && latexmk -pdf entelia-model.tex)                          # the formal account
```

Tools: Lean `leanprover/lean4:v4.35.0` (elan); TLC `v1.7.4`; a TeX Live with TikZ for the paper.
