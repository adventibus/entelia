# entelia — the formal model

This directory holds the execution model of entelia 0.0.2 and its verification.

| Path | What |
|---|---|
| [`core.md`](core.md) | **the model** — normative text: agents, effects, events, promises, frames, the hierarchy, the lifecycle, the engine |
| [`paper/entelia-model.tex`](paper/entelia-model.tex) | **the formal account** — the conceptual model, then every definition, rule and theorem, with diagrams (build: `latexmk -pdf`) |
| [`property-map.md`](property-map.md) | every property: where it is proved or checked, its grade, and the planted bug that breaks it |
| [`lean/`](lean/README.md) | Lean 4 proofs: objects, one agent, the system of agents (for every program, every size) |
| [`tla/`](tla/README.md) | TLA⁺ models checked with TLC: the durable engine and its scheduling |
| [`veil/`](veil/README.md) | Veil model checks that run the Lean kernel's own functions |

## What is established

| Layer | Evidence | Result |
|---|---|---|
| Objects | Lean | the engine's executable validity checks are proved equal to the model's; 37 scenario checks |
| One agent | Lean; Veil | 38 theorems for every transition and handler; 29 planted bugs, all caught; 10 pinned model checks |
| The system | Lean | an invariant of 13 parts holds in every reachable state for every program family; each agent of the system is an agent of the model; 17 theorems; 17 planted bugs, all caught |
| The durable engine | TLC | refines the abstract engine with workers, crashes, lease expiry, lost acknowledgements and repeated deliveries; safety and liveness; 10.1 M states; 15 planted bugs, all detected |
| Scheduling | TLC | alternating the transition and the handler prevents starvation (weak fairness alone does not); 4 planted bugs, all detected |

Every Lean proof builds without `sorry` and uses at most Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), audited for all 912 declarations. TLC results hold at the sizes stated in
[`property-map.md`](property-map.md); Lean results hold for all sizes.

**Assumptions.** Liveness of the durable engine assumes finitely many crashes and lease expiries, fair workers and
store, and providers that settle what they executed. Without them nothing is promised, and nothing else breaks.

**Open.** Conformance of the implementation: the Rust kernel and engine of 0.0.2 against the Lean definitions
(implementation plan, [`docs/plans/0.0.2-implement.md`](../docs/plans/0.0.2-implement.md)).

## Recheck

```sh
export PATH=$HOME/.elan/bin:$PATH
(cd lean && lake build && ./mutations.sh && ./mutations-system.sh)   # proofs, checks, 29 + 17 mutations
(cd veil && lake build)                                               # model checks (outputs pinned)
S=<skill-dir>   # the formal-verify skill of the agent-formal-verify plugin (pinned TLC v1.7.4)
bash $S/scripts/lean-check.sh "$PWD/lean"                             # axiom and sorry audit
bash $S/scripts/tlc-matrix.sh "$PWD/tla/DurableEngine.matrix"         # 4 runs, 3 reach checks
bash $S/scripts/tlc-matrix.sh "$PWD/tla/Scheduling.matrix"            # 2 runs, 1 reach check
python3 $S/scripts/mutate.py "$PWD/tla/DurableEngine.mutations"       # 15 of 15
python3 $S/scripts/mutate.py "$PWD/tla/Scheduling.mutations"          # 4 of 4
(cd paper && latexmk -pdf entelia-model.tex)                          # the formal account
```

Tools: Lean `leanprover/lean4:v4.35.0` (elan); Veil pinned in `veil/lakefile.lean` (needs `lld libc++-dev
libc++abi-dev`); TLC `v1.7.4`; a TeX Live with TikZ for the paper.
