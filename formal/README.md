# entelia — the formal model

This directory holds the execution model of entelia 0.0.2 and its verification.

| Path | What |
|---|---|
| [`core.md`](core.md) | **the model (v2.4)** — normative text: executions, effects, events and refs, conservation, authority, lifecycle, global validity, agents |
| [`STATUS.md`](STATUS.md) | the verification plan and its progress |
| [`paper/entelia-model.tex`](paper/entelia-model.tex) | **the formal account (v2.4)** — the model, its definitions as in Lean, and the theorems with their Lean names (build: `latexmk -pdf`) |
| [`property-map.md`](property-map.md) | every property: where it is proved or checked, its grade, and the planted bug that breaks it |
| [`lean/`](lean/README.md) | Lean 4 proofs: the v2.4 execution model, agents and recovery (`Entelia/Model/`), plus the legacy v2.2 files |
| [`tla/`](tla/README.md) | TLA⁺ models checked with TLC: the durable engine and its scheduling |
| [`veil/`](veil/README.md) | Veil model checks that run the Lean kernel's own functions |

## What is established

### v2.4 (current, Lean — `lean/Entelia/Model/`)

| Theorem | Result |
|---|---|
| T1 global validity | `GlobalInv = Inv ∧ Causal` holds in every reachable state (`global_validity_full`) |
| T2 conservation | every interaction in exactly one place; EffectRef live ⇔ open (`resource_conservation`) |
| authority | every sent event authorized (`sent_authorized`); delegation attenuates; executions end only with authority (`end_authorized`) |
| causality | completions and results carry their resolution; outcomes immutable (`outcome_immutable`) |
| T4 agent refinement | every agent step is a run of execution steps, batch commits atomic (`agent_global_validity`) |
| T6 recovery | crashes keep committed state; runtime traces refine agent traces (`recovery_preserves_validity`, `crash_transparent`) |
| T7 (Lean part) | nothing gets stuck; idle means nothing pending (`idle_no_pending`) |
| non-vacuity, mutations | runs firing all 23 rules; 23 / 23 planted rule weakenings caught by a theorem |

T5 (store-backed concurrency) and fairness-conditional progress for v2.4 are TLA⁺ work, not yet redone.

### Earlier models (v2.1 / v2.2)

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
(cd lean && lake build && ./mutations-model.sh)                       # v2.4 proofs, runs, 23 mutations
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
