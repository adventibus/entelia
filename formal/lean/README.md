# Lean 4 proofs

The model of [`../core.md`](../core.md) in Lean 4 (`leanprover/lean4:v4.35.0`, no Mathlib, Lean module system). No
`axiom` is declared: every guarantee is a theorem.

## v2.4 — `Entelia/Model/` (current)

| File | Holds |
|---|---|
| `Types`, `Ops`, `Semantics` | Σ, boxes, refs, events; the 23 atomic rules (`Step`), `closeSubtree`, `Reach` |
| `Frame`, `Locations`, `Invariant` | how primitives move resources (`At`, `Live`); `Inv` = conservation + well-formed boxes + shape |
| `Preserve`, `Close`, `GlobalValidity` | one preservation theorem per rule; `structural_validity`; T2 (`resource_conservation`) |
| `Guarantees` | step guarantees: finality, children-end, KILL, delegation attenuates, an ended execution requests nothing |
| `Causal`, `Integrity` | ghost resolution record; `GlobalInv = Inv ∧ Causal`; **`global_validity_full` (T1)**; `outcome_immutable` |
| `Authority` | `sent_authorized`, `end_authorized` |
| `Agent` | requests, validation, batch commit, programs, engine handling; `agent_global_validity` (T4) and the agent contract |
| `Durability` | runtime = persistent × volatile, crashes; `runtime_refines`, `recovery_preserves_validity` (T6) |
| `Progress` | nothing gets stuck; `idle_no_pending` (T7, Lean part) |
| `ModelChecks.lean` | concrete runs firing all 23 rules, an agent program, a crash run (non-vacuity) |
| `mutations-model.sh` | 23 single-rule weakenings; each must be caught by a *theorem* (23 / 23) |

```sh
lake build && ./mutations-model.sh
```

## v2.2 and earlier (legacy, to be retired)

`SystemProps.lean` no longer compiles and is out of the root import; the other files still build.

| File | Holds |
|---|---|
| `Entelia/Core.lean` | **objects and one agent**: identities, the lifecycle, controls, events, the context \(X\), \(\mathit{Valid}_T\), \(\mathit{Valid}_H\), agents, steps (enqueue, transition, handler on a snapshot, the engine's end, KILL), rest, the engine's view with its evaluation memo |
| `Entelia/Properties.lean` | the theorems of one agent (for every transition and handler) |
| `Entelia/Exec.lean` | finite contexts and the decidable validity checks, proved equal to \(\mathit{Valid}_T\), \(\mathit{Valid}_H\) |
| `Entelia/System.lean` | **the system**: execution identities and principals, effects, the system state, the engine's and the environment's rules |
| `Entelia/SystemLocal.lean` | each agent of the system evolves by a run of the agent model |
| `Entelia/SystemInv.lean` | how one system step changes records, queues, native executions and callbacks |
| `Entelia/SystemProps.lean` | the system invariant, its preservation, and the system theorems |
| `Checks.lean` | executable scenario checks (`#guard`; a separate, non-module library) |
| `mutations.sh` | planted bugs in the validity conditions and engine guards of one agent; each must break the build |
| `mutations-system.sh` | planted bugs in the system rules; each must break the build |

