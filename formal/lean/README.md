# Lean 4 proofs

The model of [`../core.md`](../core.md) in Lean 4 (`leanprover/lean4:v4.35.0`, no Mathlib, Lean module system). No
`axiom` is declared: every guarantee is a theorem.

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

```sh
lake build && ./mutations.sh && ./mutations-system.sh
```
