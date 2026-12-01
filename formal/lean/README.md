# entelia core — Lean model

The Lean 4 model of [`../core.md`](../core.md) (v2.1). Lean `leanprover/lean4:v4.35.0` (Veil's pin), no Mathlib. Uses the Lean module system (`module` / `public import`), which Veil's compiled model checks need ([`../spikes/veil`](../spikes/veil/README.md)).

| File | Holds |
|---|---|
| `Entelia/Core.lean` | K0 objects and K1 semantics: `Ctx` (\(X = I \times L \times S \times D \times P \times F\)), `ValidT`, `ValidH`, `Agent`, `Step` (enqueue, transition, handler on a snapshot), `Reach`, `Rest`, the engine view with its evaluation memo (`EState`, `EStep`, `RunT`, `RunH`, `Idle`) |
| `Entelia/Properties.lean` | the K1 theorems — every guarantee is a theorem; no `axiom` is declared |
| `Entelia/Exec.lean` | executable objects: `FCtx` (finite context, tables as association lists; meaning `FCtx.toCtx`), and decidable `ValidT` / `ValidH` between finite contexts, proved equal to the kernel's (`validT_iff`, `validH_iff`, `sameCtx_iff`) — models and oracles run `decide (ValidT x.toCtx x'.toCtx)`, the kernel's guard itself |
| `Checks.lean` | executable `#guard` checks of the decisions on concrete contexts (a separate, non-module library so `#guard` can evaluate) |
| `mutations.sh` | planted mutations: each weakens one validity condition; the build must fail |

```sh
lake build            # proofs and executable checks
./mutations.sh        # every mutation must be caught
```

Status and grades: [`../conformance/property-map.md`](../conformance/property-map.md).
