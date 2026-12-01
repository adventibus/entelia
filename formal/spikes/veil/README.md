# F0 spike — Veil on the Entelia kernel

Decides the F3 gate of [`docs/plans/0.0.2-formal.md`](../../../docs/plans/0.0.2-formal.md): can Veil model-check
the existing Lean kernel ([`../../lean`](../../lean)) directly?

**Outcome (2026-12-01): gate passed — all three required criteria met; the optional SMT criterion is not met.**

## Build

```
export PATH=$HOME/.elan/bin:$PATH
lake build          # first build fetches and compiles Veil: ~2 min wall (8 cores)
```

Needs `lld libc++-dev libc++abi-dev`. Veil is pinned to `b1128cc5e0df337443b268e3c78dd2aaabf2706e`, Lean to
`v4.35.0`. A successful build *is* the check: every `#model_check` is wrapped in `#guard_msgs`, so any change in
an outcome, a state count or a counterexample trace fails the build.

## The model (`Spike.lean`)

- Veil state: a finite image of one agent (`SCtx`: lists instead of the kernel's function fields, so it is
  hashable), the queue, and a ghost list of consumed executions.
- The agent's image is the kernel's finite context `Entelia.FCtx`. `trans` and `handle` call a concrete
  `Entelia.Agent`'s `t` / `h` on its meaning `FCtx.toCtx` — the kernel's own types and functions — and read the
  result back over the UUID domain `{0,1,2}`.
- The specified engine (`drop = 0`) commits only if the kernel's decision `decide (ValidT ..)` /
  `decide (ValidH ..)` accepts, proved equal to `ValidT` / `ValidH` (`Entelia.validT_iff`, `validH_iff`). A mutated
  engine (`drop = k`) uses a copy of the clauses with clause `k` removed.
- `deliver u` is the environment: any event for any `u`, including stray ones.
- Safety: `requested_in_range`, `handle_stable`, `no_resurrection`.
- Theory parameters: `bug` plants an agent bug, `drop` removes one guard clause (an engine mutation).

## Results

| Run | Bug | Dropped clause | Result |
|---|---|---|---|
| specified engine | none | — | no violation, 169 states |
| specified engine | 1 handler records a stray outcome | — | no violation, 169 states (refused) |
| specified engine | 2 request outside the counter range | — | no violation, 13 states (refused) |
| specified engine | 3 transition rewrites a live handle | — | no violation, 130 states (refused) |
| mutation | 1 | `ValidH.pdata` | **violation `no_resurrection`**, 3 steps |
| mutation | 1 | `ValidH.retire` (irrelevant) | no violation |
| mutation | 2 | `ValidT.liveNew` | **violation `requested_in_range`**, 1 step |
| mutation | 2 | `ValidT.pdata` (irrelevant) | no violation |
| mutation | 3 | `ValidT.liveKeep` | **violation `handle_stable`**, 3 steps |
| mutation | 3 | `ValidT.liveNew` (irrelevant) | no violation |

The `no_resurrection` counterexample is the core.md §6 rule in action: a stray completion for a never-requested
UUID 0 records an outcome, the transition consumes it as "ready", then requests UUID 0 — an absent identity reused.

## Criteria

| Criterion | Result |
|---|---|
| uses the existing kernel functions directly | **met** — `Entelia.Agent.t/h` on `Entelia.Ctx`; the only bridge is `toCtx`/`fromCtx` over a finite domain |
| finds useful counterexamples | **met** — each load-bearing clause removed gives a short, readable trace; irrelevant removals stay clean |
| reproducible in CI | **met** — pinned versions; outputs pinned by `#guard_msgs`; identical across 3 clean rebuilds; compiled mode works once the kernel uses the Lean module system |
| SMT proves kernel invariants | **not met** (optional) — `#check_invariants` cannot translate `List`-valued state ("incorrect number of universe levels"); Lean proofs cover it |

## Notes for F1+

- The kernel (`formal/lean`) now uses the Lean module system (`module`, `public import`, `@[expose] public
  section`); this is required for compiled checks. Its proofs and mutations are unchanged.
- Done in F1 (2026-12-01): the finite context (`Entelia.FCtx`) and decidable `ValidT`/`ValidH`, proved equal to the
  kernel's, now live in the kernel (`formal/lean/Entelia/Exec.lean`); the spike uses them. Only the mutation
  copies (`validTDrop`, `validHDrop`) and the read-back over the bounded domain remain in the model.
- The pinned Veil also ships a liveness model checker (`Examples/LivenessMC`, `docs/TemporalChecker-Guide.md`),
  which F3 assumed absent. K3 stays on TLA+ as planned; whether Veil liveness helps K1/K2 is an open point.
