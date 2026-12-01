# Veil model checks

Veil model checks that run the Lean kernel ([`../lean`](../lean)) itself: a concrete agent's transition and handler,
and the kernel's decidable validity. Removing a load-bearing validity clause must produce a counterexample.

## Build

```
export PATH=$HOME/.elan/bin:$PATH
lake build          # first build fetches and compiles Veil: ~2 min wall (8 cores)
```

Needs `lld libc++-dev libc++abi-dev`. Veil is pinned to `b1128cc5e0df337443b268e3c78dd2aaabf2706e`, Lean to
`v4.35.0`. A successful build *is* the check: every `#model_check` is wrapped in `#guard_msgs`, so any change in
an outcome, a state count or a counterexample trace fails the build.

## The model (`ModelChecks.lean`)

- Veil state: one agent's finite context, its queue, and a ghost list of consumed executions.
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

## Limits

Veil's SMT path (`#check_invariants`) does not handle list-valued state, so these are model checks only; the same
properties are proved for all sizes in [`../lean`](../lean). The instance is small (UUIDs {0,1,2}, a queue of at most
two events, at most two requests).
