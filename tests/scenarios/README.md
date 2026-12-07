# CEM scenarios

Runs of other formal instances re-expressed in the CEM, which is the only instance the Engine
implements (`docs/spec/verification.md` §3). They are **written by us, not transcriptions**: the
values differ from the Lean (free multisets instead of `ℕ` or `(ℕ, max, 0)`), every execution runs
under a right, and each transition names the Lean step it mirrors in `lean`. The expectations were
derived by hand from the formal definitions.

The format is that of `tests/vectors/runs/` ([README](../vectors/runs/README.md)), plus rejections:
`expect: {"error": code}`, and for `illegal_step` also `index` (1-based) and `premise`. An empty
commit's record carries `decl`.

| File | Mirrors | Exercises |
|---|---|---|
| `execution-run.json` | `Execution/Run.lean` (E10) | spawn and `dup` toward a hidden dual; non-canonical local names; a locally reused name after `close`, before and after a restore (a new allocation each time); `term` refused from a non-closed view and under a continued right, then accepted at `n = 0` from a closed view; an empty commit, `not_executable`, and executable again when written to |
| `distributed-run.json` | `Distributed/Run.lean` (D10), and the Engine-level part of `Specialized/Run.lean` | two rights at once; an arrival kept by a read (`u + α(p)`); revoke and a stale proposal; spawn on the local name of a hidden channel; a retried first proposal refused; `term` from a closed view only; self-targeted `dup` and `xfer` with `q̄ ∈ O`; an empty commit and executability; a restore ending both rights |

Both are replayed on the Engine and on the oracle in lockstep by
`crates/entelia-store-sqlite/tests/scenarios.rs`, with the logical snapshots compared after every
transition.
