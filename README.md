# entelia 0.0.2

A platform for agent applications, built from a verified execution model.

| Directory | Holds |
|---|---|
| `formal/` | the execution model (`execution/`), the Core semantics (`core/`), Lean proofs, TLA⁺ models, paper |
| `spec/` | the canonical, language-independent specification: types, SDK semantics, conformance vectors |
| `reference/` | the executable reference: the kernel oracle (Lean, compiled), driver, `agent:general`, scenarios |
| `core/kernel/` | the production execution kernel: the Lean model ported one-to-one to Rust, a pure reducer |
| `docs/plans/` | white paper, semantics plan, implementation plan, `agent:general` |

The 0.0.1 implementation was removed; git history keeps it.

```sh
(cd formal/lean && lake build)                      # proofs
(cd reference/runtime/kernel && lake build)         # kernel oracle
python3 reference/scenarios/scenarios.py            # reference scenarios
cargo test -p entelia-kernel                        # production kernel + differential conformance
```
