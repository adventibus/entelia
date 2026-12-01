# Working on entelia 0.0.2

- The authority is `formal/` (Lean, TLA⁺) and `spec/`. The production code implements them and introduces no semantics
  of its own; a change of meaning goes through the model first.
- `core/kernel` must agree with the Lean kernel oracle (`reference/runtime/kernel`) on every command: the differential
  tests (`core/kernel/tests`) are the evidence.
- Plans: `docs/plans/0.0.2.md`.
