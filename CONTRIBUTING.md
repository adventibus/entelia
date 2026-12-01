# Contributing

Build and test as in `README.md`. A change to the execution semantics changes `formal/` first (with proofs and
mutants), then `spec/`, then the reference runtime, then `core/`. Every layer's tests must pass.
