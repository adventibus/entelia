# entelia

A general distributed execution system: developers define arbitrary programs, and Entelia runs them
safely under one execution contract — isolated private data, linear capability channels, atomic
commits, recovery from Worker failure, and journal restore.

> **Status:** clean-slate implementation of the formal specification
> [`adventibus/entelia-formal` `v0.1.0`](https://github.com/adventibus/entelia-formal/tree/v0.1.0)
> (Foundations, EM, DEM, SEM, CEM, Entelia-Core). Work happens on `develop`. The earlier prototype
> is preserved, with its history and releases, at
> [`adventibus/entelia-archive`](https://github.com/adventibus/entelia-archive); this repository
> shares none of its code or history.

## Documentation

- [`docs/overview.md`](docs/overview.md) — project definition: purpose, scope, terminology, Milestone 1 deliverables.
- [`docs/architecture.md`](docs/architecture.md) — components, process layout, implementation decisions.
- [`docs/specification.md`](docs/specification.md) — where each decision lives.
- [`docs/plans/milestone-1.md`](docs/plans/milestone-1.md) — phases, gates, acceptance criteria, reset procedure.
- [`docs/spec/`](docs/spec/) — implementation specifications (approved, Phase 3): [`engine.md`](docs/spec/engine.md), [`store.md`](docs/spec/store.md), [`store-sqlite.md`](docs/spec/store-sqlite.md), [`worker.md`](docs/spec/worker.md), [`api.md`](docs/spec/api.md) with [`api/openapi.yaml`](api/openapi.yaml), [`sdk.md`](docs/spec/sdk.md), [`scheduler.md`](docs/spec/scheduler.md), [`verification.md`](docs/spec/verification.md).
- [`docs/spec/core-protocol.md`](docs/spec/core-protocol.md) — non-normative input to the post–Milestone 1 integration review.
- [`tests/vectors/`](tests/vectors/) — normative encoding vectors and the formal CEM run as data.

## Components (planned)

| Directory | Holds |
|---|---|
| `crates/entelia-engine` | execution semantics; Store, Clock, Notifier and Scheduler contracts; default scheduler; store conformance suite. No database or network dependency |
| `crates/entelia-store-sqlite` | the Store contract on SQLite |
| `crates/entelia-server` | composition root; HTTP Engine API, External API, admin plane; leases; `init`, `serve` |
| `crates/entelia-test-oracle` | tests only: literal transcription of the formal definitions |
| `api/openapi.yaml` | the API contract, independent of the implementation |
| `sdk/python` | API client, canonical encoding, local executions, Standard Program Model, Worker runtime |
| `tests/`, `examples/` | conformance, differential, recovery and system tests; reference Workers |
