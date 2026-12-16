# entelia

A general distributed execution system: developers define arbitrary programs, and Entelia runs them
safely under one execution contract — isolated private data, linear capability channels, atomic
commits, recovery from Worker failure, and journal restore.

> **Status: beta.** Interfaces, the store format and behaviour may still change before the production
> release. Clean-slate implementation of the formal specification
> [`adventibus/entelia-formal` `v0.1.2`](https://github.com/adventibus/entelia-formal/tree/v0.1.2)
> (Foundations, EM, DEM, SEM, CEM, Entelia-Core and Entelia-SEL). Work happens on `develop`. The earlier prototype
> is preserved, with its history and releases, at
> [`adventibus/entelia-archive`](https://github.com/adventibus/entelia-archive); this repository
> shares none of its code or history.

## Documentation

- [`docs/overview.md`](docs/overview.md) — project definition: purpose, scope, terminology, Milestone 1 deliverables.
- [`docs/architecture.md`](docs/architecture.md) — components, process layout, implementation decisions.
- [`docs/specification.md`](docs/specification.md) — where each decision lives.
- [`docs/tutorial.md`](docs/tutorial.md) — a first program with the Python SDK's Program API.
- [`docs/plans/milestone-1.md`](docs/plans/milestone-1.md) — phases, gates, acceptance criteria, reset procedure.
- [`docs/spec/`](docs/spec/) — implementation specifications (approved, Phase 3): [`engine.md`](docs/spec/engine.md), [`store.md`](docs/spec/store.md), [`store-sqlite.md`](docs/spec/store-sqlite.md), [`worker.md`](docs/spec/worker.md), [`api.md`](docs/spec/api.md) with [`api/openapi.yaml`](api/openapi.yaml), [`sdk.md`](docs/spec/sdk.md), [`worker-package.md`](docs/spec/worker-package.md), [`scheduler.md`](docs/spec/scheduler.md), [`verification.md`](docs/spec/verification.md).
- [`docs/plans/platform-design.md`](docs/plans/platform-design.md) — the platform: worker packages, Worker pools, repositories and distributions.
- The standard Agent System (Core and SEL programs, Milestone 2) is a separate repository, [`adventibus/entelia-sel`](https://github.com/adventibus/entelia-sel), built on this SDK.
- [`tests/vectors/`](tests/vectors/) — normative encoding vectors and the formal CEM run as data.

## Getting started

You need Rust (1.85 or later, `rustup` stable) and Python 3.11 or later; `uv` is optional.

```sh
# the server and the oracle used by the tests
cargo build -p entelia-server -p entelia-test-oracle --bins

# the Python SDK, in a virtual environment
cd sdk/python && uv venv && uv pip install -e ".[test]" && cd ../..
# (or: python3 -m venv sdk/python/.venv && sdk/python/.venv/bin/pip install -e "sdk/python[test]")
```

Start a server on a new store and run a reference Worker against it:

```sh
mkdir -p /tmp/entelia-demo && cd /tmp/entelia-demo
<repo>/sdk/python/.venv/bin/python <repo>/examples/python/counter.py --write-m0 m0.json   # an initial configuration
<repo>/target/debug/entelia-server init --initial m0.json      # a new store (./state.db)
<repo>/target/debug/entelia-server serve &                     # 127.0.0.1:7400; writes worker.token, admin.token
<repo>/sdk/python/.venv/bin/python <repo>/examples/python/counter.py --token-file worker.token
curl -s -H "Authorization: Bearer $(cat admin.token)" http://127.0.0.1:7400/v1/admin/journal
```

Start as many Workers as you like, kill and restart them: no executor is bound to a Worker. The
other reference Workers are listed in [`examples/python/README.md`](examples/python/README.md);
the APIs in [`docs/spec/api.md`](docs/spec/api.md) and [`api/openapi.yaml`](api/openapi.yaml);
writing programs with the SDK (Level 1 executions, Level 2 Standard Programs, the Worker runtime)
in [`docs/spec/sdk.md`](docs/spec/sdk.md).

**Server commands.** `entelia-server init --initial <m0.json>` creates a store from an initial
configuration (`api.md` §5); `serve` runs the server; `verify` checks a stopped store against the
replay of its journal; `backup <destination>` copies the store consistently and verifies the copy;
`forget <before> <generation>` deletes the history below a point for good
([`docs/spec/engine.md`](docs/spec/engine.md) §3.7). Each takes `--state
<file>` and `--config <file>`.

**Configuration.** One TOML file (`--config`); without it every value has its default, and the
defaults give a complete system. Every key, its default and its bounds are in
[`docs/architecture.md`](docs/architecture.md) §6; unknown keys and values out of bounds are
refused at start.

## Tests

```sh
cargo test --workspace                                        # Engine, Store, server, oracle, differential and recovery tests
cd sdk/python && .venv/bin/pytest -q && cd ../..              # the SDK against a real server, on the oracle
cd examples/python && ../../sdk/python/.venv/bin/pytest -q && cd ../..   # the reference Workers
cd tests/system && ../../sdk/python/.venv/bin/pytest -q       # Core semantic realization (docs/spec/core-realization.md)
```

The Python tests start their own servers (`ENTELIA_SERVER_BIN`, `ENTELIA_ORACLE_BIN` name other
binaries) behind a recording proxy, and check each server's recorded history against the
independent oracle (`docs/spec/verification.md` §8b).

## Components

| Directory | Holds |
|---|---|
| `crates/entelia-engine` | execution semantics; Store, Clock, Notifier and Scheduler contracts; default scheduler; store conformance suite. No database or network dependency |
| `crates/entelia-store-sqlite` | the Store contract on SQLite |
| `crates/entelia-server` | composition root; HTTP Engine API, External API, admin plane; leases; `init`, `serve` |
| `crates/entelia-test-oracle` | tests only: literal transcription of the formal definitions |
| `api/openapi.yaml` | the API contract, independent of the implementation |
| `sdk/python` | API client, canonical encoding, local executions, Standard Program Model, Worker runtime |
| `tests/`, `examples/` | encoding vectors and formal runs as data, the Core semantic realization (`tests/system`); reference Workers |
