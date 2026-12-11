# entelia — Python SDK

The Python SDK of Entelia (`docs/spec/sdk.md`): wire values (`entelia.wire`), the program data
codec (`entelia.codec`), API clients (`entelia.client`), local executions with local legality
(`entelia.execution`), the Standard Program Model (`entelia.program`, Core C9) and the Worker
runtime (`entelia.worker`).

Everything the SDK does can be done with the HTTP API alone; the Engine checks everything again.

## Where to start

- A program: subclass `entelia.program.StandardProgram` (`sdk.md` §4): `initial`, `handle` for
  channel and external events, `transition` for the steps it takes, `rest`; `exposed(x)` for an
  executor the outside world addresses. Children with `Execution.spawn_typed`.
- Running it: `entelia.worker.Worker(engine, [MyProgram], token=…).run()` (`sdk.md` §6). Per-right
  setup and cleanup go in `on_activation` / `on_activation_end`; `entelia.worker.current()` is the
  running activation's read-only context (§6.1).
- The outside world: `ExternalClient` (`submit`, `status`, `outputs`, `data`); operators:
  `AdminClient`.
- Examples: `tests/standard_programs.py`; a whole library of programs on this SDK:
  `programs/python` (`entelia-std`).

## Tests

The tests run against a real `entelia-server` (built from this repository with
`cargo build -p entelia-server`, or named by `ENTELIA_SERVER_BIN`):

```sh
uv venv && uv pip install -e ".[test]"
.venv/bin/pytest
```
