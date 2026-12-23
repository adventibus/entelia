# entelia — Python SDK

The Python SDK of Entelia (`docs/spec/sdk.md`).

Everything the SDK does can be done with the HTTP API alone; the Engine checks everything again.

## Where to start

Two levels (`docs/spec/sdk.md`):

- **Standard** — `from entelia import StandardExecutor, State, Message, Endpoint, handle, state, Worker` (§4). A
  program is a `State` class and a `StandardExecutor[State]`: `@handle` methods change the state on messages, `@state`
  methods send, spawn and commit. Run it with `Worker(engine, [MyProgram], token=…).run()`. Start with the
  tutorial, `docs/tutorial.md`, and its example `examples/python/orders.py`; a whole system:
  `adventibus/entelia-sel`. Programs ship as worker packages run by `entelia-worker` (§9); tests use
  `entelia.testing` (§8).
- **Raw** — `entelia.raw` (§3): an `Executor` is given an `Activation` and commits `Execution`s, the steps of
  Formal, with nothing added. For other program models, and for tools with `entelia.wire`,
  `entelia.codec` and `entelia.client`.

Per-right setup and cleanup in a Worker: `on_activation` / `on_activation_end`, with `entelia.current()` (§6.1).

## Tests

The tests run against a real `entelia-server` (built from this repository with
`cargo build -p entelia-server`, or named by `ENTELIA_SERVER_BIN`):

```sh
uv venv && uv pip install -e ".[test]"
.venv/bin/pytest
```
