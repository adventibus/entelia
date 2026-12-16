# entelia — Python SDK

The Python SDK of Entelia (`docs/spec/sdk.md`): wire values (`entelia.wire`), the program data
codec (`entelia.codec`), API clients (`entelia.client`), local executions with local legality
(`entelia.execution`), the Standard Program Model (`entelia.program`, Core C9) and the Worker
runtime (`entelia.worker`).

Everything the SDK does can be done with the HTTP API alone; the Engine checks everything again.

## Where to start

Two levels (`docs/spec/sdk.md`):

- **Program API** — `from entelia import Program, State, Message, handle, on_input, transition,
  invariant, Worker` (§7). A program is a `State` class and a `Program[State]` whose `@handle`
  handlers change the state on messages, and whose `@transition` bodies build one commit through
  a `Transaction` (`send`, `spawn`, `dup`, `xfer`, `close`, `terminate`). Run it with
  `Worker(engine, [MyProgram], token=…).run()`. Start with the tutorial, `docs/tutorial.md`, and
  its example `examples/python/orders.py`; more in `tests/test_declarative.py`; a whole system:
  `adventibus/entelia-sel`. Programs ship as worker packages run by `entelia-worker` (sdk.md §9, worker-package.md);
  tests use the harness `entelia.testing` (sdk.md §8).
- **Raw API** — `entelia.wire`, `entelia.codec`, `entelia.client`, `entelia.execution`: the
  Engine's semantics directly, for other runtimes and program models.

`entelia.program` is the C9 layer the Program API compiles to (§4). Per-right setup and cleanup in
a Worker: `on_activation` / `on_activation_end`, with `entelia.worker.current()` (§6.1).

## Tests

The tests run against a real `entelia-server` (built from this repository with
`cargo build -p entelia-server`, or named by `ENTELIA_SERVER_BIN`):

```sh
uv venv && uv pip install -e ".[test]"
.venv/bin/pytest
```
