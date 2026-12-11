# Reference Workers (Python)

Small, generic programs written with the Python SDK that exercise the execution contract
([`docs/architecture.md`](../../docs/architecture.md) §2.6). They are examples and tests. They are
not product programs: their message formats belong to no protocol.

| Example | Level | What it shows |
|---|---|---|
| [`counter.py`](counter.py) | 1 | one commit per step; a rest (`[]`) when done, then not executable (E12.3) |
| [`ping_pong.py`](ping_pong.py) | 1 | two executors on one channel; a write toward a resting executor wakes it |
| [`spawner.py`](spawner.py) | 1 | `spawn`, `dup` and `xfer` in one commit; canonical names `alloc(x, n, i)` known before committing (K3.2) |
| [`router.py`](router.py) | 1 | a router hands each client a fresh channel to a service (`dup` across, `xfer` over); the two then talk directly |
| [`dispatcher.py`](dispatcher.py) | 2 | a Standard Program (C9): handlers, deferred work, transitions, graphs, an invariant, typed spawn of child programs |
| [`orders.py`](orders.py) | Program API | the dispatcher declared with the Program API (`sdk.md` §7): `State`, `Message`, `@handle`, `@transition`, `@invariant`, `tx.spawn`; walked through in [`docs/tutorial.md`](../../docs/tutorial.md) |
| [`ender.py`](ender.py) | 1 | ending: return the endpoint (`xfer e e`), then `term` at `n = 0` from a closed view; the keeper closes the channel |
| [`echo.py`](echo.py) | 1 | an exposed executor: External API inputs taken in by a commit, outputs posted after it (K4) |
| [`recoverable.py`](recoverable.py) | 2 | state only in the executor's data: a killed Worker and a restore lose nothing committed (P-7, D7) |
| [`nonconforming.py`](nonconforming.py) | 0 | illegal and stale commits sent past the SDK's checks: the Engine refuses them and applies nothing |
| [`crasher.py`](crasher.py) | 1 | a Worker process dying in an activation: the lease ends the right, another Worker continues |

## Running one

With the server built (`cargo build -p entelia-server`; the binary is `target/debug/entelia-server`, put it on `PATH`) and the SDK installed (`pip install -e sdk/python`):

```sh
cd examples/python
mkdir -p /tmp/ex
python counter.py --write-m0 /tmp/ex/m0.json            # the example's initial configuration
cd /tmp/ex && entelia-server init --initial m0.json      # a new store from it
entelia-server serve &                                   # writes worker.token and admin.token
python <repo>/examples/python/counter.py --token-file worker.token
```

Start as many Worker processes as you like, and kill and restart them at will: no executor is
bound to a Worker. Watch the state with the admin API (`GET /v1/admin/executors`,
`/v1/admin/journal`; [`docs/spec/api.md`](../../docs/spec/api.md) §5). `nonconforming.py` is not a
Worker loop: it prints the Engine's answers to its proposals.

## Tests

`test_examples.py` runs each example against a real server, as the SDK tests do: every response
is checked against `api/openapi.yaml` and every transition is replayed on the oracle.

```sh
cargo build -p entelia-server -p entelia-test-oracle --bins
cd examples/python && ../../sdk/python/.venv/bin/pytest -q
```
