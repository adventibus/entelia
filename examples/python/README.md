# Reference Workers (Python)

Small, generic programs written with the Python SDK that exercise the execution contract
([`docs/architecture.md`](../../docs/architecture.md) §2.6). They are examples and tests. They are
not product programs: their message formats belong to no protocol.

| Example | Level | What it shows |
|---|---|---|
| [`counter.py`](counter.py) | raw | one activation, several commits; a rest (the empty execution) when done, then not executable (E12.3) |
| [`ping_pong.py`](ping_pong.py) | raw | two executors on one channel; a write toward a resting executor wakes it |
| [`router.py`](router.py) | raw | the local view, `read`, `write` and dynamic destinations: a router hands each client a fresh channel to a service (`duplicate` across, `transfer` over); the two then talk directly |
| [`spawner.py`](spawner.py) | raw | delegation: `spawn`, `duplicate` and `transfer` in one commit; canonical names `alloc(x, n, i)` known before committing (K3.2) |
| [`ender.py`](ender.py) | raw | ending: return the endpoint (`transfer(e, e)`), then `terminate` at `n = 0` from a closed view; the keeper closes the channel |
| [`echo.py`](echo.py) | raw | an exposed executor: External API inputs taken in by a commit, outputs posted after it (`activation.output`, K4) |
| [`crasher.py`](crasher.py) | raw | a Worker process dying in an activation: the lease ends the right, another Worker continues |
| [`request_reply.py`](request_reply.py) | standard | a request and the new control state in one atomic commit; the reply taken in by a handler in a later activation |
| [`orders.py`](orders.py) | standard | a job's whole life: spawned, run on its own, reports and gives its end back, its channel closed, then terminated; walked through in [`docs/tutorial.md`](../../docs/tutorial.md) |
| [`recoverable.py`](recoverable.py) | standard | recovery after a commit: state only in the executor's data, so a killed Worker and a restore lose nothing committed (P-7, D7) |
| [`nonconforming.py`](nonconforming.py) | client | illegal and stale commits sent past the SDK's checks: the Engine refuses them and applies nothing |

Every program is an `entelia.raw.Executor` (`execute(activation)`) or an `entelia.StandardExecutor`: the SDK's
two levels. A Worker hosts nothing else.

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
