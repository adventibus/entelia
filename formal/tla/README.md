# TLA⁺ models

Checked with TLC (`v1.7.4`) through the `agent-formal-verify` plugin's runners: each `.matrix` lists the runs and
properties, each `.mutations` the planted bugs that must be detected.

| Module | What |
|---|---|
| `AgentProg.tla` | one concrete agent program of the model: it makes `MaxN` requests, consumes their results and finishes; its handler disposes of the first admissible event |
| `AbstractEngine.tla` | the engine of the model for that agent: atomic transition, handler, end and KILL steps, each request executed once after its commit, each event delivered once |
| `DurableEngine.tla` | the durable engine: a store with a version, workers under leases with epochs that snapshot and commit by compare-and-swap, crashes, lease expiry, a transactional outbox, an idempotent provider whose acknowledgements may be lost, repeated deliveries; it must refine `AbstractEngine` |
| `Scheduling.tla` | one engine evaluating the transition or the handler while events arrive for ever: alternation prevents starvation |

Properties of `DurableEngine`: `Refines` (every step is an abstract step or a stutter), `OutboxRequested`,
`NoDuplicateEvent`, `FencedAfterEnd`, `RequestsExecuted`, `Settles`. Of `Scheduling`: `FlowProgresses`,
`EventsHandled`.

```sh
bash <skill-dir>/scripts/tlc-matrix.sh "$PWD/DurableEngine.matrix"
python3 <skill-dir>/scripts/mutate.py "$PWD/DurableEngine.mutations"
```
