# SDK P0 measurements (2026-12-16)

The SDK's own costs ([`sdk.md`](../spec/sdk.md) §6.6), by `sdk/python/bench/bench_sdk.py`, run
once on `feature/sdk-p0`. A gate of the SDK, separate from the Engine's floors
([`phase-5.md`](phase-5.md)).

**Machine.** AMD Ryzen 7 9700X (16 logical CPUs), Linux 7.0, Python 3.12.12; load average 3.1–3.3
during the runs (another agent was building). Server: the **debug** build of `entelia-server`
(`f0cb2e6`), store on `/dev/shm`. With a debug server, the server is most of every figure: the
SDK layers are what changes between rows, not the absolute numbers.

**Workload.** 64 counter executors, each counting to 20 (1 280 commits), on 8 slots. Latency is one
activation (from the right granted to its release answered). Memory: peak RSS of the measuring
process; for process slots, the eight children's RSS and PSS (PSS counts the pages shared with the
parent once).

One commit per activation (`--per-activation 1`: acquire, commit, release each time):

| config | commits/s | p50 ms | p95 ms | RSS MB | children RSS MB | children PSS MB |
|---|---|---|---|---|---|---|
| raw (Level 0) | 831.9 | 5.99 | 8.43 | 36.9 | – | – |
| C9 program (`translate`) | 813.6 | 6.10 | 8.89 | 36.1 | – | – |
| Program API (`translate`) | 782.0 | 6.29 | 9.43 | 36.9 | – | – |
| Worker, thread | 772.3 | 6.43 | 9.51 | 33.7 | – | – |
| Worker, process | 757.5 | 6.83 | 9.95 | 34.3 | 222.1 | 54.0 |

Up to 20 commits per activation (`--per-activation 20`: the per-commit cost of each layer;
latency is a whole activation of 20 commits):

| config | commits/s | p50 ms | p95 ms | RSS MB | children RSS MB | children PSS MB |
|---|---|---|---|---|---|---|
| raw (Level 0) | 2154.3 | 62.48 | 73.06 | 36.8 | – | – |
| C9 program (`translate`) | 2022.7 | 68.20 | 80.83 | 36.8 | – | – |
| Program API (`translate`) | 1875.6 | 77.01 | 90.33 | 37.0 | – | – |
| Worker, thread | 1806.5 | 78.68 | 91.67 | 33.8 | – | – |
| Worker, process | 1937.6 | 71.36 | 82.80 | 34.4 | 222.6 | 53.7 |

Reading: the translation and the Program API cost about 6 % and 13 % of raw throughput per
commit; the Worker adds little over its program's translation. Process slots cost about 7 MB of
unshared memory per slot (PSS) and are within the run-to-run noise of thread mode in throughput
(the parent checks and sends while the child computes). Single runs on a loaded machine: compare
orders of magnitude, not the last digit.
