# Phase 5 measurements

Throughput and latency of the Engine over the SQLite Store, the cost of checkpoints, restore time
by checkpoint interval, and offered acquires among many executors (`milestone-1.md` Phase 5). They
set the default checkpoint interval (`architecture.md` §6) and record what the durable runtime
costs before the server adds HTTP and long-polling (Phase 6).

Reproduce with

```
cargo run --release -p entelia-store-sqlite --example measure [-- [quick] [section…]]
```

(sections 1–5; `quick` runs a tenth of each). The store is a file on the build directory's disk,
`synchronous = FULL` (`store-sqlite.md` §2), WAL mode. The figures below are from one run on an
8-core desktop CPU with an NVMe SSD under Linux, release build, December 2026. They are
indicative: what matters is how they scale, not their absolute values.

An *activation* is one offered acquire, one commit (read what arrived, compute, write one message
per owned endpoint) and one release: three write transactions.

## 1. One Worker, sequential

5 000 activations over 100 executors in a ring of channels.

| transition | p50 ms | p99 ms | max ms |
|---|---|---|---|
| acquire (offered) | 1.07 | 2.09 | 2.87 |
| commit | 1.06 | 2.19 | 4.08 |
| release | 1.00 | 1.99 | 3.92 |

311 activations/s. Every transition costs about one `fsync` of the WAL (≈ 1 ms on this disk);
the Engine's own work for these transitions is a small fraction of it: with the store on a RAM
disk (`ENTELIA_MEASURE_DIR` on a tmpfs) the same run does several thousand activations/s
(≈ 0.06–0.07 ms per transition).

## 2. Concurrent Workers

| Workers | executors | activations/s |
|---|---|---|
| 1 | 100 | 311 |
| 4 | 1 000 | 302 |
| 16 | 1 000 | 302 |

Throughput does not grow with Workers: the SQLite Store has one writer and commits each write
transaction with its own `fsync` (`store-sqlite.md` §3), so write transactions are serialized at
the disk's sync rate. Workers wait; none fails. This is a property of this backend under
`synchronous = FULL`, not of the Engine (engine.md §10); group commit in the Store would raise it
and is left for when a deployment needs more than a few hundred transitions per second.

## 3. Checkpoint interval

A journal of 20 000 records over 100 executors, written with checkpoints every `interval` records;
then `verify`, a restore to `|J| − 1` and a restore to `|J| / 2`.

| interval | activations/s | checkpoints | restore to \|J\| − 1 (ms) | restore to \|J\|/2 (ms) | verify (ms) |
|---|---|---|---|---|---|
| 0 (none) | 302 | 0 | 33.9 | 19.7 | 37.7 |
| 100 | 292 | 200 | 5.2 | 6.8 | 63.0 |
| 1 000 | 296 | 20 | 4.9 | 3.8 | 47.3 |
| 10 000 | 296 | 2 | 21.9 | 3.5 | 44.8 |

Replay costs about 2 µs per record here. A restore replays from the latest checkpoint at or before
its prefix, so the interval bounds that part. `verify` replays from `M0` and also compares every
checkpoint, so more checkpoints make it slower.

## 4. Offered acquire among many executors

`n` executable executors, 100 of them exposed and idle (offered at most once per interval); 2 000
offered acquires, each released at once.

| n | p50 ms | p99 ms | max ms |
|---|---|---|---|
| 1 000 | 1.60 | 3.17 | 20.75 |
| 10 000 | 1.63 | 9.35 | 10.51 |
| 100 000 | 2.30 | 3.47 | 8.47 |

The cost hardly depends on `n` (on a RAM disk: ≈ 0.6 ms at 1 000 and at 10 000). It is not
negligible Engine work, though: building and offering a page of `E + 1 = 101` candidates costs
about 0.5 ms more than section 1's acquire, which on this disk the `fsync` partly masks. It grows
with the number of exposed executors `E`, not with `n`. The Engine lists the first `E + 1` candidates by key from an index
(`scheduler.md` §2, rule 4), never all executable executors. The 10 000-executor starvation test
(`scheduler.md` §6, `fair_starves_no_executor_at_scale`) checks the matching fairness bound.

## 5. State size

`n` executors, 100 records; one explicit checkpoint, then a restore to 99 (which drops that
checkpoint and rebuilds from `M0`).

| n | checkpoint (ms) | checkpoint size (KiB) | restore (ms) |
|---|---|---|---|
| 1 000 | 2.5 | 34 | 9.1 |
| 10 000 | 16.6 | 368 | 88.7 |
| 100 000 | 175.4 | 4 133 | 945.3 |

A checkpoint costs time and space in proportion to the state, about 1.7 µs and 41 bytes per
executor here. A restore rewrites the whole materialized state, so with many executors it costs
far more than the replay itself, whatever the interval.

## Decisions

- **Default checkpoint interval: 10 000 records** (`EngineConfig::default()`, `[checkpoint]
  interval_records`). A restore then replays at most 10 000 records (≈ 20 ms here). A checkpoint
  of 100 000 executors (175 ms, 4 MB) every 10 000 commits adds about 2 % to their cost on this
  disk (more on a faster one, where commits are cheaper) and about 400 bytes per record of
  storage. While it is written it holds the single writer, so every Worker's transitions wait
  that long (≈ 175 ms at 100 000 executors) once per interval. A shorter interval buys
  little: restore time is dominated by rewriting the state once the state is large. `0` (none)
  stays available.
- **Checkpoints are kept** while their prefix is retained (engine.md §9); none are pruned. With
  the default interval their storage grows with the journal at a similar rate. Pruning old
  checkpoints is a physical policy that can be added without changing any semantics if a
  deployment needs it.
- **Scheduler defaults** (`idle_offer_interval_ms = 60000`, `max_retry_delay_ms = 300000`) are
  kept: the offered acquire's cost does not depend on them or on the number of executors (§4);
  they bound how long an idle exposed executor or a hinted retry waits, which is a deployment
  choice, not a cost.
- **Durability stays `synchronous = FULL`.** It is the Store's contract (durable on `Ok`), not a
  setting; it is what makes each transition cost one `fsync` (§1–2).
