# Completion evidence: Engine, SDK, SEL (2026-12-18)

What was checked against [`completion-goal.md`](completion-goal.md), on which commits, with what result, and what is still open. Nothing is
merged. The owner decides after reading this.

## Commits

| Repository | Branch | Head | Base |
|---|---|---|---|
| `entelia` | `feature/engine-sdk-sel` | `69353c0` | `origin/develop` `6a06b88` (0 behind) |
| `entelia-sel` | `feature/sel-migration` | `7aa76f9` | `origin/develop` |

Formal: `v0.1.2` final, `b43a0f2` (pinned in `tests/vectors/formal/sets.json`). Not changed.

## Results

| Check | Result |
|---|---|
| Engine: `cargo test --workspace` | 424 passed, 0 failed |
| Engine: clippy | clean |
| Formal replay at `b43a0f2` | passed: 1 200 runs, 101 456 commands, 33 situations each at least 100 times |
| Engine mutants | 17 of 17 caught |
| SDK (Python) | 484 passed; oracle: 235 histories conform |
| Examples | 10 passed |
| System tests | 13 passed |
| SEL, full suite (without scale and real model) | 967 passed, 1 error (the format test's earlier build ran on the new SDK: fixed, 10 passed); 80 histories conform |
| SEL contract mutations | caught (in the full suite; 122 of 122 before the last fixes) |
| SEL with MinIO, OpenBao, Dex and package artifacts | 190 + 26 passed; one test open (below) |
| Real model (gpt-oss-20b, OpenRouter), the ten scenarios in 7 tests | 7 of 7 on `7aa76f9`; earlier runs 6 of 7 (below) |
| Independent reviews | two, of disjoint parts: 9 + 8 defects, all confirmed, fixed and with a regression test each |

## Open

1. **The credential recovery test's history is not decided by the oracle.** The test's own assertions pass. The checker gives up
   (2 million states, also 200 million; 2 billion not finished in 25 minutes). About 130 long-poll acquires are open when every credential
   is disabled; 82 of them are refused. The checker's memo includes each operation's time, so orders of those refusals count as new
   states. No violation found: acquire and disable-all are one write transaction each; the deepest failed order is an impossible one
   (the right was granted before the disable, and the late commit refused after it). Not counted as passing. Decision asked of the owner:
   a better search in the checker, fewer slots in this test, or leaving it open.
2. **Only a Python SDK exists.** The goal names Python, Rust and TypeScript; no Rust or TypeScript SDK was ever in git. Needs the
   owner's decision.
3. **The real model is not always reliable.** In two of four runs, gpt-oss-20b in "several tools in one turn" wrote a tool's output
   itself instead of calling it, or answered with nothing after the results; the final run passed. An empty answer now ends the turn as
   "the model gave no answer" (before: an empty reply). The test is unchanged.
4. **Parallel tool calls** are supported and tested in process; gpt-oss-20b made one call at a time in every run.
5. **SEL mypy**: 263 reports, nearly all Optional narrowing; never a gate; none found to be a defect.

## Limits stated, not hidden

- A call that starts after its right was taken away cannot be excluded; a lease margin only lowers the chance.
- Where H_NR does not hold, a Tool is not fully conformant: its guarantees are the ledger's, not Formal's.
- Engines on one store need the same scheduler settings.
- If the heir of an unknown effect is gone, or a Tool refuses a resolver, the operator settles it.
- A Session Provider keeps about 110 bytes per session and refuses new sessions beyond some 55 000.
- Recall over many compactions depends on the model.

## Performance and recovery

On this machine (AMD Ryzen 7 9700X, NVMe, ext4), load about 2, nothing else heavy running.

**`scripts/perf-check.sh`** (release build, five runs each, limits unchanged): no regression.

| Workers | Engines | activations/s (median) | limit | p95 ms (median) | limit |
|---|---|---|---|---|---|
| 1 | 1 | 282 | 273 | 5.40 | 6.14 |
| 4 | 1 | 987 | 857 | 4.82 | 5.75 |
| 16 | 1 | 2 073 | 1 701 | 9.14 | 11.30 |
| 16 | 3 | 1 135 | 986 | 5.52 | 6.48 |

The full matrix (1, 4, 16, 64 Workers; 1 and 3 Engines; memory and disk; 1 to 64 commits an activation; 100 to 10 000 exposed
executors) is in [`../measurements/engine-kernel.md`](../measurements/engine-kernel.md).

**Time to run again** (release server, medians):

| Failure | Result |
|---|---|
| Engine killed (SIGKILL) at 1 000 / 10 000 / 50 000 journal records | ready in 3 / 4 / 3 ms; first commit 11 / 12 / 11 ms (worst 19) |
| A Worker gone while holding a right | the next right comes 987 to 995 ms after its lease ended, with leases of 1 s and 10 s |

A lease that ended is revoked by the reaper, every `lease.reaper_interval_ms` (1 000 by default), so a Worker that is gone is
replaced at most one interval after its lease. Nothing waits longer than that.

**SEL, one Agent turn with a real model** (37 turns): 18.6 activations and 22.7 commits a turn, 1.22 commits an activation; commit
p50 / p95 / p99 3.5 / 7.8 / 9.2 ms; 20 to 27 KiB sent a commit. The state of a 40-turn conversation stays between 5.7 and 14.6 KiB.
