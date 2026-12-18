# Completion evidence: Engine, SDK, SEL (2026-12-18)

What was checked against [`completion-goal.md`](completion-goal.md), on which commits, with what result, and what is open. Nothing is
merged. The owner decides after reading this.

## Commits

| Repository | Branch | Head | Base |
|---|---|---|---|
| `entelia` | `feature/engine-sdk-sel` | `7a200bd`, then this report | `origin/develop` `6a06b88` (0 behind) |
| `entelia-sel` | `feature/sel-migration` | `137e26d` | `origin/develop` |

Formal: `v0.1.2` final, `b43a0f2` (pinned in `tests/vectors/formal/sets.json`). Not changed. The SDK of this goal is the Python SDK;
Rust and TypeScript SDKs are later, separate work (the owner's decision, in the goal).

## Results on the final commits

| Check | Commit | Result |
|---|---|---|
| Engine `cargo test --workspace` | `0a3e08e` | 425 passed, 0 failed |
| Engine `cargo clippy -D warnings` | `0a3e08e` | clean |
| Formal replay (`b43a0f2`) | `69353c0` | 1 200 runs, 101 456 commands, 33 situations at 100 or more |
| Python SDK, examples, system tests, oracle on every history | `7a200bd` | 484, 10, 13 passed; 258 histories conform |
| Oracle crate tests, with the new checker test | `7a200bd` | 54 passed |
| Engine mutants | `69353c0` | 17 of 17 caught |
| SEL full suite, MinIO, OpenBao, Dex and built artifacts present | `137e26d`, oracle `7a200bd` | 1 045 passed, 0 failed; 100 histories conform (129 576 operations) |
| SEL contract mutations (in the suite) | `137e26d` | 122 of 122 caught |
| SEL 200-turn conversation (opt-in), release server | `137e26d`, oracle `7a200bd` | passed; the history (14 762 operations) conforms within the 4 GB cap; Agent state 10 to 30 KB, session 3 KB, no growth |
| SEL real model (gpt-oss-20b, ten scenarios) | `137e26d` | 7 of 7 passed; one call at a time; recall after compaction right |
| SEL mypy (`std`, packages, `conformance`, `tools`) | `137e26d` | no errors in 93 files |
| `perf-check.sh` | `69353c0` | no regression (below) |

Not run: local inference (no local model here); the S3 variant of a link test (S3 has no links). The engine commits after `69353c0`
change the oracle's search and documents only; everything the oracle checks was run again on `7a200bd`.

## Deterministic checks and the real model, apart

**Deterministic** (scripted models, in-process benches and real Engines, every history checked by the oracle): the contracts are
verified here, among them parallel tool calls, approval without a held Worker, recovery after a Worker is killed at every commit,
lost answers, late answers, unknown effects told, settled and handed on, compaction without growth, stop, cancel and close.

**Real model** (gpt-oss-20b through OpenRouter, the ten scenarios in seven tests): shows that a real backend and the Agent work
together. It does not verify a contract the deterministic tests do not, and it is not reliable on its own: in two of five runs
gpt-oss-20b, in "several tools in one turn", wrote a tool's output itself instead of calling it, or answered with nothing after the
results. **The model made one call at a time in every run: parallel calls are verified with scripted models only, not with a real
model.** An empty answer now ends the turn as "the model gave no answer" (before: an empty reply).

## The history checker

SEL's credential recovery test was left undecided ("the search budget (2 000 000 states) ran out"), in two of four runs. About 130
long-poll acquires were open when every credential was disabled, and some 80 were refused. A refusal as disabled changes no checked
state, but each order of them counted as another search. Now such a refusal, where its credential is already disabled, is placed there
and in no other order: any order that places it later is one with it there, every other operation in the same state, at a time no
later than any unplaced answer. Formal's contract, the operations checked, real-time order, the 2 000 000-state limit and the test's
Worker concurrency are unchanged (`69a906f`).

Compared, old checker against new, on every recorded history on disk:

| Histories | Old | New |
|---|---|---|
| 314 recorded | pass | pass |
| 2 recorded: the credential recovery run the old checker could not decide | inconclusive (63 s) | **pass** (0.1 s) |
| 1 recorded: an SDK test's history altered on purpose | fail | fail |
| 283 corrupted: one applied commit answers another journal record | fail | fail |
| 2 corrupted the same way | inconclusive | **fail** |
| 19 corrupted: a refusal as disabled moved before the first disable | fail | fail |

Wherever the old checker decided, the new one decides the same; where it could not, the new one does, and every corrupted history
fails. A new oracle test has 40 overlapping refusals around a fault: before, inconclusive; now the fault is found, and the same history
without it passes. The package lifecycle tests, credential recovery included, passed twice in a row with the new checker; SDK
(484), examples (10) and system (13) pass with it, every history conforming.

**Memory** (`7a200bd`). The opt-in 200-turn conversation's history (522 MB) needed 5.9 GB to check, over the 4 GB cap; on
2026-12-15 it fit in 3.3 GB. The search kept a whole copy of its state at almost every level (12 269 of 12 296: there is nearly
always more than one operation that can come next), and the state carries what grows with the history: receipts, leases, rights
issued and, since the Worker credentials of 2026-12-16, each right's credential. Memory was the depth times the history. Now,
where there is a choice, the state is kept whole every 8 levels; a later candidate makes it again from the last one kept by placing
again the operations placed since (an operation placed again leads to the same states, in the same order), and keeps it there. The
order of the search, the budget, the memo and the reports are unchanged: on all 628 recorded and corrupted histories the answers are
byte for byte those of the checker before. The long history: 1.7 GB, 144 s (5.9 GB, 131 s before); a failing one: 51 s (39 s).

## Static types (SEL)

mypy on `std`, every package, `conformance` and `tools`: 264 errors before, **none** after (93 files). No `type: ignore`, no `cast`.
Optional values are narrowed where they can be None, and asserted where an invariant holds and the code would fail anyway, with the
reason. Recorded and wire JSON stays dynamic (`Any`, `dict[str, Any]`), said so where it matters. Found on the way and fixed:

- a Sandbox write whose directory another writer removed meanwhile wrote relative to the current directory: it is a conflict now;
- the gateway's streamed reply could fail when another thread re-read the key;
- a policy naming a raw program without a descriptor raised: such a type is not known there;
- two conformance messages crashed instead of reporting the violation.

**In the SDK's own type definitions** (not changed: the SDK interface is approved as it is):

- `StandardExecutor.State: ClassVar[type[State]]` is not tied to the type parameter: `cls.State()` is the base `State` to a checker;
- `HandlerContext.via` is declared `Endpoint`, but is None for an input (set behind an ignore);
- `owns(e) -> bool` does not narrow `e` (`TypeGuard[Endpoint]` would);
- `packages.program() -> type` and `installed_type() -> type | None` lose the program's members;
- `worker.current()` is Optional also where the SDK guarantees an activation.

These make callers assert what the SDK knows. Changing them changes the SDK's typed interface: a separate decision.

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

**Time to run again, measured here** (release server, medians; not a bound under other load):

| Failure | Measured |
|---|---|
| Engine killed (SIGKILL) at 1 000 / 10 000 / 50 000 journal records | ready in 3 / 4 / 3 ms; first commit 11 / 12 / 11 ms (worst 19) |
| A Worker gone while holding a right | the next right 987 to 995 ms after its lease ended, with leases of 1 s and 10 s |

An ended lease is revoked by the reaper, which runs every `lease.reaper_interval_ms` (1 000 by default); the measured delay is that
interval. Under other load the reaper's turn, the revoke's write and the next acquire take their own time: the interval is the
design, not a guarantee of the delay.

**SEL, one Agent turn with a real model** (37 turns): 18.6 activations and 22.7 commits a turn, 1.22 commits an activation; commit
p50 / p95 / p99 3.5 / 7.8 / 9.2 ms; 20 to 27 KiB sent a commit. The state of a 40-turn conversation stays between 5.7 and 14.6 KiB.

## Limits stated, not hidden

- A call that starts after its right was taken away cannot be excluded; a lease margin only lowers the chance.
- Where H_NR does not hold, a Tool is not fully conformant: its guarantees are the ledger's, not Formal's.
- Engines on one store need the same scheduler settings.
- If the heir of an unknown effect is gone, or a Tool refuses a resolver, the operator settles it.
- A Session Provider keeps about 110 bytes per session and refuses new sessions beyond some 55 000.
- Recall over many compactions depends on the model.
- The real model is an interoperability check, not a contract check (above).
