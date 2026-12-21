# Completion evidence: Engine, SDK, SEL (2026-12-18, review fixes 2026-12-20 and 2026-12-21)

What was checked against [`completion-goal.md`](completion-goal.md), on which commits, with what result, and what is open. Nothing is
merged. The owner decides after reading this.

## Commits

| Repository | Branch | Head | Base |
|---|---|---|---|
| `entelia` | `feature/engine-sdk-sel` | `f9b7bf1` (the review fixes), `50f19a8` (the re-review's fix), `5604249` (a system-test reference), then this report | `origin/develop` `6a06b88` (0 behind) |
| `entelia-sel` | `feature/sel-migration` | `f11915a` (after the review fixes), `5ba8f57` (the re-review's fix) | `origin/develop` |

The owner's review of `46ebd62` and `137e26d` approved the Engine and SEL structure and asked for SDK fixes before the merge. They
are in [Review fixes](#review-fixes-2026-12-20); the results below that name `f9b7bf1` or `f11915a` were run again after them. The re-review of `7e0cd15` and `f11915a` asked for two
more ([Re-review fixes](#re-review-fixes-2026-12-21)); the first rows below are the full run on the final commits after them.

Formal: `v0.1.2` final, `b43a0f2` (pinned in `tests/vectors/formal/sets.json`). Not changed. The SDK of this goal is the Python SDK;
Rust and TypeScript SDKs are later, separate work (the owner's decision, in the goal).

## Results on the final commits

| Check | Commit | Result |
|---|---|---|
| Python SDK, examples, oracle on every history | `50f19a8` | 490, 10 passed; 246 histories conform |
| System tests, oracle on every history | `5604249` (SDK as `50f19a8`) | 15 passed; 13 histories conform; `test_11` 8 of 8 more runs passed |
| Python SDK mypy; SEL mypy (with `tests/invocations.py`) | `50f19a8`; `5ba8f57` | no errors in 19 files; no errors in 94 files |
| SEL full suite, MinIO, OpenBao, Dex and built artifacts present | `5ba8f57`, SDK `50f19a8` | **1 054 passed, 0 failed**, 9 skipped; 100 histories conform (128 481 operations) |
| SEL 200-turn conversation (opt-in), release server | `5ba8f57`, SDK `50f19a8` | passed; the history (14 838 operations) conforms; Agent state 10 to 30 KB, session 3 KB, no growth |
| Engine `cargo test --workspace` | `0a3e08e` | 425 passed, 0 failed |
| Engine `cargo clippy -D warnings` | `0a3e08e` | clean |
| Formal replay (`b43a0f2`) | `69353c0` | 1 200 runs, 101 456 commands, 33 situations at 100 or more |
| Python SDK, examples, system tests, oracle on every history | SDK fixes (`f9b7bf1`) | 490, 10, 13 passed; 259 histories conform |
| Python SDK mypy | `f9b7bf1` | no errors in 19 files; no `type: ignore` left |
| Oracle crate tests, with the new checker test | `7a200bd` | 54 passed |
| Engine mutants | `69353c0` | 17 of 17 caught |
| SEL full suite, MinIO, OpenBao, Dex and built artifacts present | `137e26d`, oracle `7a200bd` | 1 045 passed, 0 failed; 100 histories conform (129 576 operations) |
| SEL full suite on the SDK fixes | `137e26d` + the SEL typing changes, SDK `f9b7bf1` | 1 044 passed, 1 failed (a race in the S3 test's wait, fixed in `f11915a`, below); 100 histories conform (131 103 operations) |
| SEL tests changed by the review (identity check, recovery, effects, S3) | `f11915a` | 19 passed; 12 histories conform |
| SEL contract mutations (in the suite) | `137e26d` | 122 of 122 caught |
| SEL 200-turn conversation (opt-in), release server | `137e26d`, oracle `7a200bd`; again on SDK `f9b7bf1` | passed both times (again: 14 917 operations); the history (14 762 operations) conforms within the 4 GB cap; Agent state 10 to 30 KB, session 3 KB, no growth |
| SEL real model (gpt-oss-20b, ten scenarios) | `137e26d` | 7 of 7 passed; one call at a time; recall after compaction right |
| SEL real model on the review fixes | `f11915a`, SDK `f9b7bf1` | 7 of 7 passed; in the worker-kill scenario 1 run, nothing asked for again; one call at a time |
| SEL real model on the final commits | `5ba8f57`, SDK `50f19a8` | not run again: the re-review fixes change how a commit is encoded and a test check; the deterministic suites above cover both |
| SEL mypy (`std`, packages, `conformance`, `tools`) | `137e26d`; `f11915a` on SDK `f9b7bf1` | no errors in 93 files |
| `perf-check.sh` | `69353c0` | no regression (below) |

Not run: local inference (no local model here); the S3 variant of a link test (S3 has no links). The engine commits after `69353c0`
change the oracle's search and documents only; everything the oracle checks was run again on `7a200bd`.

## Review fixes (2026-12-20)

Each existing operation now has one meaning; nothing was added to the SDK. A reproduction test for each failed on `46ebd62` for the
reason named.

| Finding | Fix | Reproduction |
|---|---|---|
| P1: a commit's content in two places (`Execution.steps` a public list; the encoding cached apart; the view after a lost answer recomputed) | A commit is taken once: its steps and their encoding are one snapshot used by the local check, the request, every resend and the view after a lost answer, which confirms that commit and computes nothing. `steps` is read-only; an `Execution` is committed only under the `(x, n)` it was built for | `test_the_steps_of_an_execution_are_its_own`, `test_an_execution_is_committed_only_under_the_commit_it_was_built_for` |
| P1: a raw program's return read as "nothing to do", so an exposed executor waited for its idle interval | Returning gives the right back and says nothing more: released with hint 0. Only the standard model, having committed nothing, gives the internal idle hint for its release (it never stands for the empty commit). Back at once on the same view: `idle_retry_ms`, the Worker's pace, not a contract | `test_a_program_that_returns_without_committing_is_offered_again_not_left_idle` |
| P2: `@on_refusal` without the state function's rules; a handler that committed itself raised the refusal again | It returns nothing, its context ends with it, nothing changes after `enter`/`terminate`; a commit of its own handles the refusal | `test_a_refusal_handler_that_commits_itself_has_handled_the_refusal`, `test_a_refusal_handler_returns_nothing_and_changes_nothing_after_ending` |
| P2: the control field set on the shared `State` class | The field is the program's, bound to the state it runs on | `test_two_programs_on_one_state_class_each_have_their_own_control_field` |
| P2: typing | Decorators keep their functions' signatures; `State: type[S]`; `via: Endpoint \| None`; `owns() -> TypeGuard[Endpoint]`; packages return program types; `current()` stays Optional (SEL calls it outside activations), its docstring says where it is never None. SEL narrows `via` in the eight message handlers that use it | mypy over the SDK and SEL |

One existing SDK test relied on a raw return counting as idle; it uses a standard program now.

**Non-repeatable calls by identity.** In one real-model run the Sandbox ran `echo survived-9` twice after the Agent's Workers were
killed. The transcript shows two calls of the model, the second after it had the first's result and with another input (`dir`
added): two logical calls, each invoked once. The test compared commands. Now every test that checks recovery of effects checks
∀c. |Invocations(c)| ≤ 1 with c the logical call (its end and key) and the ledger's `call_id`, never the command
(`tests/invocations.py`): each invocation reserved in the ledger as non-repeatable under the same identity, at most one attempt.
Its regression tests: the same call invoked twice, under its own or a new `call_id`, a second attempt, an invocation not reserved or
under another call's identity, fail; two calls for the same command pass. `test_agent_recovery` (Workers killed at each harness
boundary) checks it and that three calls for one command each ran; the effects tests check that an uncertain call never runs again
while a new call for it does. With a real model, a command asked for again is printed as the model's measure, not a failure.

**A race in a test.** The S3 conversation test waited for four archived transcript entries; the first turn alone writes four, and
the archive is written by calls after the answer. It waits for both turns' answers now; the assertion is unchanged.

## Re-review fixes (2026-12-21)

| Finding | Fix | Reproduction |
|---|---|---|
| P1: the snapshot reused `meter.encoded` when its length matched the steps; the meter's list is mutable, so a changed entry was sent while the check and the view after a lost answer used the steps | A commit is encoded from its steps when it is taken; the meter only measures. `Execution.x` and `Execution.n` are read-only. No new API | `test_the_steps_of_an_execution_are_its_own` changes `meter.encoded` (same length) and assigns `x`, `n`; it failed on `7e0cd15` (the changed encoding was sent) |
| An invocation against a ledger row with no attempts passed; `Ledger.unsettled()` makes such a row for a call never started, so a row is no reservation | An invoked non-repeatable call needs exactly one attempt reserved; a call not invoked may have none, or one of unknown outcome | `test_the_same_call_invoked_twice_is_told` with a row of 0 attempts and one invocation; it failed on `f11915a`'s check |

**A system test's reference.** On the final run `test_11_worker_independence` failed once, then 1 of 3 runs alone. It compares the
API-only Leaf with `tests/system/functional.py`, the raw translation this branch added for the witnesses in place of `translate`.
That translation left out the final `comp` (F of `H₁ … H_k · T · F`) when no transition was taken, unlike `translate` on develop and
the API-only Leaf; chaos timing sometimes gives a Leaf a message it does nothing with. Fixed in the reference (`5604249`); the
assertion is unchanged. `test_the_api_only_leaf_and_the_translation_make_the_same_commit` compares both on such a view without an
Engine and failed before the fix. Test code only: the SDK, the standard model and the Engine are not involved.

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

**In the SDK's own type definitions** (found then; fixed on the owner's review, [Review fixes](#review-fixes-2026-12-20)):

- `StandardExecutor.State: ClassVar[type[State]]` is not tied to the type parameter: `cls.State()` is the base `State` to a checker;
- `HandlerContext.via` is declared `Endpoint`, but is None for an input (set behind an ignore);
- `owns(e) -> bool` does not narrow `e` (`TypeGuard[Endpoint]` would);
- `packages.program() -> type` and `installed_type() -> type | None` lose the program's members;
- `worker.current()` is Optional also where the SDK guarantees an activation.

These made callers assert what the SDK knows.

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
