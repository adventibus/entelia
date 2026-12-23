# Completion evidence: Engine, SDK, SEL (2026-12-18, review fixes 2026-12-20 and 2026-12-21, SDK draft and packages 2026-12-22, pre-merge review fixes and final proof 2026-12-23)

What was checked against [`completion-goal.md`](completion-goal.md), on which commits, with what result, and what is open. Nothing is
merged. The owner decides after reading this.

## Final proof after the fourth review (2026-12-23)

The fourth review (of entelia `a0700f5`, SEL `fe900d9`) found one Host defect and asked for proof, not new features:
a custom Agent through SEL's whole package lifecycle, the whole SEL suite in one process, the 200-turn conversation and
the credential check's cost on the final commits, Graph Engineering public and reproducible, and an independent review.

| Repository | Final commit | Since the third review |
|---|---|---|
| `entelia` | `43bb313` | `9786e7e` Host; `8dee09f` scope measurement; `43bb313` Host (independent review) |
| `entelia-sel` | `abee372` | `98ac7f7`, `17533ba` restore check; `33e8944` test memory; `2dbd3d8` independent review; `abee372` retained histories in the new formats |
| [`entelia-graph-engineering`](https://github.com/adventibus/entelia-graph-engineering) (public, `develop`) | `524ceae` | the custom-Agent lifecycle tests, a reproducible platform, its own review fixes |

**Fixes.**
- **Host (`9786e7e`).** `supervise` reached the fence only through a running package, so a host that died
  uninstalling its last package left its credential enabled under the next host. `supervise` now fences first. The
  crash test had its own bug: it reused the parameter name `first` for the dead host's process, so its `start` case
  ran the `supervise` path since `207dfc9`; renamed, it now calls `start` first. New case `uninstalling`: fails on the
  old `supervise` (`'enabled' == 'disabled'`), passes now.
- **SEL restore check (`98ac7f7`), found by the custom-Agent verification.** It guessed a package's wheel from the
  package's name (`ge/graph` → `ge_graph-*.whl`); an outside package built as `graph_engineering-*.whl` was refused by
  `check-lock`, `switch`, `restore-reconcile`, `recover` and `resume` whenever artifacts were checked (`acme-pdf`
  passed only because its names agree). A wheel is now found by the manifest it carries.
- **SEL restore check (`17533ba`), found the same way.** A wheel whose file differs from its RECORD made the check
  raise (a traceback) instead of report it; reported now, and the platform tool refuses such a wheel given to
  `switch --wheel`.
- **SEL test memory (`33e8944`).** The whole suite in one process was killed at 4 GB and 6 GB caps. Measured per
  file: `test_commit_bounds.py` took the test process from 274 MB to 4.9 GB with no more live objects (421 064 →
  421 654): freed memory the allocator kept. A module fixture collects and trims after each file (test process only).
- **Docs**, from the verification's gaps: `building-on-sel.md` "Your package in SEL's package lifecycle" (artifacts,
  a supervised system, switch, withdraw and uninstall, the `in_plan` refusal for the sessions' target package, tests
  with the unrestricted token off), the gateway's `502` until the alias `sessions` is bound; what `unhostable` lists.

**Custom Agent through SEL's package lifecycle.** Built by a separate agent in Graph Engineering, with no change to
SEL or Entelia, through the platform tool (artifact checks on), the Configurator and the User API, on real Engines with
every Worker under a scoped credential (`tests/test_sel_lifecycle.py`):

| Point | Result |
|---|---|
| installed without changing SEL (`artifacts.py add`) | passed |
| installed and activated by the Configurator (`switch`; a task sent before it waited, then was answered) | passed |
| conversations with its own Agent type (`ge.agent`, the sessions' target) | passed |
| upgraded with a conversation open (old credential disabled, old Worker gave up with 75) | passed |
| the conversation's state kept and resumed (same executor, same revisions and digest) | passed |
| an incompatible version refused (lock, generation, credential, running Worker unchanged) | passed |
| Workers SIGKILLed four times during an analysis (results equal the domain's, each written once) | passed |
| uninstalled and installed again (the waiting call answered by the same executor) | passed on a system whose plan does not name the package: a package the plan names, the sessions' target among them, is refused `in_plan` by design (stated in building-on-sel.md) |
| every history checked by the oracle | 7 histories conform (19 351 operations), in the public run below |

**Results on the final commits.**

| Check | Commit | Result |
|---|---|---|
| Whole SEL suite **in one process** (6 GB cap) | SEL `33e8944`, SDK `8dee09f` | 1 063 passed, 0 failed, 13 skipped as usual; 100 histories conform (130 487 operations); 1 h 04 min; peak 5.5 GB with Engines and Workers |
| the same | SEL `abee372`, SDK `43bb313` | 1 064 passed, 0 failed, 13 skipped as usual; 100 histories conform (129 656 operations); 1 h 04 min; peak 5.7 GB with Engines and Workers, test process 5.0 GB; no OOM. (The run on `2dbd3d8` before the histories were recorded anew: 92 contract-mutation cases failed, all on the old-format histories.) |
| Python SDK; examples; tally; system | `60d311f` (= `8dee09f` but the measurement's own fix) | 507; 11; 8; 15 passed; 246, 11, 5, 13 histories conform |
| Cargo | `92dc663` (Engine crates unchanged since) | 428 passed, 0 failed |
| 200-turn conversation, release server (Engine code unchanged since it was built) | SEL `abee372`, SDK `43bb313` | passed; 14 849 operations conform; Agent state 10.5 to 30.3 KB (compaction keeps it bounded), session 3.1 KB, no growth |
| `perf-check.sh` | `60d311f` | no regression (1/4/16/16×3: minimum 273/857/1701/986 activations/s, p95 4.15/5.04/9.31/5.63 ms) |
| Credential scope cost (`measure -- scope`, 128 executors, 4 000 activations × 3) | `8dee09f` | global token 307/307/275 act/s, acquire p50 1.03 ms; credential without classes 304/276/306, 1.04 ms; of one class 278/308/306, 1.03 ms: no measurable cost |
| Graph Engineering from a fresh clone of its public repository, platform built by its `scripts/snapshot.sh` from the public repositories | app `6c0273f`, entelia `43bb313`, SEL `2dbd3d8` (`abee372` changes only recorded test histories) | 22 passed, 0 failed; 7 histories conform (19 351 operations) |
| Formal replay; Engine mutants | `2b86971` | as below; the Engine's code is unchanged since, so the results stand (the review accepts this) |
| mypy | SDK `9786e7e`; SEL `2dbd3d8` | no errors (21 files; 93 files) |

**Independent review of the final changes** (a fresh reviewer given the code, not these conclusions; entelia
`2b86971..8dee09f`, SEL `251bfe2..17533ba`, Graph Engineering). No blocking bug in the Engine or the oracle. Found and
fixed, each with a test that fails on the old code:

| Finding | Fix |
|---|---|
| a new host's first `stop` left a dead host's Workers running | `stop` fences first (entelia `43bb313`) |
| a credential the Engine does not know (store restored from an older backup) made every host operation fail | passed over: it holds no right (`43bb313`) |
| `too_many_started` could last the rest of a conversation (runs that ended stay entries until stopped) | the Model's own stop call, answered `ok`, makes an entry done; nothing is dropped (SEL `2dbd3d8`) |
| `session_fields` changed a committed target's meaning with no new state format | `std.session` format 6, `std.sessions` format 4; older states refused, never converted (`2dbd3d8`); the retained test histories recorded anew (`abee372`) |
| the restore check still raised on a truncated wheel or a manifest that is no YAML | reported; the platform tool refuses such a wheel (`2dbd3d8`) |
| Graph Engineering's snapshot pinned review-branch heads, unreachable after a merge | `snapshot.sh` fetches pull-request heads |

Graph Engineering was then reviewed on its own (a second fresh reviewer) and fixed by a separate agent, not this
platform session: an iterative cycle walk (a 2 000-node cycle raised `RecursionError` and the shared Tool retried
forever), unreadable revision files refused, SEL artifacts kept per snapshot, kill checks that count only kills that
landed while work was pending, inspection that fails on undecodable data, cleanup; README corrected (how it was
written, prerequisites, test-harness reliance on non-public internals, no licence yet). Seven of its new tests fail on
the old code. Its history was backed up and rewritten before publication (author e-mail replaced by a no-reply address,
a local path removed); the published commits are new SHAs, so earlier Graph Engineering commits named in this
document (`7caf8ae`, `af53c10`, `09b137e`) are of the local history kept in a backup bundle.

**Left as stated limits.** The oracle's scope check takes a credential's classes from adds answered `201`: a lost add
answer repeated with `200` leaves that credential's scope unchecked (silently). The reviewer's point that the
`uninstalling` crash case cannot fail holds against `2b86971`; it fails on `a0700f5`, the commit with the defect.

**Still not verified.** Multi-Engine conditions (C-09, docs after the merge). The real model was last run on SEL
`8627cea`. The scope check in the oracle reads typed-state data only.

## Pre-merge review fixes (2026-12-22 and 2026-12-23)

Reviews of the 2026-12-22 work: the first (C-01 to C-09), then two of entelia `2b86971` and SEL `251bfe2` (the
second: C-07's boundary, C-08, the oracle's scope, this evidence; the third: also the tally order and the Session's
implicit coupling to the standard Agent).
Review PRs: adventibus/entelia#61 and adventibus/entelia-sel#7, both into `develop`, not merged.

| Repository | Final commit | Commits since the 2026-12-22 gate |
|---|---|---|
| `entelia` (`feature/engine-sdk-sel`) | `340d639` | `567ffd1`, `1935324`, `a5a2130`, `2b86971` (first review); `207dfc9`, `07b844b`, `972c5e3` (second); `340d639` (third) |
| `entelia-sel` (`feature/sel-migration`) | `fe900d9` | `9abae91`, `4e15fab`, `251bfe2` (first review); `cefe749` (second); `fe900d9` (third) |
| `graph-engineering` (local) | `fc30461` | one line: its `std.agent` target names `session_fields` (below) |

| Finding | Fix | Commit | Regression test |
|---|---|---|---|
| C-01/C-02 successive updates, reinstall | a record names every state version its executors may hold (`states`); `successor` carries them; host, SEL lock and Configurator check all; a record without `states` is refused, not converted | entelia `567ffd1`, `1935324`; SEL `9abae91` | `test_artifacts.py` chain; tally replacement; SEL successive-upgrade test |
| C-03 type clash | install and update refuse a type of any other package (installed, switching, uninstalled) | entelia `567ffd1`, `1935324`; SEL `9abae91` | tally; SEL `test_no_package_brings_a_type_of_another` |
| C-04 scope in the acquire's transaction | a named acquire of another class `OutOfScope` (403 `out_of_scope`); an offer narrowed to the credential's classes, both inside the transaction | `1935324`, `a5a2130` | `classes.rs` (class changed by a commit, then refused; offers narrowed); offer baseline re-recorded (35 runs; 59 grants all in scope, 45 refusals all named acquires of another class) |
| C-05 helper atomicity | `Meter.add` checks before counting; `send`/`spawn_data` undo on any failure | `1935324` | `test_execution.py` |
| C-06 digest meaning | `wheel_digest` checks each file against RECORD and refuses unrecorded files; the host keeps the wheel's own sha256 apart | `1935324` | `test_artifacts.py` (tampered file, extra file) |
| C-07 host crash, concurrency | `host.lock`; desired status recorded before acting; a Worker gives up on a disabled credential; a new host fences everything an earlier one left (recorded credentials, stray tokens) **before it first runs, retires or makes a credential**, so a first `start`, `update` or `uninstall` is fenced as a first `supervise` is | `567ffd1`, `a5a2130`, `207dfc9` | tally crash test, parametrized on the first call (`supervise`, `start`): old and stray credential disabled right after it; `test_worker` disabled credential |
| C-08 background obligations | at 32 unfinished background calls (started and not stopped, or asked for and unanswered) a new one is refused `too_many_started` before it is sent; none is dropped | SEL `cefe749` | `test_agent.py`: 33 starts, 32 sent, one refused, the close cancels all 32 |
| Oracle: credential scope | an answered acquire under a credential with classes must give an executor of one of them; class = the facts' `classifier` (`typed-state`, written again in the oracle) on the answer's view; classes from the credential's add or the facts' initial set | `07b844b` | `tests/check.rs` (in scope passes, out of scope fails, initial set, no classifier); two scope mutants in `engine_mutations.py`, each removing the server's and the Engine's check, **both caught** by the oracle on `test_client.py::test_the_oracle_checks_a_credentials_scope` |
| Tally replies read in any order (third review) | a payload is a multiset; the desk kept the last reply in byte order, so `z1` (total 1) after `a2` (total 2) recorded 1. A count only grows (`n ≥ 0` is checked), so the desk keeps the largest total | entelia `340d639` | `test_tally.py`: the desk starts with both replies waiting in the breaking order; it records 2 |
| Session coupled to the standard Agent by a field name (third review) | `U` added `home`, `descs`, `once`, `stream` to any target whose `init` had `home`. Now only those the definition names in `sessions.target.session_fields` (none by default; the standard definition names all four); the settings file only under a `home` so given; the conformance check likewise | SEL `fe900d9` | `test_user_api.py`: a type of its own with a `home` gets it unchanged and no settings path; the standard target gets all four; `test_checks.py`: a changed home is flagged when not named. The old code fails the first test |
| C-09 multi-Engine conditions | after the merge (docs), as the review allows | — | — |

`972c5e3` fixes the mutation script itself: a tree extracted by `git archive` keeps the commit's file dates, so a
later run reusing `--out` took the previous mutant's build as current. Found when the unchanged tree failed the scope
test with a mutant's binary; extracted dated now.

### Results on the final commits

| Check | Commit | Result |
|---|---|---|
| Engine `cargo test --workspace` | entelia `92dc663` (`340d639` changes only a test of `examples/tally`) | 428 passed, 0 failed (62 test binaries; counted over the whole log) |
| Python SDK, oracle (with the scope check) on every history | `972c5e3` (`340d639` changes only `examples/tally`) | 507 passed; 246 histories conform (24 948 operations) |
| `examples/python`; system tests | `972c5e3` | 11 passed, 11 histories conform; 15 passed, 13 histories conform |
| `examples/tally` (Test A) | `340d639` | 7 passed; 4 histories conform (777 operations). The new test fails on the old desk code (`{'c': 1} != {'c': 2}`) |
| SEL, file by file (below), MinIO, OpenBao, Dex, artifacts rebuilt | SEL `fe900d9`, SDK `340d639` | **1 062 passed, 0 failed**, 13 skipped as usual (7 real-model, 3 scale, 1 local inference, 1 S3 link, 1 200-turn); 100 histories conform (128 740 operations); highest peak 3.2 GB (`test_commit_bounds.py`) |
| Test B (graph application, apart) | entelia `340d639`, SEL `fe900d9`, application `fc30461` | 10 passed; 5 histories conform (10 791 operations) |
| Scope mutants | `07b844b` | 2 of 2 caught |
| Engine mutants | `2b86971` | all caught (Engine code unchanged since) |
| Formal replay | `2b86971` | 1 200 runs, 101 456 commands, 33 situations at least 100 times (Engine code unchanged since) |
| SEL 200-turn conversation, release server | SEL `251bfe2` | passed; 14 951 operations conform; Agent state 10.5 to 30.3 KB, session 3 KB |
| mypy | SDK `972c5e3`; SEL `fe900d9` | no errors in 21 files; no errors in 93 files |

**How SEL was run.** This machine had about 6 GB free (other work held the rest), and the whole SEL suite in one
process was killed at a 4 GB cap twice. So each test file ran alone in its own process under a 4 GB cap, and
`test_commit_bounds.py`, whose cases peak at up to 3.2 GB, one test function at a time under 5 GB. Each run had the
oracle check every history it recorded, as in a whole run. Limits: no single uninterrupted SEL run on these commits
(the last one, on `4e15fab`, had 1 059 passed and one failure fixed in `251bfe2`); interactions between files that
only a single process would show are not covered.

**Found by the gate and fixed.** The new tally test first put the counter's replies on the desk's own side of
the channel (a side's payload is what its owner wrote, read by the other side), so the desk never read them and the
test timed out. Moved to the counter's side (`340d639`); against the old desk code it fails (`{'c': 1}`), against
the new it passes.

**Not run again, and why.**
- The real model (gpt-oss-20b): last run on SEL `8627cea` (above); the review does not require a rerun. Since then
  the Agent's model path is unchanged: `cefe749` changes background starts, `fe900d9` which session fields a target
  is given (the standard definition names the same four the Agent had).
- The 200-turn conversation: last run on SEL `251bfe2`; since then `cefe749` changes background starts and
  `fe900d9` how the target's session fields are chosen (the standard definition names the same four).
- Formal replay and the full Engine mutants: the Engine's code is unchanged since `2b86971`; `207dfc9`, `07b844b`,
  `972c5e3` and `340d639` change the Python host, the oracle, the test harness, the mutation script and the tally
  example.
- `perf-check.sh`: last run on `08969d0`; the scope check in the acquire (C-04) has not been measured since.

**Not verified.** Multi-Engine conditions (C-09, docs after the merge). A custom Agent of an outside developer taken
through SEL's whole package lifecycle (install by the Configurator, upgrade with conversations open, uninstall):
Test B runs its own target type, installed by the test kit, not by SEL's package switch. The scope check reads typed-state data only;
under another classifier it is skipped. The Graph Engineering repository is local, not pushed (needs the owner's approval).
Test B's application was changed by one line for `fe900d9` (its second system's `std.agent` target names
`session_fields`); the rest is as its separate builder left it.

## The SDK draft, the package standard and two third-party applications (2026-12-22)

The goal: finish the first Python SDK and the package standard, finish SEL for applications built on it, and prove
both with applications built apart from SEL's development. Plan approved with the owner's conditions (fidelity,
public SDK, SEL review, package layers, Test A and Test B, gate G1–G9).

| Repository | Commits |
|---|---|
| `entelia` | `09a309e` F in every standard commit; `8d7c172` interop Worker; `3ed479b` one public raw interface, Formal step names, examples; `f7317e6` package host, Test A; `08969d0` docs from Test B; `8ba818b` sdk.md module table, api.md list shapes |
| `entelia-sel` | `8f88541` structured input, subagent type, docs; `9dc6aed` std.session format 5, package rules from entelia; `4d143f6` building-on-sel.md from Test B; `a80b772` test Workers import what the tests import; `8627cea` retained histories recorded anew |
| `graph-engineering` (local, not pushed) | Test B, built by a separate agent from the public docs and the frozen exports |

### What changed

- **SDK fidelity.** Every standard commit is `H₁…H_k · T · F` (C9.3): the final compute was missing after
  handlers alone. The budget keeps room for F. `tests/test_spm_translation.py` translates real journals into the
  Formal word (handler only; control change; several handlers then a transition; several commits; a lost answer;
  F over the budget).
- **Public SDK.** Two levels: `raw.Executor.execute(activation)` with `raw.Activation`/`raw.Execution`, and
  `StandardExecutor`. The builder uses Formal's names (`compute`, `read`, `write`, `spawn`, `duplicate`,
  `transfer`, `close`, `terminate`). The Worker adapter, activation management, step checks and the wire are
  internal. Examples: counter, router, request/reply, recoverable, delegation, lifecycle.
- **Package standard.** Six layers kept apart (worker-package.md §1). `entelia.artifacts` holds the language-free
  rules (digest, state versions, compatible replacement); `entelia.host` installs and hosts a package with no SEL:
  an environment per version, a scoped Worker credential per version (E-10), supervised Workers, update and
  uninstall that keep state. SEL's lock adds its own rules on top of `entelia.artifacts`.
- **SEL for applications.** A task may carry a structured `input` (kept until dispatch, then only its digest);
  a subagent's type comes from the agents description; a Tool's unknown-effect limit counts per calling end;
  `building-on-sel.md` answers, per type, creation, protocol, rights, recovery and ending, and covers a target of
  one's own, the library and running a system. std.session is format 5; format 4 is refused, not converted.

### Test A: a package with no SEL (`examples/tally`)

`entelia.host` installs the `tally` wheel (a raw exposed `Desk` and a `Counter` per name) into an environment of
its own with a credential scoped to its types, runs two Workers, and a client uses only the External API.
Checked: 24 adds; every Worker killed (SIGKILL) and restarted by `supervise`; update to 2.0.0 (old credential
disabled, state kept); 3.0.0 with a state version 1.0.0's states are not accepted is refused; uninstall leaves the
inputs pending and `restore_problems` names both types; installing 2.0.0 again commits them with the totals kept;
a wheel that is not a compatible package is refused. 2 passed; the history conforms.

### Test B: a graph application on SEL, built apart

A separate agent built Graph Engineering from the public docs (and, where they fell short, named SEL sources it
read). 12 scenarios, 10 tests, all on real Engines with the oracle. Its gaps, and what was done:

| Gap | Kind | Done |
|---|---|---|
| a session target: what it is given, when it ends (`once`) | docs | building-on-sel.md "A session target of your own" |
| `entelia_std` library, a Tool's answer to the model | docs | building-on-sel.md "The library" |
| Worker and gateway configuration, scripted model, `ENTELIA_CATALOG`, inspecting without the recorder | docs | building-on-sel.md "Running a system" |
| `entelia.host` with a package depending on `entelia-std` | docs | worker-package.md §11 (`index`) |
| standard `ctx.view` | docs | sdk.md §5 |
| snapshot formats | docs | the snapshot is engine.md §14's (`+`/`-` sides); the `/executors` and `/channels` lists (`plus`/`minus`, as M0) now have their shapes in api.md §5; `entelia.testing.system`'s snapshot is the test kit's |
| one target per system (one Session Provider) | platform limit | stated in building-on-sel.md; not changed |
| the caller and ending protocol hand-written on `StandardExecutor` | awkward | std.agent is the reference; no new SDK abstraction (the goal excludes it) |
| SEL's package switch needs the artifacts layout; Test B used `entelia.host` | awkward | by design: the host is the SEL-free path |
| Auth not exercised | coverage | the application needs no outside credential |

On the final commits (entelia `08969d0`, SEL `4d143f6`, exported fresh, the application unchanged): 10 passed;
5 histories conform (10 427 operations).

### Gate on the final commits

| Check | Commit | Result |
|---|---|---|
| Engine `cargo test --workspace` | `8ba818b` | 425 passed, 0 failed (62 test binaries) |
| Python SDK, oracle on every history | `8ba818b` | 498 passed; 244 histories conform |
| `examples/python`; `examples/tally` (Test A); system tests | `8ba818b` | 11; 2; 15 passed; 11, 1, 13 histories conform |
| Test B (graph application, apart) | entelia `08969d0`, SEL `4d143f6` | 10 passed; 5 histories conform (10 427 operations) |
| SEL full suite, MinIO, OpenBao, Dex, built artifacts with `acme-pdf` | SEL `8627cea`, SDK `8ba818b` | **1 057 passed, 0 failed**, 13 skipped; 100 histories conform (129 644 operations) |
| SEL contract mutations (in the suite) | `8627cea` | 122 of 122 caught |
| SEL 200-turn conversation (opt-in), release server | `8627cea` | passed; the history (14 839 operations) conforms; Agent state 10 to 29 KB, session 3 KB, no growth |
| SEL real model (gpt-oss-20b): interop and six scenarios | `8627cea` | six scenarios passed; interop passed on its own run and again, failed once (below); 7 histories conform (19 199 operations) |
| Formal replay (`b43a0f2`) | `08969d0` | 1 200 runs, 101 456 commands, 33 situations each at least 100 times |
| Engine mutants | `08969d0` | all caught |
| `perf-check.sh` | `08969d0` | no regression (minimum p95 3.72, 4.83, 9.14, 5.51 ms at 1/4/16/16×3) |
| Python SDK mypy; SEL mypy | `f7317e6`; `9dc6aed` | no errors in 21 files; no errors in 93 files |

Engine code is unchanged since `08969d0` (`8ba818b` changes docs only); SEL since `9dc6aed` changes docs, a test
harness and test data only. The 13 skips: seven real-model tests (run here apart, above), three scale runs
(opt-in), one local inference (no local model here), the S3 variant of a link test (S3 has no links), and the
200-turn conversation (run apart, above).

**G1–G9.** G1 Formal: F in every commit, the SPM translation test, Formal replay, Engine mutants. G2 expressiveness:
the six SDK examples, Test A, Test B. G3 SEL: the full suite, contract mutations, 200 turns, the real model. G4
package: Test A (host, update, refusal, uninstall, reinstall) and SEL's lock on `entelia.artifacts`. G5 composition:
Test B's two systems from definitions. G6 external interface: Test A's client (K4 only), Test B's client (User API
only). G7 recovery: Workers killed in Test A, Test B and the suites. G8 verification: the oracle on every history
above. G9 documentation: the gaps Test B met, closed (above). Each row above is a run on these commits.

**Found by the gate and fixed.**
- SEL's deployment tests started some Workers on the tests' interpreter with the tests' `PYTHONPATH` replaced,
  so those Workers imported the SDK installed in that interpreter, an older worktree (`entelia-sdkp0`), since
  2026-12-17. SEL deployment results recorded between 2026-12-17 and 2026-12-22 (above in this file) ran those
  Workers on that tree, not on the SDK they name. Fixed in `a80b772`; every SEL result in this section runs them
  on the SDK under test.
- std.session format 5 left the retained histories unreadable (format-4 states, omitted defaults unknown): no
  conversion kept for an unreleased format; recorded anew (`8627cea`).
- The real-model interop test failed once in three runs: the model asked the Workspace for `base64`, got the
  file's bytes right (`UGxhbjogc2hpcCB0aGUgc3RhbmRhcmQgbGlicmFyeQ…`, "Plan: ship the standard library") and decoded
  them itself as "Plan: ship the sandwich library". A model error, read from the archived transcript; the assertion
  is unchanged. The real model is an interoperability check, not a contract check.
- sdk.md's module table lacked `entelia.artifacts` and `entelia.host` (`8ba818b`).

### Not guaranteed for external effects

Unchanged and restated: no exactly-once external execution, no external rollback, no unrestricted live restore.
Where H_NR does not hold a Tool is not fully conformant; its guarantees are the effect ledger's. Unknown effects
stay recorded until the operator or a resolver settles them.

The sections below are the earlier goal's (2026-12-18 to 2026-12-21).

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
