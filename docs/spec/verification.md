# Verification specification

**Status:** approved (Phase 3, 2026-12-07). How Milestone 1 shows that the implementation
realizes `entelia-formal` `v0.1.2` and that the Store, Server and SDK keep their contracts. It
verifies the implementation by tests; it is not a refinement proof (`overview.md` §6).

Labels: **[F]** what is checked comes from the formal specification; **[I]** how it is checked.

## 1. Layers

| Layer | Question | Where |
|---|---|---|
| formal correspondence | does every formal rule have its implementation and its test? | §2 |
| formal runs | do the Lean concrete runs replay exactly? | §3 |
| oracle and differential tests | does the Engine agree with an independent transcription on every reachable history we generate? | §4 |
| property tests | do the formal invariants hold after every transition? | §5 |
| store conformance | does each backend keep the Store contract? | [`store.md`](store.md) §4, [`store-sqlite.md`](store-sqlite.md) §6 |
| concurrency | do concurrent Workers and transitions keep the DEM guarantees? | §6 |
| failure and recovery | do crashes, lost responses and restores keep D7 and D-3? | §7 |
| API and SDK | do responses conform to the API document, and do SDK-built executions match the Engine? | §8 |
| system | do real Worker processes run reference programs end to end? | §9 |

## 2. Formal correspondence

The table below is the correspondence; it is kept by hand and reviewed at each gate. Each test
names the formal item it checks in its name (for example `d6_acquire_requires_executable`,
`test_k3_2_canonical_names`). The Phase 9 gate requires every row to have at least one passing test.

| Formal | Engine | Checked by |
|---|---|---|
| D2 Observe, D-O | §3.1 | unit; property P-2 |
| D3 each step's premise and effect, `LExec_n`, `Closed` | §4 | unit per premise (positive and negative); SDK/Engine agreement |
| D5 realization, read residual, targets, `Upd^ρ` | §5 | oracle comparison; formal runs |
| D6 each transition and premise | §3 | unit per premise; oracle |
| D7 atomic, durable transitions | §3, store | store conformance; crash tests |
| D-2, D-3, D-5 | §3, §8 | property P-3, P-4; concurrency tests |
| D-4 `Rel` for held rights | §5 | property P-5 (via the oracle's `Rel`) |
| D-I, D-T at the DEM | §3.2, §5 | property P-6: no legal commit is rejected, except by a limit of `engine.md` §17 |
| D12, E12.3 Executable, E-X1, E-X2 | §6 | property P-7; unit |
| E4 identities, E5 replay, E6 restore | §3.6, §8 | oracle; property P-1 |
| K2.1 free multisets | §1, §5 | unit; oracle |
| K3.1 allocation names, K3.2 canonical names | §5, SDK §3 | unit; formal runs; property P-8 |
| K4 interfaces, ingress, acknowledgement | §13, API §6 | system tests |
| K5 initial configuration | §12 | unit |
| C9 translation | SDK §4 | SDK unit tests against the translation clauses |

## 3. Formal runs as data

`tests/vectors/runs/*.json`: the Lean concrete runs transcribed as data, replayed by the Engine
(through its Rust API, and through HTTP by a Python Worker driver) and by the oracle.

**Format** ([`tests/vectors/runs/README.md`](../../tests/vectors/runs/README.md)): `source` (repository, commit, file); `messages` (key →
Lean term; a message's bytes are the UTF-8 of its key); `m0` (executors with data; channels with
owners and payloads); `transitions` in run order, each with its Lean names, the request
(`acquire`, `commit`, `release`, `revoke`, `restore`) and `expect`: the acquired view and
`observed_at`, the appended record (index, generation, actor, realized steps), the view after a
commit or `null` when it ends the executor, or a rejection code. Names, endpoints, views and steps
have the shape of [`api.md`](api.md) §2 (realized steps §2.4), except payloads: a vector writes a
payload as `[[key, count], …]`, where the message bytes are the UTF-8 of `key` (listed in
`messages`). A driver converts them to the API form `{msg: base64, count}`.

**Replay rule.** A driver applies the transitions in order. Rights are issued `0, 1, 2, …`
([`engine.md`](engine.md) §2), so a vector's right numbers are the Engine's. Workers are the
decimal strings of the Lean's worker numbers. Every `expect` must match exactly.

| Vector | Source | Instance | Status |
|---|---|---|---|
| `cem-run.json` | `CEM/Run.lean` | CEM (free multisets, `ℓ` unrestricted, names `(x, n, i)`) | transcribed 2026-12-07: 38 transitions (12 acquire, 17 commit, 7 release, 1 revoke, 1 restore); replayed by an independent throwaway checker, all 17 records, views and observation positions agree |
| Core runs A–E, `BootstrapRun` | `Core/Runs/*.lean` | CEM | after the integration gate (Core programs) |

`Execution/Run.lean`, `Distributed/Run.lean` and `Specialized/Run.lean` are runs of other
instances (for example `(ℕ, max, 0)` payloads with `ℓ` = increment), which the Engine does not
implement: it is the CEM instance only (K2). Their scenarios (arrivals kept by a read, a stale
proposal refused, a spawn on a locally reused name, self-targets of `dup` and `xfer`, `term` only
from a closed view at `n = 0`, an empty commit and executability, a restore ending rights) are
re-expressed as CEM scenario tests in `tests/scenarios/`, each naming the Lean step it mirrors.
They are tests written by us, not transcriptions, and are labelled so. Both scenarios
(`execution-run.json`, `distributed-run.json`; the Engine-level part of `Specialized/Run.lean` is
the DEM run) and `cem-run.json` are replayed on the Engine and the oracle in lockstep, with the
logical snapshots compared after every transition.

## 3a. Runs generated by Formal

Formal's generator (`lean/Vectors.lean`) writes CEM runs in the format of §3. Every accepted
command of a run is computed by a transition function proved sound, and every refused one is
proved to be no transition. The Engine is compared with them on everything a run states.

| Part | Content |
|---|---|
| `tests/vectors/formal/sets.json` | the Formal commit, and for each set its seeds, size and SHA-256 |
| `tests/vectors/formal/reference.jsonl.gz` | the reference set: 40 runs, 2 744 commands |
| `sdk/python/tests/formal_replay.py` | the replay, and the count of the situations in a run |
| `sdk/python/tests/test_formal_vectors.py` | the reference set on a real server, with the SDK tests; and 26 wrong expectations, one at a time, each of which the comparison must report |
| `scripts/formal_replay.py` | the qualification: generates both sets from the pinned commit, requires their hashes, and replays at least 100 000 commands, every situation at least 100 times |
| `scripts/engine_mutations.py` | defects planted in a copy of the Engine, one at a time, each of which the reference set must catch |

**Format.** As §3, and: `forget` with `position` (Formal forgets every position up to it, the
Engine every one before `position + 1`); `final`, the whole state at the end, with its rights;
and a refusal as `{"refused": reason}`.

**Names.** The generator gives a new channel the name its commit realizes, so on its runs the
Engine's renaming of local names (`ρ`) changes nothing. Programs choose other names. Every
reference run is therefore replayed a second time with other fresh names in its commits, and half
of the qualification set is; the expected results are the same.

**Refusals.** The reason is the model's failing premise: `stale_right`, `right_held`,
`beyond_journal` (`bad_prefix`) or `forgotten` (`beyond_retention`). After each, the Engine's
snapshot must be what it was.

**Difference.** The Engine's record of a commit without steps names the view it declares
([`engine.md`](engine.md) §3.3), which Formal's does not. The replay requires it there and only
there, and equal to the right's view.

**Limits.** The generator writes at most one spawn in a commit, and no refusal of an illegal step
or of an executor that is not executable. Those are covered by §4 and §5.

## 4. Independent oracle and differential testing

**Oracle** (`crates/entelia-test-oracle`) [I]: a literal transcription of the formal definitions
over its own types, written from the formal text and Lean, not from the Engine:

- state `(M, J, η)`, `Right`, `Issued` as a set; payloads as free multisets;
- `LExec`, `LExec_n`, `Closed` (D3); `Observe` (D2);
- `Arr` and the D5 walk with `ρ` and `α` (the read residual computed as `u + α(p)`, not by
  subtraction), `TermCond`, `Upd^ρ`;
- `Replay`, `Id_J`, `CId_J` (E4, E5); `restore` (E6);
- the forgotten points `F` and `forget` (D13), with the restore refused at a forgotten point and
  `F := F ∩ {f < i}`; the oracle keeps the whole journal (the abstract state), so its `Arr` stays
  literal after a forget, and the Engine, which keeps only the base and the records above the
  horizon (D-R6), is compared with it. The differential driver draws forgets among the
  transitions and requires coverage of forgets between, to the current point and without effect,
  of restores refused as `beyond_retention`, and of outcomes `beyond_retention`; the history
  checker (§8b) replays recorded forgets and the receipt floor;
- `context`, `lastDeclaredContext`, `Executable_EM`, `Executable_DEM` from the journal, recomputed from scratch
  after every transition (no incremental maintenance);
- `Rel` (D4), used by property P-5.

It shares no code with the Engine (it may share only the JSON form of the logical snapshot), and it
is a dev-dependency. Speed is irrelevant; obviousness is the requirement.

**Differential driver.** A generator produces random histories: `M0` with 1–6 executors and 0–6
channels; then 200–2000 transitions drawn from acquire (offered and named), commit (legal, built by
a random walk over the view; illegal, by mutating a legal one; stale, with a wrong `x` or `n`;
empty), release, revoke, lease expiry and restore to a random prefix. The driver applies each
transition to the Engine and to the oracle (with the Engine's chosen `x` and executor) and compares:

- the result: accepted / rejected, and the error code (the oracle classifies rejections the same
  way);
- the full logical snapshot ([`engine.md`](engine.md) §14) after every transition.

Runs per backend: SQLite in memory and on file. A failing history is shrunk (proptest) and saved
under `tests/regressions/`.

**Coverage requirement** (checked by the driver's counters): every local step kind in accepted
commits, every rejection premise, reads with non-zero arrivals, `dup`/`xfer` with a hidden dual
owned by the actor, non-canonical local names including names of hidden channels, `term` at
`n = 0` from a closed view, empty commits that leave the executor executable and not, restores to
`0`, to `|J|` and between; a local name reused within one execution (its channel closed or
transferred away, then the name allocated again) with later writes and reads on it; reads on
channels allocated earlier in the same execution; self-targeted `dup` and `xfer` with `q̄ ∈ O`;
touched executors with a declared context — written toward, given an endpoint by `dup` or `xfer` —
including the change-back case `V0 → V1 → V0` of E-X2 (in the CEM others only add to a context, so
the way back to `V0` is a restore that keeps the empty record and drops the touch; the counter
requires the rise to come from another executor's commit in the same generation).

The driver also releases with a wrong worker and a wrong right (`stale_right`), commits at exactly
a lease's end (refused, the right expired without a reaper pass), sends again every applied
`(x, n)` across restores (refused; its outcome `applied` while its record is retained, `rolled_back`
after: P-4), checks P-7 directly (an executor leaves `Executable` only by its own empty commit,
its end or a restore, and enters it only with a record or a restore), and checks that a transition
sends at most one notice (one per expired right), on every backend including the one that runs
transaction functions twice. [Review of increment 7.]

Runs are reproducible: 12 histories per backend from a fixed seed by default, so the coverage
counters are stable in CI; `ENTELIA_DIFF_CASES`, `ENTELIA_DIFF_LEN` and `ENTELIA_DIFF_SEED` widen or
vary the run. The properties of §5 are checked inside the same histories. P-10's ordering part for
`fair` is checked by the scheduler tests (§6a), since the differential runs use `fifo`, where an
offered acquire answers none only when `Executable_DEM` is empty. [Clarified in implementation,
increment 7.]

The differential suite also runs once through a Store wrapper that runs every transaction
function twice and keeps only the second run (Store guarantee 4), since SQLite runs it exactly
once and would never exercise the Engine's retry safety.

## 5. Property tests

Checked after every transition of the generated histories, on the Engine alone:

| ID | Property | Formal |
|---|---|---|
| P-1 | the materialized state equals `Replay(M0, J)`; `decl` and `executable` equal their journal definitions (`verify`) | E5, E-D1, E12.3 |
| P-2 | Foundation validity: every endpoint of a live channel owned by exactly one live executor | Valid, E-S |
| P-3 | a right identity is held by at most one executor; once ended, never held again | D-2 |
| P-4 | `(x, n)` is applied at most once, across restores (receipt uniqueness and journal) | D-3 |
| P-5 | every held right satisfies `Rel(Λ, j, k, cre)` and `j ≤ |J|` (checked with the oracle's `Rel`) | D-4 |
| P-6 | every proposal the generator built as `LExec_n` under a held right was applied (its counts stay far below the limit; refusals by a limit are tested apart, audit C2) | D-T at the DEM |
| P-7 | `executable` changes only as E-X1/E-X2 allow | E-X1, E-X2 |
| P-8 | allocation names are `(x, n, i)` and never repeat; identities never repeat | K3.1, G3 |
| P-9 | message accounting: for each channel end, written = read + current payload over the retained journal | G5 |
| P-10 | the offer policy offers only members of `Executable_DEM`; under `fair`, while acquires continue, among acquires made while an executor `X` is listed (`not_before` passed) and eligible (if exposed), no executor that became offerable after `X` is acquired before `X`; a restore keeps this order ([`engine.md`](engine.md) §3.6) | E12.5 selection; opportunity fairness as a property of the policy |

## 6. Concurrency tests

- **A concurrent workload, one Engine** (`sdk/python/tests/test_concurrent.py`, through the server
  and the recorder). Four Worker threads and an administrator run at once with no coordination,
  over three seeds. Between them they use every transition that creates, changes or ends a right.
  The Workers do:
  - named and offered acquires, with a 1 s lease, a 60 s lease or none;
  - commits computed from the view: empty, computation only, or every incoming message read and a
    message written on every owned endpoint;
  - deliberately stale commits;
  - heartbeats;
  - outliving 1 s leases, after which the next commit must be refused (§3.2 of `engine.md`);
  - releases, and abandoning short-leased rights.

  The administrator revokes, and restores to recent prefixes. Program steps that move ownership
  (spawn, dup, xfer, close, term) and the External API are not part of this workload; the Core
  scenarios cover them.

  Each caller checks what it can know. Only `stale_right` is tolerated, so a legal commit refused as
  illegal fails the test. The whole history is checked (§8b): some order respecting real time must
  exist under which the oracle gives every recorded answer, the final snapshot included. A lease
  expiry is inferred only where the right is leased and its lease may have ended.

  D-T is therefore checked strictly for 60 s and unleased rights: their refusal needs an observed
  revoke or restore. For a 1 s right it is checked only within its first second.

  A faulty server build whose restore keeps the rights failed the check in 2 of 3 seeds. The Rust
  differential suites are sequential: they compare every transition's result and snapshot in
  lockstep with the oracle. The only threaded Rust Engine test is the fairness-at-scale test of
  the schedulers.
- **Races on one executor** (`sdk/python/tests/test_races.py`, through the server and the
  recorder). Simultaneous named acquires: exactly one succeeds; simultaneous offered acquires: one
  right per executable executor. Commit vs revoke, commit vs lease expiry, commit vs restore: either
  the commit is applied and then the right ends (a restore then rolls it back), or it is refused;
  never both, never partial; the journal and the commit's outcome agree. Each race repeats until
  both of its outcomes have been seen, and the whole history is checked (§8b), which also judges
  each order the server chose.
- **Store contention.** The store conformance tests SC-6 and SC-7 under the Engine's transaction
  mix.

## 6a. Policy independence and the default policies

- **Scheduler:** the tests of [`scheduler.md`](scheduler.md) §6 — the differential and property
  suites run with `fair` and with the test schedulers `random` and `adversarial`; legality, results
  and every safety property hold with each; logical snapshots are equal for the same named
  transitions whatever the policy; `fair` is tested separately for order, starvation, retry bound
  and idle offering, and compared with its rule in random histories (`tests/eligibility.rs`).
- **Recorded behaviour** (`entelia-store-sqlite/tests/baseline.rs`): deterministic command
  sequences with a fixed clock, compared step by step with a record of their answers, refusals,
  notices and rows; the policy's own metadata are recorded apart, so a change of the scheduling
  representation shows there and nowhere else.
- **Other policies are parameters** (leases, checkpoint interval, limits): the property suite runs
  with extreme values (lease 1 s and 10 min; checkpoints every record and never) and nothing but
  timing changes.
- **Notifications:** every system test passes with a Notifier that drops all notices (slower, never
  stuck).

## 7. Failure and recovery tests

| Test | Checks |
|---|---|
| Worker killed mid-activation | lease expiry revokes; another Worker continues from the committed state; executable kept (E-X2) |
| Zombie commit | a Worker whose lease expired commits: refused (D-2), even after another Worker acquired |
| Lost commit response | response dropped by a proxy after the Engine applied it; `outcome` says `applied`; a resubmission is refused; no double effect (D-3) |
| Lost request | request dropped before the Engine; `outcome` says `not_applied, possible: true`; resubmission applied once |
| Engine killed | `SIGKILL` inside and after every write transaction, at every `write` and `sync`, and at random points (SQ-1); the store is the oracle's state after the acknowledged transitions, the last unacknowledged one applied or not (full snapshot, rights and leases); none partial; `verify` passes |
| Restore during activations | all rights end; later commits refused; `outcome` of commits after the prefix is `rolled_back`; inputs taken by them `rolled_back` |
| Restart with held rights | rights present after restart; expired leases revoked by the first reaper pass |
| Indeterminate commit | a Store wrapper reports `Indeterminate` after committing, or before: the Engine returns `outcome_unknown` and does not retry; `outcome` gives the truth either way |
| Right-id exhaustion | a store whose `next_right` is at the bound: acquire fails with `rights_exhausted`, issues nothing, changes nothing |
| Unleased rights at start | with `unleased_on_start = "revoke"` they are revoked (a D6 revoke each); with `"keep"` they stay held |

## 7a. Required scenarios

Each is a named test in at least one of the layers above; the Phase 8 gate requires all of them.

| Scenario | Tests |
|---|---|
| two Workers acquire the same executor at once | §6 races (named and offered) |
| messages or endpoints arrive while a Worker computes | differential coverage (non-zero arrivals, hidden endpoints); system test with a writer during a slow program |
| commit and revoke race; commit and lease expiry race | §6 races |
| the reply to a successful commit is lost | §7 lost commit response |
| the Engine is killed during a commit | §7 Engine killed; SQ-1, SQ-2 |
| restore and commit race | §6 races; §7 restore during activations |
| a Worker of an earlier activation or generation commits late | §7 zombie commit; restore tests |
| a Store transaction's result is indeterminate | §7 indeterminate commit; read by another instance or process, the failing one unable to decide or killed (`instances.rs`) |
| a forget is killed or faulted, or its base is corrupt | crash workload with forgets (SQ-1); `a_forget_under_each_fault` (SQ-2); `forget.rs` corrupt bases and checkpoints |
| every store write path is killed, or meets a full disk or a failed write | `operations.rs` (SQ-6); the server on a full disk (`entelia-server/tests/faults.rs`) |
| a group commit holding several commits in one batch is killed, or meets a full disk or a failed write or sync | `group_crash.rs` (SQ-8): all or nothing, answers alike and agreeing with `outcome`; a mutant that commits one member apart is caught |
| the store is damaged at rest | `corruption.rs` (SQ-7); a server reading a damaged record, meta, receipt, input or output row stops (`faults.rs`) |
| the WAL is damaged or cut at open | `wal.rs` (SQ-7): opened at a commit or refused, never a state no commit made |
| power is lost, unsynced writes with it | `power_loss.rs` (SQ-9): at each `sync`, every acknowledged operation kept and the store verifying |
| a row that decides access is damaged, missing, or an older one put back | `access.rs` (SQ-10): never an access; every read `Corrupt`, the server stops, the store no longer opens |
| a version-7 store is opened | `upgrade_8.rs`: rows unchanged, digests as written by this build; a damaged chunk refuses it, unchanged |
| a segment is collected while an older read names it | `forget.rs`, across two instances; archive, collection, backup and Engine replacement under load (`engines.rs`) |
| notifications are lost | §6a notifications |

## 8. API and SDK tests

- Every server response in every test is validated against `api/openapi.yaml` (status, schema).
- The history of a test's server, every request and answer, is checked against the oracle when the
  test ends (§8b).
- Python: `check` and `Execution` agree with the Engine on generated executions (accepted vs
  rejected and premise); the C9 translation produces the steps of C9.3 for sample programs;
  encoding vectors (`tests/vectors/encoding/`); the formal runs replayed by Python Workers over HTTP.
- An interoperability test drives the Engine with a minimal Worker written against the API document
  only (raw HTTP and JSON, no SDK), running the counter and ping-pong programs, a Standard Program
  translated by hand as C9.3 (`sdk.md` §4.6) whose runs include at least one commit with two intake
  fragments — a channel `[read, comp]` and an external `[comp]` listed in `inputs` — followed by a
  transition fragment that writes and the final `comp`, an event declined and taken in by a later
  commit, and a rest; and the leaf service
  witness of [`core-realization.md`](core-realization.md), alternately with SDK Workers on the
  same executors (scenario 11). Each Worker continues from the state the other committed.

### 8a. The Standard Program Model (Core C9)

Run against a real server, with the SDK's checks on, and each case also through the oracle. For
each item, what is checked and what it corresponds to (`sdk.md` §4.5):

*Through the oracle:* every server of these tests runs behind the recorder, and its history is
checked when the test ends (§8b).

| C9 | Test |
|---|---|
| translation (C9.3) | for sample programs, the steps of each commit equal C9.3's: intake fragments `[read, comp]` / `[comp]`, then `ô`, then the final `comp`, none after `term`; `admit` and `handle` receive the same pre-event view (a program that records the views it was given); the final state is `t.state` even when it is falsy (`0`, `""`, `[]`, `None`), and `x_k` when no transition is taken; `None` and nested `None` are states and inputs (generated codec values); the checks run on the state as written, and one commit taking `k` events writes what `k` commits write from the decoded committed states (generated key orders); a callable state is a state, `StateAfter` a function; a NaN input is taken by its id |
| typed input | an external input whose body `decode_input` rejects is never offered and stays pending, and the Worker does not spin on it: activations that commit nothing release with the idle hint, so the executor is acquired a bounded number of times; one it accepts reaches `handle` decoded; a schedule cannot change its value; a rest while one is pending is refused (K4) |
| P-1 | the data after every commit is exactly one typed state of `τ`; `decode(encode(x)) == x` on every written state; commits are legal (`check` agrees with the Engine); a program whose `encode` is not injective is refused locally |
| several handlers | one commit takes in several events (channel and external, mixed); each handler sees the view after the previous reads; a batch event (a payload of several occurrences in one read) by a custom schedule |
| handler-only commit | intake only, no transition: one record with reads and `comp`s, `x' = x_k` |
| transition-only commit | no event admitted, a transition taken (also one that keeps the state): a step, not a rest |
| neither | no event admitted, no transition: rest if `Rest(Λ0, x0)`, else nothing is committed and the right is released; `prefer_rest` makes the rest win over a possible step |
| P-2 graph | a program without graphs is not checked (and claims nothing); a program with `Rh` and `Rt`; every committed expansion follows them (checked by decoding the journal's comps); a program whose handler or transition leaves the graph is refused locally and nothing is committed, also when it changes the state it was given in place; with a projection, the π-image of the expansion is a base run up to stuttering |
| P-3 deferred admission | an event `admit` declines stays in `h(p)` and is taken by a later commit; it is never lost across Worker kill and restore to a prefix before it was read |
| P-3 deferred work | an admitted event kept in `D` by its handler and acted on by a later transition, across a Worker kill between the two commits |
| P-4 | a state-preserving handler leaves `control` unchanged; a handler that changes `control` outside `Rh` is refused |
| P-5 atomic intake | a Worker killed after a read's handler ran and before commit: the occurrence is still in `h(p)` and the state unchanged; after commit, the read and the handler's state change are one record; an external input is marked taken by exactly that record, and rolled back with it by a restore |
| P-6 invariants | an invariant checked on every state of the expansion; a violating edge is refused locally; across restores every committed state satisfies it |
| typed spawn | `spawn_typed` emits exactly `comp(d + v); spawn(v, …)` and copies a typed initial state; a raw spawn of a non-typed payload, of a non-initial state of a hosted type, or of an undecodable one is refused locally; the child's first activation decodes an initial state of its type |
| P-7 Worker replacement | a program's executors moved between Workers at random (kill, restart) continue from the committed state; no program state is kept in a Worker |
| P-7 restore | after a restore, each executor's decoded state is the state its last kept record wrote (or its initial state), and the program continues from it |
| schedule | a custom schedule (reverse order, external first, batches) changes the order of intake, never the meaning: each run's expansion still satisfies P-2, P-6 |

### 8b. The recorded history and its check

**What is observed.** The tests' clients reach the server through the *recorder*
(`sdk/python/tests/recorder.py`), an HTTP proxy in a process of its own that no test kills. It
logs each request before forwarding it, reads the server's whole answer even when the client has
gone (a Worker killed in mid-request loses nothing), and logs the answer with its time. A request
that could not reach the server is logged `not_sent`; one whose answer was cut off, `lost`. Around
a server outage the tests post marks: `hold` (the recorder stops listening, so a client is refused
exactly as by a stopped server), `down` once the server has stopped, `up` once it answers again.
Before checking, the test takes a final snapshot through the recorder, and asks the server
directly for the outcome of each commit whose answer was lost.

A journal over the snapshot's limit (api.md §5: 64 MiB) is read in parts, all through the recorder
and all checked: first every kept record, by pages of `/v1/admin/journal`; then a `forget` of
exactly the records read, in the generation they were read in; then the snapshot, whole, with
everything else (executors, channels, rights, `issued`, `executable`, the horizon and any record
committed meanwhile). What the forget deletes is used before it: the store is verified, and the
outcomes are asked. If a part cannot be read, if the journal is restored meanwhile, or if the
`oracle-check` used did not check the pages, the history is *not checked* and the test fails.

**What is checked.** `oracle-check` (a binary of `entelia-test-oracle`, `src/check.rs`) asks
whether the history is *linearizable* with the oracle as its sequential specification: is there one
order of the operations, each placed between its request and its answer, in which the oracle
accepts every operation and gives every recorded answer? The answers compared are the issued right,
its view and observation point, each commit's record, generation and view, the refusal codes,
release, revoke and restore effects, a heartbeat's ended rights, rights listings, journal pages
(position and every record, or the horizon of a refusal), commit outcomes and the final snapshot.
Each restart of the server is an operation between its `down` and `up` marks (with the configured
treatment of unleased rights).

Three kinds of fact are kept apart:

- *observed*: what the recorder logged and the outcomes the server gave;
- *inferred*: events no answer shows but the history admits, reported with the verdict: a lease
  expiry, placed only on a leased right and only where its lease can have ended (the `lease_ms` the
  request asked for, from when the acquire or last heartbeat was sent; a heartbeat leaves an
  unleased right unleased; no later than the answer that needs it); the effect,
  or not, of a request whose answer is lost or still pending (an acquire tried both ways and on
  every executable executor if none was named; a commit settled by its outcome when no other
  request carried the same `(x, n)`, else tried both ways);
- *computed*: what the oracle gives for the chosen order.

A lease end the server states must lie within the request's window plus the `lease_ms` asked for;
the check takes the earliest end from the request, never from the server's answer.

No end of a right is invented: a `stale_right` refusal needs a release, revoke, restore or
admissible expiry before it.

**Verdicts.** *pass*: an order exists (the inferences are listed); *fail*: none exists (the longest
accepted prefix and the first operation that does not fit are reported); *inconclusive*: the
evidence is incomplete (an unreadable log, no final snapshot) or the search ran out of budget or
time. A test fails on anything but a pass.

**What is not checked.** Operations the oracle does not model are logged but not checked (and left
out of the search, which changes no verdict): an acquire answered "none" (offering is the
Scheduler's liveness, not a safety property), the admin listings of executors and
channels, the pending inputs and outputs of the External API, and the External API itself. A
lease's exact end and a release's exact moment are known only within their windows. A pass shows
the recorded history conforms; it does not show that every reachable history does (§4 and §6 cover
breadth).

**Limits of the check (scope freeze, Milestone 1).** The check covers the operations listed above
and no others. In particular:
- A commit refused as `limit_exceeded` changes no state and is left out like an unmodelled
  operation. The limit is checked by its own Engine and HTTP tests, not here.
- The oracle's counts are `u64`, and the generators stay far below `2^64` (audit C2, deferred).
- Combinations of API calls and physical failures beyond those the tests produce (Worker and
  server kills, lost answers, outages, restores under load) are not modelled.
Extending the check beyond these limits is deferred. A defect in it is fixed only where it would
make a required check wrong.

**The check's own validation.** `crates/entelia-test-oracle/tests/check.rs` gives conforming
histories (passes, including overlapping and reordered ones) and non-conforming ones: a second
right while one is held, an expiry before the lease can end, a commit after its release, a
`stale_right` with no cause, a release that keeps the right, a wrong observation point; a lost
commit settled or tried both ways; an exhausted budget (inconclusive); journal pages with a record,
its place or the position altered. `sdk/python/tests/test_long_history.py` checks a real history
over the snapshot's limit, and rejects it with one record, right, channel or other part of the final
state altered. Against the real server and
SDK, four faulty builds of the server were each detected through the recorder: a release that
does nothing, a second right issued while one is held, a spurious `stale_right`, and an
observation point off by one (this one passes every test assertion and is caught by the check
alone).

## 9. System tests

`tests/system/`: one server, several Python Worker processes running the reference Workers
(`architecture.md` §2.6); killed Workers, a killed and restarted server, a restore; external inputs
and outputs through the External API. Each test ends with `verify` and the history check of §8b.

## 9a. Core semantic realization

The scenarios of `milestone-1.md` Phase 8, run with the semantic witnesses on the real Engine,
SQLite Store, HTTP API and SDK. Two checks per scenario, both required: the oracle on logical state
and history (the Engine's correctness), and assertions on program-level and composition properties
(the witnesses' conformance to Core) — the first does not imply the second. Scenarios, assertions
and the traceability matrix to Core C3–C7 and C9 are in [`core-realization.md`](core-realization.md).

## 10. What is not claimed

No liveness beyond the offer policy's properties, no exactly-once external effects (K4), no
verification of the Rust code against the Lean beyond these tests, no performance claim before
Phase 5 measurements.

Performance is checked, not claimed: `scripts/perf-check.sh` (store-sqlite.md §8, gate G1 E-08)
runs the four Engine configurations five times each and fails on a median rate below its minimum
or a median p95 latency more than 20 % above the committed baseline. It runs by hand on a quiet
machine, not in `cargo test`, and its figures hold for the machine they were measured on.
