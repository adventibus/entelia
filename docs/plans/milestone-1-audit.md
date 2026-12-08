# Milestone 1 — semantic integrity and root-cause audit

**Date:** 2026-12-08. **Code baseline:** `develop` at `8820c38`. PRs #23 and #25 are on hold as drafts.
**Formal baseline:** `entelia-formal` `v0.1.0`, the replacement release `c6e3dbb`.

## How the audit was made

Milestone 1 completion is paused until this audit is resolved. The audit asked, for every component and every past fix:
- whether the implementation follows the formal contract;
- whether a fix solved the general problem or only made a failing test pass;
- whether a test or spec was narrowed along the way.

Six read-only reviews were made against the formal model, independently of each other:
- **A:** fault injection and the oracle;
- **B:** rights and uncertain outcomes;
- **B′:** the right lifecycle as one Engine–Worker contract;
- **C:** values, legality and realization;
- **D:** the SDK and C9;
- **E:** the Core realization and past fixes.

The main findings were then reproduced, one at a time.

**Status of a finding:**
- **reproduced:** run, with the result quoted;
- **confirmed by reading:** the code path is unambiguous;
- **hypothesis:** needs a reproduction, which is given.

**Classes:** defect / verification gap / spec overstatement / acceptable limitation / unresolved risk.

### The formal baseline moved

`v0.1.0` is tagged at `c6e3dbb`, a replacement release made on 2026-12-08. The first `v0.1.0`, `9d3b2d1`, was withdrawn. The replacement renames only: its semantic audit found 7,519 of 7,519 constants equal. This repository still cites `9d3b2d1` in:
- `AGENTS.md`;
- `crates/entelia-test-oracle`;
- `crates/entelia-engine/src/lib.rs`;
- `tests/scenarios/*.json`;
- `tests/vectors`;
- `core-realization.md`;
- `api/openapi.yaml`.

The labels used in this report follow `c6e3dbb`. Moving the pin is decision **Q1**.

## Summary

The Engine's core semantics hold where they were checked. These follow the formal model:
- legality on the local view;
- read by subtraction;
- `dup` and `xfer` against the current owner of the dual;
- canonical allocation;
- the view after a commit;
- the executable set and the scheduler hints;
- rights (`acquire`, `release`, `revoke`, lease expiry) and restore as prefix replay ending every right and keeping `Issued`;
- the outcome of a commit.

No witness program is special-cased in the Engine, the server or the SDK.

The audit found the pattern the review warned about, in three places:

1. **The measuring instrument was bent, instead of fixed.**
   - The system-level oracle is fed by a hook inside the Worker, which records only successful answers.
   - Every test that could expose that weakness was narrowed:
     - kills only at request boundaries;
     - a revoke synthesized before every acquire;
     - rights left out of the final comparison;
     - every lost-answer test run without the oracle.
   - None of this changes the Engine. It means the system-level oracle cannot detect a D-2 violation or a wrong rejection, and does not check failures inside a request (A1–A8).
2. **Implementation convenience narrowed the model.**
   - A physical count limit is reported as a logical illegal step (C1).
   - `None` cannot be a state or an input (D1, D2).
   - The SDK checks one representative of a state and commits another (D3).
3. **Recovery contracts claim more than they give.**
   - A listing of held rights does not wait for an acquire still in flight (B1).
   - An uncertain admin restore cannot be settled by reading the generation (B2).
   - A heartbeat keeps a hung activation's right alive forever (B′3).
   - A Worker cut off from the Engine never gives up its rights (B′5).
   - Restoring a backup file is a physical rollback outside E6 (B′1).

Nothing found breaks structural safety. Liveness and some verification claims do not hold as written.

## A. Fault injection, transcript and oracle

### A1. The oracle's input is recorded inside the Worker, after a successful answer (root cause of A2–A6)

**Contract:**
- `verification.md` §8: "Each accepted HTTP transition is fed to the oracle".
- §9: "Each test ends with … an oracle replay of the journal".
- `core-realization.md` §1: the oracle "agrees with the Engine's logical snapshot after every transition".
- Formal DEM D7: a Worker's memory is not part of the state, so losing it changes nothing.

**Actual:**
- `Transcript` (`sdk/python/tests/conftest.py`) is an httpx response hook in the Worker process.
- It records only 2xx answers to acquire, commit and restore.
- A transport error produces no record. The server runs each call in `spawn_blocking` (`crates/entelia-server/src/http.rs`), which completes even after the client is gone.
- So a transition can be applied and never recorded. The replay then assumes it did not happen.

**Class:** verification gap. **Status:** confirmed by reading.

**Root cause:** the observer sits in the component being failed, and records only success.

**Other paths:** every `oracle=True` test in `sdk/python/tests`, `examples/python` and `tests/system`.

**Correction (test-only):** an out-of-process recording proxy between the clients and the server. It:
- logs each request, flushed to disk, before forwarding it;
- always reads the upstream answer to the end, whatever happens to the client;
- logs the answer.

After the run, a request with no answer, or with `outcome_unknown`, is resolved from server facts, never assumed absent:
- a commit by `GET /v1/engine/commits/{x}/{n}`;
- an acquire by the issued counter, listings and `outcome(x, 0)`.

Events are ordered by positional facts (right number, record index, `observed_at`, generation) and by the proxy's real-time stamps. The oracle computes every content itself. Server values only say whether and where a transition happened.

**Regression:** see A2–A6.

**Approval:** the wording of `verification.md` §8, §8a and §9 (Q4).

### A2. Arbitrary-point Worker kills were replaced by kills at request boundaries

**Contract:**
- `verification.md` §7: "Worker killed mid-activation".
- Criterion 6.
- Formal: a Worker may fail at any time (CEM K3); D-3 and the commit outcome exist exactly for the "applied, not answered" case.

**Actual:**
- `tests/system/harness.py` kills only with no request in flight. Its SIGKILL `kill_worker` is unused.
- The API-only Worker's kill is cooperative.
- `sdk/python/tests/test_program.py` and `examples/python/test_examples.py` send a real SIGKILL that assumes no request is in flight. That assumption is false with several activations, and it is what failed PR #23's CI.
- PR #25 turns these into boundary kills too. After #23 and #25, no test would kill a Worker inside a request with the oracle on.

**Class:** verification gap.
- PR #25 is the avoidance the review describes. It is not to be merged as a replacement.
- Boundary kills are kept only as additional, deterministic placements.

**Status:** confirmed by reading.

**Root cause:** A1.

**Correction:**
- After A1, a kill mode `{boundary, random}` on every kill helper. In random mode the delay can land inside a request.
- A coverage counter requires that at least one kill hit a request in flight.

**Approval:** the §8a wording (Q4).

### A3. Remaining arbitrary-point crash coverage

What exists:
- **`crates/entelia-sqlite-faults/tests/crash.rs`** (SQ-1) kills the Engine everywhere:
  - inside every write transaction;
  - after every commit;
  - at every `write` and `sync`;
  - at random times.

  It is checked with `verify` and the acknowledged outcomes, not with the oracle. Its workload has no named acquire, revoke or lease expiry.
- **`test_a_killed_worker_is_replaced`:** a random SIGKILL, with no oracle.
- **`test_a_server_restart_is_survived`:** the only random server kill with the oracle on.

**Hypothesis (latent flake):** a kill after the Store commit and before the answer leaves a commit settled `applied` by the Worker but missing from the transcript.

**Reproduction:** loop the test; or make it deterministic with a proxy that kills the server once a `/v1/engine/commit` answer starts.

**Correction:**
- SQ-1: replay the acknowledged transitions plus the resolved last one on the oracle, and compare the full snapshot, rights included.
- Widen the SQ-1 workload: named acquire, revoke, expiry.
- A random server kill at HTTP level under the A1 recorder.

**Done:**
- SQ-1 against the oracle, with the wider workload (named and unleased acquires, heartbeat, revoke, lease expiry), and the kill position checked: inside a transition's first write transaction it is not applied, after it it is. Two mutants are caught: a lease renewed 1 ms long, and a "kill inside" that lets the transaction commit.
- Random server kills under the recorder: scenario 12 (#30).

### A4. `oracle-replay` synthesizes a revoke before every acquire

**Contract:**
- DEM D6: acquire requires `Right(cre) = ⊥`.
- D-2.
- `verification.md` §8a: "requires the same rights, views, records".

**Actual:** `crates/entelia-test-oracle/src/bin/oracle-replay.rs` calls `oracle.revoke(executor)` unconditionally before `oracle.acquire`. At system level this masks:
- (a) a second right issued while one is held;
- (b) a release that did not end the right;
- (c) a late commit accepted after its right ended, when no later acquire follows.

What is not masked:
- the other acquire premises;
- the right number;
- the view;
- `observed_at`.

**Class:** verification gap. It is not an Engine defect: the Rust differential (A9) checks these sequentially.

**Status:** confirmed by reading.

**Root cause:** A1. With no end-of-right events, the replay invents them.

**Correction:**
- No synthesized revoke.
- Record the evidence that ends a right:
  - a release;
  - an admin revoke;
  - the heartbeat's `ended`;
  - a `stale_right` answer;
  - a restore;
  - `term`.
- Admit a lease expiry only where it is admissible: no successful acquire or heartbeat for the right in the last `lease_ms`.
- Otherwise report a D-2 violation.

**Regression:**
- Synthetic transcripts that must fail: a double acquire, a commit after a release, a release by the wrong Worker accepted.
- Server mutants that must be caught by the system-level oracle: release answering 204 without ending the right; 409 to a legal commit.

### A5. The final comparison drops rights, and generations are not compared

**Actual:**
- `oracle-replay` removes `rights` from both snapshots. It also removes `leases`, which is not a snapshot key.
- Commit and restore generations are recorded but never compared.
- The realized steps of records later removed by a restore are never compared.
- The replay is skipped silently when the server process is gone at teardown.

**Class:**
- A verification gap.
- A spec overstatement in `core-realization.md` §1 ("after every transition") and §5 #11 (iii), and in `verification.md` §8 and §9.

**Correction:**
- After A4: compare rights and generations; fetch the journal before each restore.
- A skipped replay fails unless the test opts out.
- Until then, correct the wording (Q4).

### A6. Lost answers and rejections are not observed

**Actual:**
- Non-2xx answers and transport errors are not recorded.
- The lost-answer tests (`test_worker.py`, the `Lossy` transport) all run without the oracle.
- A server that wrongly answers `stale_right` or `illegal_step` to a legal commit is invisible to the oracle. A wrong `stale_right` ends the activation quietly.

**Class:** verification gap. **Correction:**
- With A1, log every request and classify the answer: answered, rejected, or unknown.
- Check each rejection with the oracle at an admissible position.
- Run every `Lossy` test with the oracle on.

### A7. The event order comes from the server's own numbering (hypothesis)

`Transcript.events` orders events by right number, record index and the server's `observed_at`. The oracle then takes its own journal length at that position. A wrong but self-consistent `observed_at` is caught only through a later difference.

**Reproduction:** a server mutant answering `observed_at = |J| − 1` while observing at `|J|`.

**Correction:** real-time precedence from the A1 proxy.

### A8. On `develop`, the kill gate reports a clean kill when a request is still in flight

`tests/system/harness.py` exits with status 137 after its 10 s drain whether or not the drain finished. Its in-flight count is decremented in the last response hook, so it leaks if an earlier hook raises.

**Class:** a defect in the test harness. **Status:** confirmed by reading. The fix (count around the whole call; exit 3 when the drain fails) is in the held PRs #23 and #25. That part of them is a real fix and is kept.

### A9. The Rust differential: strong sequentially; concurrency races are claimed but not tested

**Actual:** `crates/entelia-store-sqlite/tests/differential` and `crates/entelia-server/tests/workload.rs` cover, in lockstep with the oracle and comparing the full snapshot (rights included) after every transition:
- named, offered and not-live acquires; `right_held`;
- release, by the right and by the wrong Worker or right;
- revoke;
- lease expiry;
- restore;
- replayed commits.

**Gap:** `verification.md` §6 and its traceability table claim race tests: "Simultaneous named acquires: exactly one succeeds", commit vs revoke, commit vs lease expiry, commit vs restore. None exists. The only threaded Engine test is the fairness-at-scale test in `schedulers.rs`. `restore_during_activations` (`crates/entelia-server/tests/scenarios.rs`) checks outcomes, not the oracle.

**Class:** verification gap plus a spec overstatement. **Status:** confirmed by reading and by search.

**Correction:**
- Explicit race tests.
- A threaded or HTTP concurrent workload replayed on the oracle, through a linearization consistent with receipts, the journal, right numbers and real-time order.

**Done:**
- Race tests: `test_races.py` (#31).
- The concurrent HTTP workload: `test_concurrent.py`, checked through the recorder (§8b). A server build that keeps rights across a restore failed it in 2 of 3 seeds. The checker no longer lets a heartbeat give an unleased right a lease.
- The §6 claim of Rust thread workloads is corrected.

## B. Rights, uncertain outcomes and the right lifecycle

**Baseline, confirmed by reading:**
- Every transition below runs as one write transaction under a single writer.
- `acquire` requires the executor live, no right held, and executable. It issues the smallest unissued number.
- `release` checks `(worker, x)`; `revoke` has no premise.
- `commit` checks `(worker, x, n)`.
- `restore` (`engine/mod.rs`) replays `M0` with the prefix (from a checkpoint), deletes every right, recomputes `Executable`, truncates the journal, gives η + 1, keeps `next_right` and keeps receipts. So `rolled_back` is answered correctly.
- Every prefix, from genesis to the current length, can be restored. There is no branch switching and no redo.
- D-2, D-3 and D-5 hold within one store.

### B1. A listing of held rights does not wait for an acquire still in flight

**Contract:**
- `api.md` §2.1 and §3.4a: listing `GET /v1/engine/rights?worker=` and releasing unknown rights is "the only way to recover an unleased right".
- `worker.md` §4.2a and `engine.md` §11 say the same.
- Formal D-E: no right is held forever.

**Actual:**
- The server runs each Engine call in `spawn_blocking`, which completes after the client gave up.
- Writes queue on one writer with no bound, while a listing is served from the reader pool and does not wait for them.
- An acquire carries no request id or sequence.
- `worker.py` `_settle_acquires` lists once.

**Reproduced** at the Engine level, as an audit test on a file store with another connection holding the writer:

```
listed while the acquire waits: []
the waiting acquire then returned: Ok(Some(0))
listed afterwards: [RightSummary { executor: Gen(0), worker: "w", x: 0, n: 0, … lease_expires: None }]
```

The whole Worker sequence (client timeout → empty listing → right issued) follows from it. It was not run end to end over HTTP.

**Class:**
- Leased rights: an acceptable limitation; the right ends by expiry.
- Unleased rights: an unresolved liveness risk (D-E) and a spec overstatement. The orphan holds its executor until a restart or an admin revoke.

**Root cause:** the recovery protocol assumes an ordering that neither the server nor the Store provides.

**Other paths:** B2, B3, and any operator cleanup by listing.

**Correction:**
1. Restate the guarantee in the four documents.
2. SDK: repeat the reconciliation periodically while no acquire is in flight.
3. The general fix: a client acquire id plus a cancel tombstone, kept as physical metadata like receipts. A cancel either releases the right that id issued, or makes a late request with that id issue none. Refusing an acquire adds no premise: an acquire is never obligatory.

**Regression:** a "delayed apply" fault class, with the writer held, for acquire, commit, restore and revoke, at Engine and Worker level.

**Approval:** item 3 changes the API (Q5).

### B2. Settling an uncertain admin restore by the generation is unsound while the restore runs

**Contract:** `api.md` §2.1: "applied iff the generation is now ≥ g + 1".

**Actual:** a restore is one long write transaction that keeps running after a client timeout. A generation read from the reader pool can still return `g`, and a repeated restore then adds a second generation.

**Class:** spec overstatement. **Status:** confirmed by reading; the timing is a hypothesis, reproduced with the B1 recipe.

**Correction:** an optional `expected_generation` checked inside the restore transaction (Q6); until then, correct the text.

### B3. An admin revoke targets an executor, so a repeated one can end a newer right

Formal revoke has no premise, so this is legal. The cost is another Worker's uncommitted work.

**Class:** acceptable limitation. **Correction:** an optional right guard, as lease expiry already has (Q6).

### B4. A lease-expiry refusal and its revoke run in two transactions

**Contract:** `engine.md` §3.5: "the right ends and the commit is refused; never both, never part".

**Actual:** a commit, heartbeat or output post whose lease has passed returns "expired" from one transaction and revokes in a second. If the wall clock steps back in between, the answer is `stale_right` while the right stays held.

**Class:** minor defect; it heals at the next expiry. **Status:** confirmed by reading.

**Recipe:** a scripted clock.

**Correction:** revoke inside the same transaction.

### B5. `not_applied, possible: false` is final; one gap in the wording

The proof is sound for an issued right. `outcome` also answers `possible: false` for a right not yet issued, which a conforming Worker cannot ask about. Fix the text: "for an issued `x`".

### B6. Worker stop paths treat "unknown" as "over"

When the Worker stops, `_settle_commit` and `_settle_acquires` give up and mark the activation over without releasing it. The comment "unseen rights end by their leases" is false for unleased rights.

**Class:** minor defect. **Correction:** release unless the right is known to have ended; a release is safe to repeat.

### B′1. Restoring a backup file is a physical rollback outside E6

**Contract:**
- EM E6 and E-D3.
- DEM D6 (`Issued` kept), D-2, D-5.

**Actual:** `entelia-server backup` copies the whole store. Putting the copy back rolls back:
- `next_right`;
- the generation;
- receipts;
- the rights table.

Rights could then be issued again, identities reused, and ended leased rights revived. `verify` cannot see it, because the copy is internally consistent.

**Class:** unresolved risk; a gap in the spec and in operations. **Status:** hypothesis.

**Recipe:**
1. Take a backup.
2. Acquire `x = k` and commit with `n = 0`.
3. Put the backup back.
4. Acquire again: `x = k` is issued again.

**Correction:**
- State that putting a backup back is not E6.
- A start step for a restored backup that ends every right and fences `next_right` and the generation past any value that could have been issued.

**Approval:** Q7.

### B′2. Restore starts from checkpoints without checking them

Checkpoints are written from the materialized state, so drift in it carries through restores; `verify` guards it, but restore does not run `verify`. Acceptable limitation, an Engine-internal choice: build checkpoints by replay, or check before restoring.

### B′3. A heartbeat keeps a hung activation's right alive forever

**Contract:**
- D-E.
- `worker.md` §4.6: "the program raises, or exceeds the Worker's own time limit → release".

**Actual:**
- `worker.py` has no time limit.
- `_heartbeats` renews every activation, whatever its progress.
- A hung program holds its executor for as long as the process lives.

**Class:** a defect against the spec, and a liveness risk; safety is unaffected. **Status:** confirmed by reading.

**Correction:**
- A per-activation limit with no commit; past it, stop renewing (or release).
- The program thread may go on, and can no longer apply anything.

**Approval:** a default in `worker.md` (Q10).

### B′4. A right lost through the heartbeat does not set `Activation.ended`

**Contract:** `sdk.md`: `ended` means "term committed, or the right was lost".

**Actual:** the heartbeat sets only the undocumented `lost` event. `run_standard` notices only at its next request.

**Class:** minor defect; nothing is applied. **Correction:** `ended` reflects `lost`; `run_standard` checks it between handlers.

### B′5. A Worker cut off from the Engine never assumes its rights are lost

**Contract:** `worker.md` §3: "A Worker that cannot reach the Engine for longer than its lease must assume its rights are revoked."

**Actual:** a failed heartbeat logs and retries; nothing is invalidated by elapsed time. Programs keep computing, and keep acting externally, indefinitely.

**Class:** a defect against the spec; safety holds. **Correction:** when `now − last successful heartbeat ≥ lease_ms`, every activation is lost.

### B′6. Lifecycle coverage

| Invariant or case | Tested where |
|---|---|
| at most one valid right per executor | schema primary key; differential; Engine tests |
| an ended right is never valid again | differential P-3; `scenarios.rs` zombie; Engine restore test |
| a restore ends every right | Engine; differential; oracle premises; distributed run |
| a late commit has no effect | yes (sequential) |
| a late heartbeat after a restore; a request still queued | **missing** |
| revoke and failure change no logical state | differential; `crash.rs`; scenario 11 |
| a restored executable executor is offered again | `engine.rs`, `schedulers.rs` |
| a program that ignores cancellation | Engine level only (`scenarios.rs`); SDK **missing** |
| several activations in one Worker with a selective revoke | Engine level; SDK **missing** |
| a live Worker that makes no progress | **missing** (B′3) |
| a restore with several SDK Workers running; Worker reuse after a restore | **missing**. Every SDK restore test stops its Workers first, which is the transcript's premise |
| restore to every boundary, including genesis; identities and receipts across repeated restores | `checkpoints.rs`; differential; Engine |
| restore, acquire, commit and heartbeat concurrently | raw HTTP without heartbeats (`scenarios.rs`); heartbeat **missing** |

The control contract the review proposes needs no new semantics. Its pieces already exist:
- per-right renewal;
- `ended`;
- a selective revoke;
- `stale_right` for anything late.

What is missing is on the Worker side (B′3–B′5) and in tests (the rows marked missing).

## C. Values, legality and realization

### C1. A count overflow is reported as an illegal step

**Contract:**
- DEM D5, D-T at the DEM: "every local execution under a held right is committed, whatever other executors have committed since observation". The formal model has no bound on counts.
- `api.md` §3.2, `engine.md` §17 and `worker.md` §4.1 restate it without exception. `engine.md` §17: "No error depends on other executors' commits since the observation".

**Actual:**
- Counts are `u64`.
- On the actual state, realization of `write` adds `v` to `h(p)` with `checked_add`. Overflow is `RealizationError::CountLimit`, mapped to `EngineError::IllegalStep{premise: CountLimit}`, which becomes `422 illegal_step`.
- The SDK raises `ProgramError` and backs off as for a program defect.

**Reproduced** (Engine and SQLite store): commit `[comp({m: 2^64−1}), write(init(0)+, {}, {m: 2^64−1})]`, then `[comp({m: 1}), write(init(0)+, {}, {m: 1})]`:

```
check on the view: Ok(Some(…))
commit: Err(IllegalStep(IllegalStep { index: 2, premise: CountLimit }))
```

**Correction to the review's mechanism:**
- Only the owner of `p` writes to `h(p)`. Other executors only read from it, through `p̄`.
- The view cannot predict the overflow only when `p̄` is outside the view, and then `h(p)` holds what was written through `p` before the observation.
- So another executor's later commit can only remove such a refusal, never cause it.
- `engine.md` §4's sentence "where arrivals can make `h` larger" is wrong.

**Class:**
- A misclassification defect and a spec overstatement, in four documents.
- The `u64` bound itself is an acceptable limitation of the representation.

**Root cause:** the limit was added to the legality `Premise` enum (`629340e`), with the spec written alongside, and the realization error was mapped onto it (`418ff68`).

**Other paths:**
- The view-level `count_limit` carries the same label.
- The SDK's `fits()` checks only read and write sums. A count of 2^64 or more in a `comp`, a `spawn` or a residual passes locally and gets `400 malformed`.

**Correction:**
- A separate class for representation limits, with its own code, outside `IllegalStep`.
- The SDK maps it to its own exception, not a program defect.
- D-T is restated as "always applied, unless a listed representation or resource limit refuses it", and the limits are listed.
- The `fits()` check covers every payload.

**Regression:**
- The reproduction, at Engine and HTTP level.
- Payload generators that sometimes produce counts near `2^64`. Every realization error on a legal execution must be of the limit class, at a `write` whose dual is outside the view.
- An exhaustive `match` that sorts every `EngineError` into {logical refusal, lost right, representation or resource limit, availability, defect}.

**Approval:** an API code and the spec wording (Q2).

### C2. D-T is tested only where the limit cannot occur

The properties generate counts in `1..3`. The oracle adds counts unchecked, and the differential files `count_limit` under "other". **Class:** verification gap. **Correction:** C1's generators.

### C3. Other limits of the same shape

| Limit | Depends on others' commits | Reported as | Verdict |
|---|---|---|---|
| `next_seq` (offer events) | yes, global | `503 rights_exhausted` | acceptable; unreachable in practice. It contradicts the "no other rejection" sentences, and the Python Worker treats it as a program failure |
| request body ≤ 16 MiB | the read and write wire forms restate whole residuals (`rest`) | `413 too_large` | **hypothesis, unresolved risk:** more than 16 MiB written to an executor before it observes can make every read on that endpoint impossible to send. Recipe: `max_request_bytes` = 1 KiB, B writes 2 KiB to A, A's read of one message gets 413. A fix would state only `v` on the wire, which is an API change (Q9) |
| Store integers < 2^63 | per right or global | `corrupt` → `503 outcome_unknown` | acceptable (unreachable); add a note |
| nesting depth (Engine 32 for its own values, SDK 100) | no | local | acceptable |
| timeouts (lease, `busy_timeout`, long-poll) | — | `stale_right`, `store_unavailable` | correctly classified |

### C4. Legality, realization, the executable set and the scheduler: no defect

The following match DEM D3, D4 and D12 and EM E12:
- legality premise by premise, on the view alone;
- read by subtraction;
- `dup` and `xfer` against the current owner;
- canonical allocation;
- the view after a commit as `Upd` of the local result, with no new arrivals;
- the touched executors;
- the empty commit and `Executable`;
- offered acquires;
- scheduler hints that only delay and never change `Executable`.

No hidden legality or lifecycle condition was found beyond C3.

### C5. The scheduler claim in `core-realization.md` §2 cannot be met

It says "`fair`, and `random` in repeated runs". The server accepts only `fair` (`architecture.md` §6, `scheduler.md`). Policy independence is covered at Engine level, not for the Core scenarios.

**Class:** verification gap and spec overstatement. **Approval:** Q8.

## D. SDK and the Standard Program Model (C9)

There is no TypeScript or Rust SDK in this repository (`overview.md` defers them), so no comparison across SDKs was possible.

### D1. `None` cannot be a state

**Contract:**
- Core C9.2: `X` is any type.
- Lean `get : C → Option X` keeps "not a state" (`none`) apart from every element of `X`, and `get (enc x) = some x` holds for every `x`.

**Actual:**
- `program.py` uses `None` both for "decode failed" and as a catch for a handler that forgot to return.
- `make_initial`, `check_initial`, `_round_trip`, `check_spawn` and `translate` refuse `None`.
- The approved `sdk.md` (§4.1, §4.5) and `verification.md` make it normative.

**Reproduced:**

```
D-F1 make_initial : REFUSED: t.opt: None is not a state
D-F1 translate on a committed null state : REFUSED: the data is not one typed state of t.opt
```

An executor whose committed state is `null` is refused on every later commit, and is retried with back-off forever.

**Class:** defect; implementation convenience narrowed the model.

**Root cause:** a review fix (`f16e9b5`, increment 13) chose `None` as the marker. Its test `test_none_is_never_a_state` fixes the narrowing in place.

**Correction:**
- An out-of-band "not a state" marker: a sentinel, or an exception from `decode`.
- The forgotten-return check becomes an opt-in per program.

**Regression:** a property test over the whole codec value space, `None` and nested `None` included, as states of an identity program.

**Approval:** the public `decode` contract and `sdk.md` (Q3).

### D2. `None` cannot be an input

**Contract:** C9.2: `In` is any type.

**Actual:** `decode_input` returns `None` for "not an input of this program". A body that decodes to `None` is never offered, and the K4 rest guard ignores it.

**Class:** defect; same root cause and correction as D1 (Q3).

### D3. The SDK checks the handler's object and commits a different representative

**Contract:**
- Lean `Valid.get_enc`: `get (enc x) = some x`.
- C9.3: each later handler sees `x_i`.
- P-2 and P-6 hold "at every state of the expansion, committed states included".
- P-7: after recovery, `x` is the decoded committed state.

**Actual:**
- `_round_trip` compares with Python `==`.
- The edge and invariant checks, and the next handlers, run on the handler's own object. The committed bytes are its canonical encoding, with sorted map keys.
- Values that are `==` but not the same in `X` can therefore pass the checks and be committed as a different state: key order, `bool`/`int`/`dict` subclasses, and lossy custom codecs.

**Reproduced:** an invariant that holds on the handler's object fails on the committed state, so the executor is refused from its next commit on:

```
expansion (handler objects): [… {'head': 'y', 'q': {'y': 1, 'x': 1}}]
committed state (decoded): {'q': {'x': 1, 'y': 1}, 'head': 'y'} invariant: False
next commit: REFUSED: t.q: a state violates the invariant: …
```

An invariant that depends on insertion order is not a function on the codec's maps, which are unordered. The defect is that the SDK accepted, before the commit, a state it would refuse after it.

**Class:** defect.

**Root cause:** equality in `X` is taken to be Python `==`, and the SDK never carries `get(enc(x))` forward.

**Correction:** one canonical boundary for every state written:
- `b = encode(x)` and `x̂ = decode(b)`;
- require byte idempotence;
- run every check on `x̂`;
- commit `b`;
- carry `x̂` forward.

**Regression:** a recovery-equivalence property. One commit taking `k` events must equal `k` commits, each starting from the decoded committed state. Use generated key orders and subclasses.

**Approval:** `sdk.md` §4.5 wording (Q3).

### D4. Other SDK findings

- **A callable state is taken for a state function** (`program.py`; `0a7ce16`). Defect, low severity: only a custom `X` is affected. Correction: separate the two forms explicitly in `Transition`. **Approval:** a public API change (Q3).
- **Copies cover only four callbacks.** `invariant`, `control`, `projection`, `encode` and `is_initial` receive the live object, and an external event's value is not copied. Verification gap; subsumed by D3's boundary.
- **Pending inputs are compared with `!=`**, so NaN fails. Minor defect. Correction: identify inputs by id.
- **Conditions the SDK adds** (an inventory in the review record): re-offering a declined event in the same commit is an error; states must survive `deepcopy`. Acceptable; document them.
- **No property-based tests anywhere in the SDK.** The value-space classes above are covered only by examples.
- **Conforming:**
  - handler and transition ordering;
  - observation: the view is immutable and exactly `LView`;
  - deferred work;
  - typed states;
  - exceptions (no partial execution);
  - a resend after an uncertain commit reuses the same steps.

## E. Core realization and past fixes

### E1. External output delivery is a separate objective from the Core semantics

**Contract:**
- CEM K4: an after-commit effect may be lost if the Worker fails.
- Core C11.1: the User executor has no outbox.

**Actual:**
- `System.answers()` reads `u`'s committed reads from the journal. This is sound for the logical Core semantics.
- External output delivery is checked only in two places:
  - in undisturbed runs, by multiset equality at teardown;
  - in scenario 11, by "no output without a committed read". That check is vacuous when there are no outputs.
- The SDK Echo programs lose outputs in the same way, untested.
- Status row 19's "checked at every teardown" means every undisturbed teardown.

**Class:** verification gap and wording overstatement. No Engine defect.

**Correction:**
- Keep the two objectives apart in the documents.
- Check each output key `x.n.i` against the commit `(x, n)` it belongs to.
- Add an output test for an API-only Worker.
- No re-delivery: a program that needs it keeps the intent in its own state, after SEL.

**Approval:** `core-realization.md` wording (Q11).

### E2. Scenario 11 and scenario 12 narrow what `core-realization.md` §5 states

- **§5 #11:** "Workers are killed … at random" (A2).
  - The kills are at boundaries.
  - Root dies at one fixed point.
  - The SDK and API-only Workers alternate on a leaf by fixed phases, never in contention.
  - Pools that mix Worker types are outside Milestone 1 (`architecture.md`).
- **§5 #12** says "no partial registration, spawn or grant is ever visible (atomic commits)". Held PR #23 narrows this to "nothing of a commit not sent" without editing the spec.
- **§5 #1** "no Engine operation other than the execution contract" is not checked.

**Class:** spec overstatement. **Correction:** reword, or strengthen the tests after A1 (Q11).

### E3. Further gaps in the Core scenarios

- C11.1 request provenance is traced to scenarios 1 and 2 but not checked.
- Scenario 8 forces its interleaving, and never shows one provider commit reading requests from both environments.
- Scenario 11 (iv) "an input a killed Worker read but did not commit stays pending" is never shown to have happened.
- `decoded()` drops undecodable messages silently.
- The API-only Worker picks its executors through admin inspection and SDK decoding.
- `unknown_type_retry_ms` sets a global delay that every Worker sees. Only latency is affected, in mixed pools, which are out of scope.

**Class:** verification gaps. No approval needed, apart from scope for the retry hint.

### E4. Past fixes against the seven questions

Fixes that solved the general problem at the right layer:
- replay checks premises (#3);
- the undecided SQLite commit (#5);
- lease rules for inputs and outputs (#7);
- the SQ-1 kills made stricter (#11);
- server authorization and exit on corruption (#13);
- strict parsing (#14);
- the Worker's lost-answer settling (#15, though its tests run without the oracle);
- `term` only at a first commit (#20).

Fixes that narrowed, or spec edited to match the code:

| Fix | What narrowed | Which question it fails |
|---|---|---|
| `629340e`, `418ff68` (#2) `count_limit` as an illegal-step premise; spec written with it | a physical limit classed as logical illegality | 2, 6 (C1) |
| `0b3c151c` (#9) scheduler rule 2 "no longer overclaims" | spec relaxed to match the code; acceptable in substance | 5 |
| `f16e9b5` (#13 review) `None` is never a state | the model's state space and inputs | 4, 6 (D1, D2) |
| `eb4d474` first `oracle-replay` | a synthesized revoke and rights left out, from the start | 5 (A4, A5) |
| #15 Lossy tests | written without the oracle | 5, 7 (A6) |
| `b4079554` (#19) recoverable kill made deterministic | the kill point fixed in the handler | 5 |
| `c7dd6ca9` (#22) kill gate | boundary kills only | 4, 5, 6 (A2) |
| `e1558624` (#22) Root's flaky kill → `die@gen:1` | one deterministic kill point | 5 |
| #22 phases, `await go` barrier, `unknown_type_retry_ms=200`, type split | interleavings fixed by the test | 5 (E2, E3) |
| `98682e50` (#21) scenario 1's check changed | spec not updated | 5 (E2) |
| #25 (held) `kill_at_boundary` | arbitrary kills removed from the SDK and examples | 4, 5, 6 (A2) |
| #23 (held) P reworded | narrower than §5 #12, spec unchanged | 5 (E2) |

No assertion was found removed or weakened in a later commit. The narrowing is in test design and in the first versions of the oracle tools.

## Decisions needed

| # | Decision | Options |
|---|---|---|
| Q1 | Formal pin | Move every citation from `9d3b2d1` to `c6e3dbb` (renames only), and adopt its glossary for new names |
| Q2 | Representation limits (C1) | A new error class and API code outside `illegal_step`; D-T restated with the listed limits |
| Q3 | SDK C9 contract (D1–D4) | An out-of-band "not a state / not an input" marker; one canonical state boundary; an explicit state-function form in `Transition` |
| Q4 | Verification approach (A1–A6) | The out-of-process recorder (test-only; this audit recommends it now). Optionally, a durable DEM transition log in the Store, enabled only in tests: an architecture, Store and API change. Then `verification.md` §8, §8a and §9 say what is checked |
| Q5 | Uncertain acquire (B1) | (a) a documented limitation plus a periodic SDK reconciliation; or (b) also an acquire id plus a cancel tombstone (API) |
| Q6 | Uncertain restore and revoke (B2, B3) | Optional `expected_generation` on restore and an optional right on revoke (API); or wording only |
| Q7 | Backup restore (B′1) | Documented as outside E6, plus a fencing start step |
| Q8 | Scheduler in the Core scenarios (C5) | Accept `random` with a seed as a test-only server value; or reword `core-realization.md` §2 |
| Q9 | Wire form of read and write (C3) | Reproduce first; if confirmed, state only `v` on the wire (API) |
| Q10 | Activation time limit (B′3) | A default in `worker.md` and the SDK |
| Q11 | `core-realization.md` wording (E1, E2) | Reword §1, §5 #1, #11, #12, the C11.1 row and the output scope; or strengthen the tests after Q4 |
| Q12 | Other SDKs (D4) | Translation vectors independent of any language before a TypeScript or Rust SDK |

## Proposed order of work, after the decisions

1. **The instrument first:**
   - the recorder (A1);
   - `oracle-replay` without synthesized transitions, comparing rights and generations, with no silent skip (A4, A5);
   - the `Lossy` tests on the oracle (A6);
   - the harness's drain fix (A8).

   Then put arbitrary-point Worker and server kills back beside the boundary ones (A2, A3). Add the race tests and a concurrent workload (A9), and the delayed-apply fault class (B1).
2. **The Engine's error classification** (C1–C3).
3. **The SDK C9 boundary** (D1–D4), with property tests.
4. **The Worker lifecycle:**
   - time limit, partition and `ended` (B′3–B′5);
   - stop paths (B6);
   - periodic reconciliation (B1);
   - lease-expiry atomicity (B4);
   - SDK Workers running through restores (B′6).
5. **Wording corrections** wherever a claim stays narrower than written.
6. **PRs on hold:**
   - #25 is closed, apart from its drain fix, which moves into step 1;
   - #23 is redone on the new recorder, with its spec wording settled by Q11.

Each step goes through a pull request with its regression tests and an independent review. A defect counts as resolved only after the related paths listed above are checked.

## Maintainer decisions (2026-12-08)

The audit is accepted as the basis for corrective work. Milestone 1 remains incomplete.

- **Q1, formal baseline: approved.**
  - Move every normative reference to `c6e3dbb`: theorem names, module paths, terminology, vectors and traceability.
  - Keep the record of semantic equivalence with `9d3b2d1`.
  - Do not change the formal semantics.
- **Q2, representation limits: approved.**
  - Separate, throughout the Engine, API, SDK and Worker: logical illegality, representation limits, resource exhaustion, invalid rights, implementation defects and uncertain outcomes.
  - Review every related error path.
  - Correct the claims about D-T without weakening the theorem.
- **Q3, Standard Program Model: approved, with clarification.**
  - Decoding failure is out of band; `None` is a valid state and input.
  - State values and state-producing functions are told apart explicitly.
  - One coherent encode and decode boundary for every persisted state.
  - A developer-defined state or transition must not be silently replaced by a semantically different canonical representative. C9's `decode(encode(x)) = x` holds with respect to the program's state space.
  - Developer obligations are kept apart from what runtime checks can establish. Byte idempotence and Python equality alone do not establish a semantic round trip for arbitrary custom states.
  - Check the actual decoded persisted state, the invariants, control, projection, graphs and the behaviour of later handlers.
  - Review callback mutation and aliasing comprehensively.
  - Add property-based and recovery-equivalence tests under their hypotheses.
- **Q4, verification architecture: approved, with conditions.**
  - The out-of-process recording proxy comes first. No production Store state or durable transition log only for testing, at this stage.
  - The recorder survives Worker failure, records requests before forwarding them, and accounts for successful, refused and uncertain operations.
  - Arbitrary-point Worker and server kills come back beside the boundary tests.
  - No synthesized revokes. A `stale_right` answer is not proof that a legitimate revoke occurred.
  - For concurrent histories, check whether an admissible formal linearization exists, respecting real-time precedence and independently established observations.
  - Keep observed facts, inferred possibilities and oracle-computed expectations apart.
  - Where observations are insufficient, the verdict is **inconclusive**, not pass.
  - If the proxy cannot give enough evidence for full DEM transition conformance, report the remaining observation problem before adding instrumentation.
  - Never claim complete coverage from a partial replay.
- **Q5, uncertain acquire: the general solution is approved.**
  - Request identity, and an explicit acquire cancellation and outcome contract.
  - A cancellation either ends the exact right issued by that request, or keeps a delayed request from issuing one.
  - Review duplicate requests, concurrent cancellation, delayed application, restart, restore and metadata retention.
  - Periodic reconciliation may support this; it is not the solution.
  - Leased rights are the normal operational contract; review the scope of explicitly permitted unleased rights.
- **Q6, restore and revoke: conditional control is approved.**
  - Generation and right guards keep stale administrative requests from affecting newer state or activations.
  - Conditional execution is kept apart from request identity and outcome resolution: a changed generation alone cannot identify which restore succeeded.
  - Define coherent uncertain-outcome and retry contracts for administrative mutations.
- **Q7, backup recovery: further design required.**
  - Logical prefix restore and physical disaster recovery are different operations.
  - A historical backup must not resurrect ended rights or let issued identities be reused.
  - Do not assume a backup contains the maximum values issued after it.
  - Fencing needs an authority or identity boundary that is not rolled back with the backup.
  - Reproduce first; propose the simplest reliable recovery contract; no speculative distributed infrastructure.
  - Exclude unsupported guarantees explicitly. Raw database replacement is never advertised as a formal restore.
- **Q8, scheduling verification: approved.**
  - The seeded random scheduler is available to system tests through the real server composition.
  - Core composition is verified under different admissible policies.
  - Executability does not change; no program-specific scheduling.
- **Q9, wire representation: investigate first.**
  - Reproduce the request-size problem. If it is confirmed, review the minimal unambiguous wire form of local operations, keeping their exact formal meaning.
  - Review every other state and payload transfer path for the same class.
  - Present the general API correction before implementing it.
- **Q10, right lifecycle: approved.**
  - Heartbeat, leases, progress supervision, cancellation, revoke and restore are one Engine–Worker control contract. The Engine is authoritative over rights.
  - A Worker abandons an invalid activation and discards its uncommitted computation. A successful heartbeat does not establish progress.
  - Configurable physical supervision policies, with per-right validity tracking.
  - Fix partition behaviour, lost-right state, stop paths and lease-expiry atomicity.
  - No new formal legality conditions. Safety never depends on cancellation or process termination.
  - A restore invalidates every right, even when the context is unchanged. Surviving Workers are reused through fresh activations.
- **Q11, Core realization: strengthen the verification.**
  - Do not reduce the approved goals to match the tests. Keep comprehensive tests of:
    - Registry and Provider;
    - environments and composition;
    - Worker independence;
    - arbitrary-point failures;
    - system-wide restore.
  - Keep logical response preservation apart from external output delivery.
  - Correct overstated claims while closing the gaps.
  - No production SEL programs, no external exactly-once.
- **Q12, language-independent vectors: approved.**
  - Vectors for execution and C9 translation, describing the approved contracts, not Python behaviour.
  - No further production SDKs in this milestone.

**Correction sequence:**
1. Decisions and formal baseline.
2. Verification instruments and their own validation.
3. Failure, race and concurrent conformance tests.
4. Engine and API error and representation contracts.
5. The C9 SDK state boundary and translation.
6. The Worker and right lifecycle.
7. Uncertain administrative operations and backup recovery.
8. Core realization verification.
9. A new independent semantic audit and the final milestone review.

**Other decisions:**
- PR #25 is closed as a replacement for arbitrary-point failure tests; only its independently valid harness corrections are kept.
- PR #23 is reworked on the corrected verification.
- The audit's reproduction tests are committed with the corrective increments.
- Routine approved corrections proceed autonomously through reviewed PRs. Approval is needed before an unresolved material architectural decision or an incompatible API change beyond those approved here.
- Each correction names the original contract, the root cause, every affected path and the general regression strategy.
- Milestone 1 is not complete because CI passes. Stop at the final gate with evidence for every acceptance criterion, every audit finding and every remaining limitation.

## Scope freeze (maintainer, 2026-12-08, later the same day)

The corrective work was turning into an open-ended verification project. The maintainer froze the
scope. Milestone 1 delivers a correct, simple and reliable execution infrastructure for
Core-compatible programs. It does not deliver an exhaustive verification system. The architecture
and the formal semantics stay as they are.

**Remaining work, in this order:**
1. Engine and Store.
2. The Engine–Worker protocol: the first priority.
3. The SDK's C9 defects.
4. Final system verification on the existing tests.

**Rules:**
- No further extension of the history checker, of the audit or of the test infrastructure.
- A checker defect is fixed only where it undermines a required check; otherwise its coverage and
  limits are documented.
- Unsupported operations are documented as unsupported.
- A potential risk that has not been reproduced is checked by a concrete test. It does not lead
  to a redesign.
- The acceptance criteria of [`milestone-1.md`](milestone-1.md) are unchanged.

**Q5, revised by the maintainer.** This replaces the approved acquire id and cancel contract for
Milestone 1.

Finite leases are the normal operational contract:
- The SDK Worker always acquires with a finite lease and renews only the rights it knows.
- A right whose acquire answer was lost is therefore never renewed. It ends by expiry, and its
  executor is offered again.
- Recovery is bounded by the lease, and needs no request identity.

Unleased rights exist only where the server allows them (`lease.allow_unleased`):
- An unleased right whose acquire answer was lost can stay held until an admin revoke, a restore
  or a restart. This is a documented limitation.
- The texts that call listing and releasing rights the way to recover it are corrected (B1).

Acquire ids and cancellation are a separate, stronger requirement. They are deferred.

**Justification.**
- Safety does not depend on Q5: a right issued to nobody can commit nothing.
- Under finite leases, liveness (D-E) holds by expiry.

### Classification of the findings

**Classes:**
- **Blocking:** a release-blocking correctness defect, fixed in Milestone 1.
- **Gap:** a required regression test or verification gap, closed in Milestone 1.
- **Limitation:** a documented implementation limitation.
- **Deferred:** a deferred improvement.
- **Resolved:** fixed by the PR named.

| Finding | Class | Action |
|---|---|---|
| A1, A4–A7 recorder, synthesized revokes, rights and generations, lost answers, event order | Resolved | #28 |
| A2 arbitrary-point kills; A8 drain gate | Resolved | #30 (scenario 12), the harness's drain gate |
| A3 SQ-1 on the oracle | Resolved | #32 |
| A9 races and a concurrent workload | Resolved | #31, #34, #36 |
| Checker: unbounded counts, `limit_exceeded`, every API and failure combination | Limitation | Unmodelled operations change no state and are left out of the search (`verification.md` §8b) |
| B1 uncertain acquire | Limitation (leased: recovered by expiry) | Q5 revised above; texts corrected; a regression test with the writer held |
| B2 settling an uncertain restore by the generation | Blocking (false claim) | Optional `expected_generation` on restore, checked inside its transaction (Q6) |
| B3 a repeated revoke ends a newer right | Blocking (small) | Optional right number on revoke (Q6) |
| B4 lease-expiry refusal and revoke in two transactions | Blocking (small) | Revoke inside the same transaction |
| B5 `possible: false` wording | Gap (text) | "for an issued `x`" |
| B6 stop paths treat unknown as over | Blocking | Release unless the right is known to have ended |
| B′1 putting a backup file back | Limitation | Documented as unsupported and not a restore; fencing deferred (Q7) |
| B′2 restore trusts checkpoints | Limitation | `verify` checks them; documented |
| B′3 no activation time limit | Blocking | A per-activation limit without a commit; past it, the right is no longer renewed and is released (Q10) |
| B′4 `ended` not set by a lost heartbeat | Blocking | `ended` reflects a lost right; checked between handlers |
| B′5 a partitioned Worker keeps its rights | Blocking | After `lease_ms` without a successful heartbeat, every activation is lost |
| B′6 lifecycle rows marked missing | Gap | Targeted SDK tests: late heartbeat after a restore, a program ignoring cancellation, a selective revoke, a live Worker without progress, a restore with Workers running and their reuse |
| C1 count overflow as illegal | Resolved | #35 |
| C2 D-T near `2^64` in the generators | Deferred | The limit has its Engine and HTTP regression tests (#35) |
| C3 `next_seq`, Store integers | Resolved | #35 (classes, documented) |
| C3 request size on read and write (Q9) | Limitation | `413 too_large` documented as a representation limit; a smaller wire form is deferred (an API change) |
| C3 SQLite value size | Limitation | Documented; reported as `store_unavailable` |
| C4 | No defect | — |
| C5 scheduler in the Core scenarios | Resolved | #29 |
| D1, D2 `None` as a state or an input | Blocking | Decoding failure out of band (Q3) |
| D3 checks on the handler's object, a different representative committed | Blocking | One encode/decode boundary; checks on the decoded state (Q3) |
| D4 callable state taken for a state function | Blocking | Explicit forms in `Transition` (Q3) |
| D4 pending inputs compared with `!=` | Blocking (minor) | Inputs identified by id, not compared by value |
| D4 copies for the other callbacks | Gap | Covered by D3's boundary |
| D4 property tests | Gap | Targeted generated-value tests for D1 and D3, without a new framework |
| D4 SDK-added conditions | Limitation | Documented in `sdk.md` |
| E1 output delivery apart from the Core semantics | Gap (text) | `core-realization.md` keeps the two objectives apart |
| E2 #11 and #12 | Resolved | #30 |
| E2 #1 "no other Engine operation" | Limitation | Stated as checked by review, not by a test |
| E3 further scenario gaps | Deferred | Listed in `core-realization.md` |
| Q12 language-independent vectors | Deferred | No other SDK in Milestone 1 |
