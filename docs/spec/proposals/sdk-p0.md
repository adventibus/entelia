# Proposal: SDK P0 — budgets, reclaimed slots, failure classes (SDK-02, SDK-03, SDK-05)

> **Superseded in part (2026-12-17):** the SDK's effect protocol (`effect`, `reserve`, `settle`, `EffectUncertain`,
> `deadline_timeout`, `compute_ms`, `effect_timeout_ms`) was removed; what holds is `docs/spec/sdk.md` §6.5.

Status: decided 2026-12-16 (§8) and implemented on `feature/sdk-p0` (Python SDK); the
refusal-transition question is pending Formal review (§8, item 3). Items from `entelia-app`
`docs/plans/production.md` §8.2. Scope: the Python SDK Worker (`sdk/python/src/entelia`); the
TypeScript SDK follows once this is settled. Line numbers are those of `develop` at `72f87bd`.

Ground rules, for all three items:

- The Engine gains nothing. No Engine field, error or API learns about budgets, program types,
  failure classes, Agents or packages. Everything below is the generic Worker and the SDK.
- No Formal contract changes. A budget, a reclaim or a failure class only decides **when the
  Worker stops computing and releases**, and with which `retry_after_ms` hint. Release is D6
  release, legal at any time; progress after a release is E12's and is not claimed (C9.4 P-7).
- The one new kind of commit (the refusal transition, §3.3) is an ordinary C9 transition that
  the program declares. It is checked like every other transition.

## 0. What the Engine guarantees and what the Worker must do

| Concern | The Engine already guarantees | The Worker process must do |
|---|---|---|
| A commit after the right ended | refused, `409 stale_right` (D-2); a commit and the expiry of its right are ordered by their transactions, never both (`engine.md` §3.5, l. 249–254) | send nothing under a lost right (it already checks: `worker.py:208–211`, `491–493`) |
| A right whose Worker is gone or wedged | lease expiry and the reaper revoke it (`engine.md` §3.5) | heartbeat while alive; stop renewing what it gave up |
| `(x, n)` applied twice | never (D-3); `outcome` settles a lost answer (`worker.md` §4.2) | settle before resending (done, `worker.py:510–522`) |
| An oversized request | `413 too_large` above 16 MiB (`api.md:83`) | not build it (SDK-02) |
| A computation that never ends | nothing: the Engine cannot see or stop it | stop it and reuse the slot (SDK-03) |
| Retry pacing | `retry_after_ms` honoured up to `max_retry_delay_ms` = 300 000 (`scheduler.md` §3–4); a release never changes `Executable` (E-X2) | choose the hint from the failure's class (SDK-05) |
| A permanently failing executor | stays executable and is offered again (E-X2) | turn it into a committed state change, or report it (SDK-05) |

## 1. SDK-02: per-activation budgets

### 1.1 Today

- The only time limit is `activation_limit_ms` (default 600 000, `worker.py:240`): time **without
  a commit** (`worker.py:632–642`, `Activation.progress` reset at each commit, `523`, `546`).
  There is no limit on an activation's total time.
- A Level 2 activation repeats translated commits while each is a step (`program.py:459–471`).
  Nothing bounds their number. `sdk.md:592–594` states the risk: "a guard must become false once
  its work is done, or the executor commits forever".
- Nothing bounds the steps, messages written or bytes of one commit. The only bound is the
  server's 16 MiB request body. `TooLarge` is not caught in `_commit` (`worker.py:494–522`), so it
  falls into the generic handler (`447–459`) and is retried with the doubling hint for ever.
- A commit that would make one Store value above SQLite's 10^9 bytes is answered
  `store_unavailable` (`engine.md` §17, "documented limitation"). `_commit` retries
  `Unavailable` in a loop (`worker.py:496–499`) until the stall limit gives up, which then counts
  as a program failure (`632–636`).

### 1.2 Gap

Scenario A (starvation): a transition whose guard stays true after its body. The activation
commits every few milliseconds. `activation_limit_ms` never fires, because every commit is progress,
and the heartbeats keep the lease. With `max_activations = 8`, eight such executors hold every slot
of the Worker for ever; every other executor on it waits. The journal grows without bound.

Scenario B (fan-out): a transition writes 50 000 messages in one commit. Each `write` restates the
data's residual (D3 wire form, base64 in JSON), so the body passes 16 MiB. The answer is
`413 too_large`; the Worker retries every 5 s to 300 s, for ever, logging "program failed".

### 1.3 Construction

A `Budget` is declared per program and capped per Worker. Two scopes:

| Field | Scope | Meaning | Default | When exceeded |
|---|---|---|---|---|
| `steps` | commit | local steps in one commit | 10 000 | `BudgetExceeded` before sending: a **refusal** (SDK-05) |
| `messages` | commit | `write` steps in one commit | 1 000 | as above |
| `bytes` | commit | length of the commit request body as the client will encode it | 8 MiB | as above |
| `commits` | activation | commits sent by one activation | 64 | **yield** |
| `activation_messages` | activation | `write` steps summed over its commits | 10 000 | yield |
| `activation_bytes` | activation | request bytes summed over its commits | 64 MiB | yield |
| `time_ms` | activation | wall time since acquire | 60 000 | yield |
| `stall_ms` | activation | time without a commit (today's `activation_limit_ms`) | 600 000 | **reclaim** (SDK-03) |

```python
from entelia import Budget, Program

class Planner(Program[PlannerState]):
    type = "example.planner"
    budget = Budget(commits=16, time_ms=30_000, messages=200)   # unnamed fields: Worker defaults

Worker(engine, programs, budget=Budget(...))   # the Worker's defaults and ceiling
```

Rules:

- **Ceiling.** A program may declare less than the Worker's budget, never more: the effective
  value is the minimum. An operator sets the ceiling in the Worker configuration.
- **Consistency, checked at class creation.** Each per-commit bound is at most its activation
  bound (`messages ≤ activation_messages`, `bytes ≤ activation_bytes`), and `bytes` is below the
  server bound. So a commit within the per-commit budget always fits in a fresh activation.
- **Per-commit check.** After the commit is built and checked (`check`, C9 checks), before it is
  sent. Measuring `bytes` encodes the steps once; the encoding is kept and sent, so it costs
  nothing extra. A commit over budget is never sent.
- **Yield before building, never after.** Before each commit the runtime checks the activation
  scope. It yields if `commits` or `time_ms` is used up, or if what is left of
  `activation_messages` or `activation_bytes` is less than one commit's bound. So a commit that has
  been built is never dropped for an activation budget. This matters while transition bodies can
  make external calls (SDK-01): a dropped commit would lose a call's result.
- **Yield** means the activation stops between commits and releases with hint `0` (offered again
  at once, behind others in the Scheduler's order). It is not a failure and counts toward nothing.
  `current().budget_left` shows what is left. A Level 1 program sees `act.commit` raise
  `BudgetSpent` (an `ActivationOver`) and must return.
- **Not an Engine quota.** Budgets protect the Worker's slots and fairness among the executors it
  runs. A Worker that ignores them only harms itself; Engine-side quotas per credential are a
  separate item (ENG), not proposed here.

Formal reading: a yield is a release between commits (D6). A per-commit refusal sends nothing.
Neither changes what a commit means. No C9 clause applies, since no commit is altered.

## 2. SDK-03: a hung activation's slot is reclaimed

### 2.1 Today

- One thread per slot (`worker.py:3`, `292`). A slot acquires again only after `_activate`
  returns (`314–326`, `420–471`).
- On a stall the supervisor marks the activation lost and releases its right from a side thread
  (`621–648`). The thread is not stopped: `worker.md` §4.6 says "Its slot stays taken until the
  program returns". The test `test_a_hung_program_is_given_up_and_the_executor_continues`
  (`sdk/python/tests/test_worker.py:610–631`) checks the release and lets **another Worker**
  continue. The hung Worker itself runs nothing until the program wakes.
- A Python thread cannot be stopped. An asynchronous exception (`PyThreadState_SetAsyncExc`)
  stops a busy loop, but not a thread blocked in a C call (checked on CPython 3: a thread in
  `socket.recv` was still running one second after it was sent).
- The hooks have no limit. A hang in `on_activation` or `on_activation_end` (`436`, `462`) holds
  the slot the same way.
- SEL adds hangs of its own inside activations: `wait_transient` sleeps up to 30 s
  (`entelia-sel std/src/entelia_std/runtime.py:157–167`), `failed_again` sleeps (`199`), and the
  model backend's `urlopen` timeout of 120 s applies per socket operation
  (`packages/model/src/entelia_model/chat_completions.py:63`, `135`), so a slow, trickling stream
  never times out.
- A C call that holds the GIL stops the heartbeat thread too. The Engine then expires the leases,
  and the process stays alive and useless.

### 2.2 Gap

Scenario: a desktop deployment with one Worker and `max_activations = 8`. Eight Agents wait on a
model provider that keeps their connections open and sends nothing. After 600 s each right is
released and another Worker could take it, but there is no other Worker. All eight slot threads
stay blocked, the Worker acquires nothing, and the whole system stops, though no Engine contract
is broken.

### 2.3 Construction

An activation is **reclaimed** when any of these holds:

1. its right is lost: reported `ended` by a heartbeat, or not renewed for a whole lease (today's
   rule, `worker.py:612–631`);
2. it has committed nothing for `stall_ms`;
3. its age exceeds `time_ms + stall_ms`, which catches a Level 1 program that ignores `BudgetSpent`;
4. the Worker is stopping and `stop_grace_ms` (default 30 000) has passed.

Reclaiming does four things, in this order:

1. set `lost`, so that nothing more is sent under the right;
2. release the right with the hint of its class (§3), from a side thread as today, bounded by
   the heartbeat period. If the release fails, the lease ends the right;
3. free the slot;
4. stop the computation.

Steps 3 and 4 depend on the isolation mode, a new `Worker` parameter:

| | `isolation="thread"` (today's model, kept) | `isolation="process"` (new) |
|---|---|---|
| where a program runs | a slot thread of the Worker process | a slot child process, reused across activations |
| who talks to the Engine | the slot thread, through `Activation` | **only the parent**. The child's `Activation` is a proxy over a pipe for `commit`, `inputs` and `output` |
| freeing the slot | the stuck thread is detached as a **zombie**: removed from `_active`, `running` decremented, a new slot thread started at once | the parent starts a new child for the slot |
| stopping the computation | impossible. The zombie is fenced: every SDK call under its activation raises `ActivationOver`. `act.check_live()` and `current().ended` let backends refuse to start external calls | `SIGTERM` to the child's process group, then `SIGKILL` after `kill_grace_ms` (default 5 000). Subprocesses it started (sandboxes, tools) die with it |
| bound | `max_zombies` (default `max_activations`). Past it, the Worker stops acquiring, releases what it holds, and exits with status 75 (`EX_TEMPFAIL`) so that its supervisor restarts it | none needed |
| a GIL-holding hang | heartbeats stop; leases expire at the Engine; a liveness file (`health_file`, touched by each heartbeat) lets a supervisor restart the process | the parent is unaffected |
| hooks | as today | `on_activation` and `on_activation_end` run in the child, and per-right state lives there. SEL's per-right `once` table dies with the right, which is what H_NR wants |
| cost | none | one IPC round trip per commit, input read and output. Programs load once per child; a child is recycled after `child_max_activations` (default 1 000) |

The runtime also offers cooperative deadlines, so that most hangs never reach a reclaim:
`current().deadline_left_ms` is `min(stall left, time left, lease surely left)`, and
`entelia.deadline_timeout(default)` turns it into a socket timeout for backends. SEL's backends
would use it in place of fixed timeouts.

Recommendation: `process` for production Workers that run external calls (the `entelia-worker`
CLI and SEL's `serve`); `thread` for embedded use, tests and pure programs.

## 3. SDK-05: retry-later, transient failure and refusal

### 3.1 Today

- Every exception other than `ActivationOver` goes to one handler (`worker.py:447–459`). It
  increments a per-executor counter, then releases with hint `5 000 · 2^(failures−1)`, capped at
  300 000. `RepresentationLimit` and `RightsExhausted` are only *logged* differently (`452–455`),
  and so is `EngineDefect` (`456–457`). All of them count and all are retried.
- The counter lives in Worker memory (`_failures`, `281`). It is per Worker, lost on restart, and
  reset by any success of the executor (`442–444`).
- Nothing ends the retries. A release never changes `Executable` (E-X2), and the Scheduler caps
  the hint at 300 s. A deterministic defect is retried every ≤ 5 min on every Worker, for ever,
  and nothing shows it except log lines.
- A transient backend failure (HTTP 429, a timeout) is a "program failure". It doubles the hint
  and is logged as `program … failed`.
- `TooLarge` and SQLite's oversized `store_unavailable` are not classified at all (§1.1).
- SEL built its own taxonomy because the SDK has none: `Transient`, `NotHere`, `transient()`,
  `wait_transient` (a sleep inside the activation), `failed_again` (3 tries per Worker, then a
  committed `refused(program_error)` answer) (`runtime.py:116–206`, used in
  `std/src/entelia_std/tool.py:200–210`). The SDK gate in `production.md` asks for "no
  developer-written recovery loop".

### 3.2 Gap

Scenario A: a model provider answers 429 for two minutes. Every Agent activation fails and its
hint doubles towards 160 s or more. When the provider recovers, Agents stay idle for up to 5 min,
and the logs fill with "program failed".

Scenario B: an executor whose state makes `transition` raise `KeyError`. It is offered, fails and
is released every 5 min, on every Worker, for ever. Its callers wait for ever, and no operator
signal says the executor is stuck.

### 3.3 Construction

Four classes in `entelia.errors`, none specific to any package:

| Class | Meaning | Worker action | Counts as failure |
|---|---|---|---|
| `RetryLater(after_ms, reason)` | nothing is wrong, just not now (the program knows when: a `Retry-After`, a resource not ready) | release with hint `after_ms`, capped at `max_error_retry_ms`; log at info | no |
| `Transient(reason, after_ms=None)` | an external failure expected to pass | release with a transient backoff per executor (1 s doubling, cap 60 s, jitter, or `after_ms`); warning, rate-limited | no; never becomes a refusal |
| `Refusal(reason)` | this state on this view cannot progress by retrying | the **refusal path** below | — |
| any other exception | a defect, perhaps not deterministic | doubling hint as today | yes; after `defect_attempts` (default 3) on the same view, the refusal path |

The SDK's own errors are mapped to these classes, and a table-driven test keeps the mapping
complete:

| Source | Class |
|---|---|
| `ProgramError` (local check), `IllegalStepError` (Engine), `BudgetExceeded`, `TooLarge` | `Refusal`: each depends only on the view and the state |
| `RepresentationLimit` (`limit_exceeded`), `RightsExhausted` | `RetryLater(max_error_retry_ms)`: not a defect, and it can clear when other executors move (`engine.md` §17). Not counted |
| `EngineDefect` (`realization_failed`) | `RetryLater` with the doubling hint, logged as an error. Not the program's fault |
| `Unavailable` during commit, past `stall_ms` | `Transient` (Engine), not a program failure |
| exceptions a backend raises | the Worker's `classify(exc)` hook. The default recognizes `TimeoutError`, `ConnectionError`, httpx transport errors and HTTP 408, 425, 429 and 5xx as `Transient` (SEL's `transient()`, moved into the SDK) |

**Counting per view.** Defect attempts are keyed by `(executor, digest of the acquired view)`. A
changed view, such as a new message, starts the count again, so a fix that arrives as input is
tried at once. The count stays in Worker memory: with `k` Workers, a defect reaches the refusal
path after at most `3k` attempts.

**The refusal path.**

1. If the program declares a refusal transition, the runtime builds one commit on the same view
   under the same `(x, n)`. Nothing was applied for the failed attempt, so `n` is unchanged. The
   commit has no intake and one transition, chosen by the program's
   `refused(view, x, error) -> Transition | None`, or in the Program API:

   ```python
   @transition(source=ANY, target=Phase.FAILED, on_refusal=True)
   def failed(self, tx, error):
       tx.state.reason = error.code            # a stable code, never a traceback
       for caller in tx.state.callers:
           tx.send(caller, Failed(error.code))
   ```

   It is a declared edge of `R_t`, checked like every transition (graph, invariant, legality,
   budget). Once it is committed, the executor's own `Rest` policy decides whether it rests. This
   generalizes what SEL's Tool already does by hand (`refused(program_error)`).
2. If no refusal transition is declared (Level 1 programs, or programs that choose none), or the
   refusal transition itself fails: release with hint `max_error_retry_ms`, log one error per
   `(executor, view digest)`, and list the executor in the Worker's `stuck` report (a health and
   metrics field: executor, type, class, code, since). It is still offered every 5 min. Only a
   committed state change ends that, and the Engine does not decide for the program.

Formal reading: `T` is a relation, and the refusal edge belongs to it for every state in its
source, whatever the view, so C9.3 clause 1 (invariance under view agreement) holds. Choosing that
transition only after a failure is the program-level schedule, which C9.3 leaves as a parameter
and P-1 says cannot change what a commit means. P-2 and P-6 cover the edge like any other.
Open question 3 asks Formal to confirm this reading. No Formal change is expected.

## 4. Leases and revocation: why nothing stale commits

1. **One gate.** Every request under a right goes through `Activation._held` or `_commit`, which
   check `lost` before each attempt (`worker.py:208–211`, `491–493`). In process mode the parent
   is that gate and the child has no Engine connection. Reclaiming sets `lost` before it sends the
   release.
2. **A commit already in flight** when `lost` is set is ordered by the Engine against the release
   or the expiry: it is applied while the right is still held, which is the holder's own commit
   and not a stale one, or it is refused with `stale_right` (D-2, `engine.md` §3.5). Nothing is
   applied after the right ends, and `x` is never issued again (D-2), so a late request can never
   match a newer right.
3. **A lost answer** to that commit needs no settling by the reclaimed activation. The next
   activation acquires a new right and sees whatever was applied (P-7).
4. **A failed release** leaves the right unrenewed, so it ends by its lease. The Worker never
   acquires unleased (`worker.py:257–258`).
5. **Yields and refusals** happen between commits, under a held right. A refusal transition is a
   new commit at the same `n`, sent only if nothing was applied for that `n`. Each failure class
   that reaches it (local refusal, `illegal_step`, `too_large`, `BudgetExceeded`) is a case with
   nothing applied. If the outcome is unknown, `_commit` settles it first, as today.
6. **External effects.** None is claimed exactly-once (C3.7). A reclaimed activation may have
   started a call whose effect is unknown; the program's contract covers that (for SEL, H_NR: the
   intent is committed under `x`, `x` is never reissued, and the next activation answers
   `uncertain`). Process mode ensures that nothing starts after the kill. Thread mode ensures
   that nothing starts through a guard after `lost` is set (`check_live`, SEL's
   `activation_live`), but a call already running in a zombie may finish late. This limit is the
   reason process mode is recommended for effectful Workers.

The Engine contracts used: D-2, D-3, D6 release and revoke, lease expiry ordering, E-X2. All of
them exist today. None is weakened.

## 5. Tests that would prove it

Existing harness: `start_server`, `worker(...)`, httpx transports for fault injection
(`test_worker.py:99`, `422`, `479`, `538`, `678`), and the oracle replay.

**SDK-02**
- A transition whose guard never turns false, with `commits=5`: the activation releases after 5
  commits with hint 0, and no failure is counted. With two such executors on `max_activations=1`,
  both make progress, interleaved.
- `time_ms`: a program taking 0.3 s per commit with `time_ms=1000` yields after at most 4 commits.
- Per-commit `messages`, `steps` and `bytes`: a fan-out over budget raises `BudgetExceeded`; a
  transport hook shows that no `/v1/engine/commit` was sent; the refusal transition is taken if one
  is declared.
- A commit just under the server's 16 MiB is refused locally by the default `bytes`, and `413` is
  never seen.
- Never dropping a built commit: a transition counts its calls to a fake backend; with tight
  activation budgets, every call has its commit in the journal.
- Declarations: a per-commit bound above its activation bound, or `bytes` at or above the server
  bound, is refused at class creation; a Worker ceiling lowers a program's budget.
- Differential: under random budgets, the executor's sequence of committed states equals the run
  without budgets (only the activation boundaries move), replayed on the oracle.

**SDK-03** (each in both isolation modes unless stated)
- Blocked in C: a transition waits in `recv` on a `socketpair` that is never answered;
  `max_activations=1`, `stall_ms=500`. Within `stall_ms` plus one heartbeat, the right is
  released **and a second executor on the same Worker commits**.
- A busy loop; a hang in `on_activation`; a hang in `on_activation_end`: the same.
- A GIL-holding hang (`ctypes.PyDLL(None).sleep`) in process mode: the parent heartbeats and
  reclaims. In thread mode: the leases expire at the Engine and `health_file` goes stale.
- A zombie wakes (thread mode) and calls `commit`, `inputs`, `output` and `check_live`: a
  transport hook records no request; `check_live` raises.
- Zombie cap: with `max_zombies=1` and two hangs, the Worker releases its rights and exits with
  status 75; another Worker continues.
- Process group: the killed child had started `sleep 1000`; it is gone; the next child serves
  the next activation; no per-right hook state is left behind.
- A commit in flight at reclaim: a transport holds the commit's answer until after the release.
  The journal has no record under `x` after its release; the right is gone; the next activation
  sees the applied state if it was applied.
- External effect after reclaim: a program calls a counter backend after its hung call returns.
  In process mode the count stays 0; in thread mode the call is refused through `check_live`.

**SDK-05**
- `RetryLater(1234)`: release hint 1234, failure count unchanged, no warning.
- `Transient` from an injected 429 or `ConnectError` in a fake backend: the hints follow the
  transient backoff (≤ 60 s), the log never says "failed", the refusal path is never taken, and
  progress resumes within one hint after the backend heals.
- A deterministic `ProgramError`: the refusal transition is committed once, the state is `FAILED`,
  and the callers receive `Failed(code)`. Without a refusal transition: the max hint every time,
  one error line, and the executor in `stuck`.
- `ValueError` on the same view: the refusal path on the third attempt. A new message (a changed
  view) resets the count.
- `RepresentationLimit` (update the existing `test_worker.py:239`): max hint, not counted, no
  refusal. A `413` injected by the transport: the refusal path.
- Engine `503` on every commit for longer than `stall_ms`: released as `Transient`, no program
  failure counted.
- Completeness: every code in `errors.BY_CODE` and every SDK exception maps to exactly one class.
- SEL migration: `std/runtime.py` and `tool.py` use the SDK classes, `time.sleep` is gone from
  the retry paths, and the SEL suite passes unchanged.

## 6. Relation to SDK-01

`sdk.md` says two things about effects. A fragment "must have no effect outside the execution it
builds" (l. 320–322, and `program.py:82–83`), yet a call to an external system in a body "is not
undone if the commit is not applied" (l. 638–641). That second sentence admits such calls. This
proposal does not settle SDK-01, but it is built to fit either reading: budgets yield before
building (§1.3), a refusal is decided before anything is sent, and process isolation bounds when
a call may still land. If SDK-01 moves external calls out of transitions (for example, into a
Worker-side effect step between commits), `Transient` and `RetryLater` apply there unchanged.

## 7. Open questions

1. **Default isolation.** `process` for the `entelia-worker` CLI and SEL's `serve`, `thread` for
   embedded use and tests? Is a child process per slot acceptable on the desktop deployment?
2. **Budget defaults.** Are the defaults above (64 commits, 60 s, 1 000 messages, 8 MiB per
   commit, 600 s stall) right for SEL Agents, whose model calls can take minutes? Should an
   operator also be able to override them per type in the Worker configuration?
3. **Refusal transitions.** Does Formal agree that the runtime taking a declared refusal edge
   after a failure is a schedule choice (C9.3 parameter, P-1), with no change to C9? Should the
   SDK gate require every production program to declare one?
4. **Failure counts.** Per Worker and in memory, keyed by view digest, so up to `3k` attempts
   with `k` Workers. Is that acceptable, or must the count be durable? A durable count is possible
   only as committed program state.
5. **No Engine "hold".** An executor with no refusal transition stays executable and is offered
   every 5 min. Is that acceptable, or should a generic operator hold be designed later? A hold
   would change `Executable` (E-X2) and needs Formal; it is not proposed here.
6. **Thread-mode zombie cap.** Is exiting the process (crash-only, status 75) acceptable where the
   Worker is embedded in an app?
7. **Transient for ever.** Should a transient failure ever turn into a refusal (for example after
   24 h), or only appear in `stuck`?
8. **Naming.** Rename `activation_limit_ms` to `stall_ms` and keep the old name as an alias for
   one release?

## 8. Decisions (2026-12-16) and implementation

The open questions of §7 were decided by the user on 2026-12-16; the implementation is on
`feature/sdk-p0` (Python SDK only). The normative text is now [`sdk.md`](../sdk.md) §6.2–§6.6 and
[`worker.md`](../worker.md) §3, §4.6; where it differs from §1–§6 above, it wins.

1. **Isolation.** Production defaults to process-isolated, reusable slots: one long-lived child
   per slot (`isolation="process"`, the `Worker` default and the `entelia-worker` CLI's).
   Thread mode is chosen explicitly, for development, tests and embedded use. Process isolation
   is documented as not a security sandbox.
2. **Budget defaults.** 10 000 steps, 1 000 messages and 8 MiB per commit; 64 commits, 10 000
   messages and 64 MiB per activation; 60 s quantum, 600 s stall, 30 s stop grace, 5 s kill
   grace. Configurable per program (`budget`), capped by the Worker's ceiling and overridable by
   the operator per type (`budgets`, also in the CLI's `config.json`). Computation time, the
   quantum, external request timeouts, a hard deadline and the recovery of a call in progress are
   separate fields and separate rules; the quantum only yields, so a model call longer than 60 s
   is not killed by it. Intake, state decoding and fragment construction are bounded as the
   commit is built.
3. **Failure contract.** Every production program declares a refusal transition (an ordinary
   declared C9 transition, taken only where its guard allows) or states a failure contract. The
   SDK never changes state on its own and imposes no failed state. Checked by
   `entelia.lint.failure_contract_problems`, run by the test suites, and by
   `Worker(require_failure_contracts=True)`. **Pending Formal review:** whether the runtime's
   choice of a refusal transition after a failure is a schedule choice of C9 (question 3).
4. **Failure counts** stay in Worker memory: a per-Worker retry policy, documented as such;
   stuck executors stay traceable across restarts through the health report (`health_file`,
   `previous`, `since`, `restarts`) and the logs.
5. **No Engine hold.**
6. **Zombie cap.** A supervised standalone Worker exits with status 75; an embedded Worker never
   exits: it reports `WorkerFatal` through `on_fatal` and from `run()`. Thread mode is documented
   as not for production.
7. **Transient failures never become refusals.** Exponential backoff with jitter, a degraded
   report, operator visibility (health, rate-limited warnings). Business deadlines and
   cancellation are the program's (its state, its transitions, its inputs). A timeout of a call
   that may have had its effect is `uncertain` (`EffectUncertain`).
8. **Naming.** `stall_ms`; `activation_limit_ms` stays as a deprecated alias.

SDK-01 (§6) is settled in [`sdk.md`](../sdk.md) §6.5: pure handlers, guards, invariants and
codecs; effects only through `Transaction.effect` under a reservation committed by the same right;
uncertain effects reported, never retried by the SDK; no call after a reclaim; a lost external
answer distinct from a lost commit answer; an effect whose commit is refused reported, never
dropped. No workflow runtime.

Not done here: the TypeScript SDK; the SEL migration (its programs declare their failure
contracts in `entelia-sel`); interrupting a thread-mode activation that holds the GIL in C code
(process mode is the answer to that case).
