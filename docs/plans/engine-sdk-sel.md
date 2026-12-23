# Engine, SDK and SEL: one plan

**Status:** approved through step 4 of §5 (the prototype code review), 2026-12-17, with five corrections, which are in this text (revision 4). No SEL package moves and no final branch is merged before that review. Details of the SDK interface: [`sdk-interface.md`](sdk-interface.md) (revision 8, approved). The executors' code in
[`sdk-sel-executors.md`](sdk-sel-executors.md) §2–§5 is replaced by §4 here.

## 1. Who answers for what

| Layer | Answers for | Never knows |
|---|---|---|
| **Engine kernel** | the cycle: dispatch, commit, and who can run after it; each legal execution applied once, atomically | the scheduling policy, HTTP, programs |
| **Engine modules** | what the kernel calls: who is next, leases, credentials, inputs and outputs, checkpoints | control states, SEL messages |
| **SDK** | a program becomes legal executions; nothing is lost between them | Registry, Tool, Agent |
| **SEL** | what each executor promises others (Formal's SEL contracts) | how the Engine stores it |

### 1.1 Rules for the whole work

1. Formal v0.1.2, the Store schema (9) and the Worker API are not changed without approval.
2. Restructuring the Engine changes no answer, refusal, journal record or state.
3. Only the kernel directs changes of logical state.
4. Splitting write traits splits no transaction.
5. The faster scheduler keeps `fair`'s rule of who is eligible.
6. A commit of unknown outcome is settled, or sent again as the **same request**; never computed again.
7. An ignored input is a broken protocol in an **applied** commit, not a refused one.
8. Registry keeps who may stop it, and its same-commit duties.
9. Tool fencing and unknown effects are proven with real Workers and the real ledger.
10. No SEL package moves before the prototypes, the Agent included, pass your review.

---

## 2. Engine

### 2.1 The idea

The Engine does two things, for ever:

1. **Dispatch:** choose an executor that can run; give a Worker the right to it and its view.
2. **Commit:** take the execution the Worker computed, apply it, and work out which executors that lets run.

**The kernel runs this cycle.** Modules give it policy (who is next, how long a right lives) and mechanism (legality,
realization). The Store keeps the result, atomically. The Worker computes; the kernel never calls a program.

### 2.2 What is wrong now (checked in our branch)

| | Found |
|---|---|
| E1 | `engine/mod.rs` is 1,994 lines, and holds the cycle together with everything that serves it |
| E2 | Any of it can write anything: one `WriteTx` trait has every write |
| E3 | `commit()` writes a due checkpoint before it answers |
| E4 | `Fair` reads one candidate per exposed executor, plus one, on every unnamed acquire |
| E5 | "End a right, and offer its executor again" is written out separately in revoke, in both credential disables and in expiry |

Kept, because it is right: pull by Workers; legality checked before the write transaction; only touched executors are updated
after a commit; expiry and revoke check the right's id again inside the transaction; group commit; several Engines on one
Store; a lost notice costs one re-check (1 s by default), never a right.

### 2.3 Parts

```
kernel/
  mod.rs               Engine: the public operations
  dispatch.rs          acquire: candidate -> checks -> right -> view
  commit.rs            the pipeline of §2.5
  execution_state.rs   Executable and Offerable: the only place that works them out
  rights.rs            release, revoke; the one function that ends a right
  history.rs           restore, forget, outcome, replay
execution/             legality.rs  realization.rs  resources.rs      moved, not changed
scheduler/             the trait, fair.rs, test policies
workers/               credentials.rs  leases.rs                      identity, classes, heartbeat, expiry
external/              exposures.rs  inputs.rs  outputs.rs
maintenance/           checkpoints.rs  verification.rs
inspection.rs          reads only
store.rs  notify.rs  encoding.rs  value.rs  clock.rs
```

| Part | Decides | Never |
|---|---|---|
| kernel | whether a right is issued, a commit applied, an executor Executable | the order among executors |
| scheduler | the order, and from when | issues a right, changes state |
| workers | who a Worker is, what it may run, when its lease is over | ends a right itself: it asks `kernel/rights` |
| external | delivery and tracking of inputs and outputs | what they mean |
| maintenance | when to checkpoint | changes logical state |
| server | transport | any of the above |

### 2.4 States of an executor

Separate facts, never one status field. An executor can be held and Executable at once, or held and not Executable after an empty commit.

| Fact | Meaning | Owner |
|---|---|---|
| Live | it exists | kernel |
| Executable | its context is not the one it declared finished | kernel |
| Right held | a Worker has the right | kernel |
| Offerable | Executable and no right held | kernel, derived |
| Eligible | Offerable, its time has come, and the Worker may run its class | scheduler |
| Running | the Worker is computing | the Worker; the Engine does not know |

A program's phase, turn or pending calls are its own data and appear nowhere here.

### 2.5 Commit

```
before            legality of the steps against the right's view (reused only if right, count and view are still the same)
┌ one Store transaction ───────────────────────────────────────────────────────────┐
│ 1 workers      credential still enabled                                          │
│ 2 kernel       the right and its count; its lease not over (workers); legality   │
│ 3 execution    realize: new state, created, touched, ended                       │
│ 4 kernel       journal, right and view forward, Executable of actor and touched  │
│ 5 external     inputs taken                                                      │
│ 6 scheduler    told, in order, what became Offerable                             │
│ 7 kernel       receipt                                                           │
└──────────────────────────────────────────────────────────────────────────────────┘
after             answer the Worker · notify · checkpoint elsewhere
```

`realize` already returns `steps`, `rho`, `touched`, `children`, `ended`. That is the interface; nothing new is invented.

### 2.6 Where this differs from the review

| Review | Here | Why |
|---|---|---|
| Credentials checked before the transaction | inside it | a disable must refuse every commit that comes after it |
| Scheduler has `eligible(...) -> bool` | it writes a **time**, at events | a yes/no question per candidate is the cost we are removing (E4). Classes are already an index |
| Worker manager *requests* a revoke | yes, but **in the same transaction** | disabling a credential and ending its rights must not come apart; nor refusing an expired commit and ending that right |
| `updated_local_view` from realization | stays in commit | it comes from legality's result and the new names |
| Priority, rate limits, resource-aware | not now | the trait allows them; nobody needs them yet. Choice by class exists |
| Inspection under maintenance | its own file | it writes nothing |

### 2.7 The compiler keeps the lines

| Write trait | Covers | Given to |
|---|---|---|
| `LogicalWrite` | state, declaration, channels, rights, journal, receipts | kernel, execution |
| `OfferWrite` | order, time, policy state; not the executor's row | scheduler's caller |
| `WorkerWrite` | credentials; **only the expiry** of a right's lease | workers |
| `ExternalWrite` | exposures, inputs, outputs | external |
| `CheckpointWrite` | checkpoints: derived data, used only to recover | maintenance |

Methods are as narrow as the duty. Today a heartbeat rewrites the whole right (`put_right`), and offer data is written with
the executor's state (`put_executor`). They become:

```rust
fn renew_lease(&mut self, executor: &Cre, x: u64, expires: u64) -> ...;   // owner, count and view cannot be touched
fn put_offer(&mut self, executor: &Cre, offer: &OfferMeta) -> ...;        // private data cannot be touched
```

Five traits, no more. The kernel alone opens a transaction with all of them, and passes each module only its own. A module that tries to change
logical state does not compile. One crate; the SQLite schema stays.

### 2.8 Scheduling and wakeups

The policy works out *from when* an executor may be chosen at the events that can change it: offerable, touched, input
submitted, exposure changed, restored. The Store's existing index then lists only those whose time has come, and an acquire reads a
fixed number. `fair`'s rule is unchanged, retry delay included. (Changed later, by the review of 2026-12-17: the idle interval
holds only after a release without a hint, so unfinished work never waits for it. `docs/spec/scheduler.md` §3.)

These stay separate conditions; only their result is one time:

| Condition | Effect, as in today's `fair` |
|---|---|
| Retry delay a Worker asked for | holds until it has passed, **even if an input arrives** |
| Exposed and idle | from the last acquire plus the idle interval |
| Exposed with a pending input, touched, or never acquired | at once, unless a retry delay holds |
| Worker's classes | not a time: the index by class |

**Many due at once.** Today one acquire clears all due delays, whatever their class. That is kept unless measurement shows
10,000 at once to be too slow. If it must be bounded: an acquire answers "nothing" only when nothing is due, so due
executors of one class do not hide those of another.

A due time makes no notice; waiting acquires find it at
their re-check, as today.

The kernel checks whatever the scheduler picks. A wrong or stale pick gives no right.

### 2.9 Checkpoints

A commit only reports that one is due. One thread in the server writes it; many requests are one. It is dropped if a
restore or forget came between (generation and position compared). Failures are counted, shown, retried. Corruption stops
the server.

### 2.10 The contract with the Worker

Settled and written into `worker.md` and `sdk.md` **before** Engine and SDK work go on side by side.

**Names.** The Worker names its allocations canonically and computes its own next view. The Engine's view is the authority where they differ; a difference is a defect.

**Outcome of a commit.**

| Engine says | It means | The Worker |
|---|---|---|
| applied | applied | goes on from the new view |
| refused, for a reason | not applied | ends the activation; the program sees an error |
| unavailable | not applied | sends the same request again |
| unknown, or no answer | either | asks for the outcome by right and count |
| → applied | applied | goes on |
| → not applied, right still held | not applied | sends the same request again |
| → not applied, right gone | never will be | ends the activation |
| → rolled back | applied, then undone by a restore | ends the activation |
| → beyond retention | not answerable | ends it; success or failure is **not** guessed |
| right lost | this commit not applied | ends the activation; if an earlier try had no answer, asks for the outcome first |

**The same request** is the same right, count, steps and input ids: the same bytes. The Worker does this today; it becomes a rule with a test.
The program is never run again to make the commit again: it might choose differently.

**`@on_refusal`** runs only for a commit the Worker itself found too large and **never sent**. So nothing of it is applied. It starts from the
last committed state, in the same activation. It never runs after an unknown outcome. Tests: everything committed earlier in the
activation is still there, and everything since (state, sends, reads, allocations, defers, accepted inputs) is gone.

**Leases.** The Worker renews; if it cannot for a whole lease, it treats the right as lost.

**Inputs.** From the commit code, an id is ignored if it was already taken, belongs to another executor, is fenced to another
generation, or is listed with an **empty commit** (which takes no input). A right does not outlive a restore. So a Worker that
lists only ids it received under this right, each once, with a commit that has steps, should never get one back. A test must confirm it.

If it happens all the same, the commit **is applied** and the protocol was broken:

- the activation ends with its own error, reported with the ids, executor and record;
- the commit is not counted as failed and the work is not repeated;
- a later activation starts from the committed state, as always.

The Engine is not changed for this. It tracks ids, not what a program did with them.

### 2.11 Phases

| | Work | Passes when |
|---|---|---|
| **E-A** | Baseline: fixed command sequences with a fixed clock, recorded on today's Engine: answers, refusals, journal, state, rights, offer order. Benchmarks | the record replays identically on today's Engine |
| **E-B** | Files and kernel; `end a right` written once | **identical** to the record; all Engine tests |
| **E-C** | Write traits | the same, and a test that a module writing logical state does not compile |
| **E-D** | Scheduling by time (§2.8) | same eligible set as the old rule in a random model test (below); acquire cost flat at 100, 1,000, 10,000 exposed |
| **E-E** | Checkpoint out of the answer (§2.9) | a held-back checkpoint delays no commit; restore, forget, checkpoint and revoke at once stay correct |
| **E-F** | Measure the view in commit answers, by size | numbers; a change only by a later decision |

**E-D's comparison covers:** 10,000 executors due at once; several executor classes with Workers of different classes; work that never
stops arriving; an input during a retry delay; all offers rebuilt by a restore; several Engines on one Store. In each, every
eligible executor is acquired after finitely many acquires, **provided that** Workers whose classes include its own keep acquiring, their acquires
succeed, the clock advances, and it stays eligible. Nothing is claimed without them.

The mutation script names `engine/mod.rs`; it moves with the code, and every mutation must still apply and be caught.

### 2.12 Gates

| Gate | Shown by |
|---|---|
| K-01 transitions as in Formal; K-14 replay and faults | 100,000-command replay, mutation and fault tests, thresholds unchanged |
| K-02 logical state only in a Store transaction; K-13 outside I/O apart | write traits |
| K-03 Executable, Offerable, Eligible apart | `execution_state.rs` the only writer; model test |
| K-04 view fixed over many commits; K-05 atomic; K-06 arrivals kept | existing tests and oracle |
| K-07 Worker lost, lease over | kill tests; an old timeout never ends a newer right |
| K-08 another scheduler, same meaning | the suites under `random` too |
| K-09 checkpoint; K-10 acquire | E-E, E-D |
| K-11 SDK knows no internals | the SDK uses only the Worker API |
| K-12 another Store possible | the Store conformance suite, extended by the new methods |
| K-15 speed | old limits, plus Workers 1–64, Engines 1 and 3, commits per activation 1–64: commits/s, CPU per commit, p95, p99, bytes |

---

## 3. SDK

Revision 8 is fixed. No new hook, decorator or effect API.

| | To finish |
|---|---|
| S1 | Tests T-07, T-08, T-09 |
| S2 | `dict[Endpoint, V]` in states, with one text form per endpoint (SEL needs it in three places) |
| S3 | State in the spec: `ctx.commit()` with nothing pending makes no commit; only a plain return makes the empty one |
| S4 | Inputs as in §2.10 |
| S5 | Remove the old effect API, reservations, `compute_ms`, `effect_timeout_ms` and their Worker states; one time limit per activation |
| S6 | `raw` and `standard` in the spec's module table (one test fails until then) |
| S7 | Remove the old declarative interface, **after** SEL has moved off it; no compatibility layer |

The contract with the Engine (§2.10) comes first.

Proof: T-01…T-12 in process and, where they concern the Engine, on the real one, in threads and processes.

---

## 4. SEL

### 4.1 Rule for every executor

A handler runs in the commit that reads the message. So Formal's "in the same commit" must hold whatever arrives with it.

> **Handlers note what was read. The state function acts. Nothing a message does can end the commit early.**

Shared code (`keyed.py`) is plain functions and records, in four separate parts: what we asked, what we owe, what a
server may forget, channels that came back. Each program calls them; none is hidden in the SDK.

### 4.2 Registry

```python
@handle(P.Stop)
def on_stop(self, ctx, m):
    if ctx.via not in ctx.state.admins:     # only an admin may; as today
        return ctx.defer()
    ctx.state.stopping = True               # data; it ends nothing

def asked(self, ctx, job):                  # every request comes through here
    ...
    if op in CHANGES and any(j.req["op"] in CHANGES for j in s.now):
        return ctx.defer()                  # a second change is not read in this commit
    s.now.append(job)

@state(Phase.OPEN)
def serve(self, ctx):
    s = ctx.state
    # 1. what belongs to the commit that read it
    self.send_answers(ctx)
    for a in s.upstream: self.pass_on(ctx, a.job, a.out)
    for job in sorted(s.now, key=order): self.perform(ctx, job)    # lookups, then ONE change, then lists
    s.upstream, s.now = [], []
    ctx.commit()
    # 2. what is judged by the committed record
    for job in s.later: self.perform(ctx, job)                     # members, migration
    ...
    self.release_keys(ctx); self.close_returned(ctx)
    if s.stopping and self.finished(ctx): self.give_back(ctx); ctx.enter(Phase.ENDED)
```

- Lookups and forwards are judged by the table as observed, lists by the table as left, so the order is the contract.
- One change per commit, enforced **where it is admitted**. A second stays unread, so it is never read now and done later. The number of requests read at once is bounded.
- `Stop` through an end that is not an admin's changes nothing. (The check was in the draft's code and missing in this plan.)
- `now` and `upstream` are empty in every committed state. That makes the rule checkable from history.
- Moving a member to another registry is included.

### 4.3 Channels

**The rule is each program's:** an endpoint is kept as long as the program may still use it or owes something through it. The program says
so in one function, `needs(state)`. Scanning the state is the safety net, not the rule: a channel is closed only if
it is returned, has nothing unread, is not in `needs`, **and** the scan finds it nowhere unexpected.

| Where an endpoint may stand | Counts as needed |
|---|---|
| A field of type `Endpoint`, or a key of `dict[Endpoint, …]` | yes |
| A request or answer not finished yet, reference inside a plain dict included | yes |
| A field declared as history: transcript, finished records, released keys | no |
| Anything else in a plain dict with the form of an endpoint reference | yes: kept, never guessed away |
| A reference hidden in text or bytes | not found, so not allowed: such a field must be typed |

A field may be declared history only if the program never sends, transfers or answers through an endpoint it reads
there. A test checks this: with those endpoints closed, the program behaves the same. Keeping too much is bounded and shows up in N10;
closing too early loses a capability.

### 4.4 Tool

| Rule | |
|---|---|
| Stored = sent | the answer is cut to size first, then stored, then sent |
| `DONE` | Formal's `done`; forgotten on release or when its channel closes |
| `INTENT`, `UNCERTAIN` | both Formal's `intent`: may have happened. Never removed. `UNCERTAIN` only adds that the caller was told |
| Released key | refused, never run |

**Two kinds of operation:**

| | External call | Operation on its own state and channels |
|---|---|---|
| Effect | outside the Engine | only in the commit |
| In a non-repeatable Tool | intent committed → reserved in the ledger → called → result stored | intent committed → done and stored in the next commit |
| Found intent of an earlier activation | never called again; answered `uncertain` | **simply done now**: its commit did not happen, so nothing did |
| Ledger | yes | no |
| In other Tools | one commit | one commit |

Formal asks for the intent in both columns, since a Tool has one effect class. It does not ask for `uncertain`.

**Three different things:**

| | What it does | What it does not do |
|---|---|---|
| **Idempotency** (the service's) | a repeated call has no second effect | stop a call from starting after the right ended |
| **Durable reservation** (our ledger) | a call is started by one attempt only, and by none after "unsettled" | stop an attempt that has already reserved |
| **Fencing** (the service's) | the service refuses a call made under an old token | exist for most services |

**The case to look at.** 1. The old Worker reserves the call. 2. Its right ends: by **lease expiry, revoke or restore**. 3. The new Worker
finds the intent, marks the call unsettled, answers `uncertain`. 4. The old Worker starts the call.

Nothing here makes step 4 impossible, in any of the three cases. The Worker checks its activation and its lease margin after the
reservation, right before the call; that makes the gap small, not zero: a process may be paused between the check and the first byte.

| | Under Formal's hypothesis H_NR | What the implementation gives without fencing |
|---|---|---|
| A Worker whose activation ended starts no call (H_NR 3) | assumed | **not guaranteed**; made unlikely |
| One start for each intent (H_NR 2), none by a later activation (H_NR 1, 4) | assumed | guaranteed, while the ledger is kept |
| The caller is never told that it did not happen when it may have | follows | guaranteed: `uncertain` |
| Nobody declares the call over while the old Worker could still start it | – | guaranteed: the ledger takes a deadline only once that Worker's process is known to be gone |
| Conformance to Formal's whole Tool contract | yes | **only for runs in which H_NR held**. Not claimed otherwise |

The journal's side (records, answers, intents) conforms either way, and that is what the contract checkers judge. They cannot see
H_NR; reports say so.

The test runs all four steps for expiry, revoke and restore, with the old Worker paused between 1 and 4, and records whether the late call started.

**Unresolved records are never deleted to save room.** Bounds come from removing **settled** records (released key, closed channel), from admission (at
its limit of unresolved intents, a Tool takes no new non-repeatable call; it refuses, and says why), and from resolving (a user or
the service says what happened; then it is settled).

### 4.5 Agent

- The control state is the conversation's. Work and subagents are tables, moved on in **every** control state, `CLOSING` included, until settled.
- A late result keeps its own turn's number and changes nothing in the present one.
- An effect of unknown outcome is told with the next answer, the one to `close` included.
- The inbox is in the order of **acceptance**. Order of sending needs a sequence number in the Session's protocol.
- It commits only when something moved.

### 4.6 Proof

| | Criterion | Test |
|---|---|---|
| N01–N03 | same-commit duties; any order of request and Stop; admin, member, forward records agree | every order, a crash after every commit, SEL's contract checkers |
| N04–N06 | no run after release; stored = sent; unknown effects kept and resolvable | Worker killed at each step, and §4.4's four steps, with the real ledger |
| N07–N08 | Stop and Close at every subagent step, then a new turn; late results | each step × each message |
| N09–N10 | no needed channel closed; state, calls and settled records bounded; unresolved ones kept, and limited by admission | long runs, sizes watched |
| N11 | goes on on another Worker | process Workers, real Engine |
| N12 | real journal passes SEL's contract checkers | checkers unchanged; a small projection tells them which new field is which Formal record |

---

## 5. Order

| | Work | Ends with |
|---|---|---|
| **0** | This plan | **your go** |
| **1** | Contract between Worker and Engine (§2.10) in the specs; Engine baseline (E-A) | tests for each line of it; a recorded baseline |
| **2a** | Engine E-B, E-C: kernel, write traits | identical to the recorded baseline |
| **2b** | Engine E-D to E-F: scheduling, checkpoint, measurements | numbers before and after |
| **2c** | SDK S1–S6 (beside 2a and 2b; §2.10 is fixed for both) | T-01…T-12 |
| **3** | Registry, Tool, Agent prototypes on the new Engine and SDK | N01–N12, one real-model run |
| **4** | **Your code review** | go or changes |
| **5** | SEL moves: core, then services, then Agent; S7 | each package's tests |
| **6** | One full gate on the final revision, then the merge | evidence report |

Not in this plan: the app, installers, Kubernetes, releases, the 72-hour run.

## 6. What exists today

| | State |
|---|---|
| Engine | E-A to E-F done on `feature/engine-kernel`. Formal, schema 9 and the Worker API are unchanged. Measurements: that branch's `docs/measurements/engine-kernel.md` |
| SDK | S1 to S6 done on `feature/sdk-interface`: `raw` and `standard`, the old effect API removed. S7 (the old program API, the public names of `entelia`) comes with the SEL move |
| SEL | the Registry, Tool, Agent and Model prototypes on `feature/sdk-look`; no package moved. Evidence and limits: [`sdk-sel-executors.md`](sdk-sel-executors.md) |
| Review of 2026-12-17 | Architecture approved; SEL may move once unfinished work no longer waits for the idle interval, and no Agent ends with unknown effects untold: both done. Both proposals of [`sel-effects-next.md`](sel-effects-next.md) approved. **No merge** before the final checks and the performance limits pass |
| Performance limits | 16 Workers with one Engine pass again since `25938f6`: SQLite compiled kept statements again and again (that branch's `docs/measurements/engine-kernel.md`). One Worker is within the disk's noise of its limit. The final check is still to run |
| Not run | the full gate of step 6, in particular the replay of 100,000 commands |

## 7. Decisions

| | Decision | Recommended by the review and by us |
|---|---|---|
| D1 | Engine before the SEL prototypes are finished | yes |
| D2 | Split the Store's write trait, not only the files | yes |
| D3 | An ignored input is an error | yes, as a broken protocol in an applied commit (§2.10) |
| D4 | Smaller commit answer | after measuring |
