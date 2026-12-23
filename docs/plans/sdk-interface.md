# The SDK: execution model and interface

Status: **the basis of the design, revision 8; a prototype exists and is not merged.** The real SEL executors on it, and the steps, are in
[`sdk-sel-executors.md`](sdk-sel-executors.md). Names are those of Formal's
[`TERMINOLOGY.md`](https://github.com/adventibus/entelia-formal/blob/develop/TERMINOLOGY.md) (`develop` at `7563778`). Its Lean code is the same as
at the frozen `1912d7b` in all 216 files, comments aside (compared), so only names and text differ. Also checked against the SDK at `37e0470` and
SEL at `46860c7`, by reading, and by small probes where "tested" is said. Formal, the Engine's API and existing encodings do not change.

**The SDK invents no execution semantics. It implements two things Formal already defines:**

| Level | Implements |
|---|---|
| `entelia.raw` | the [execution contract](https://github.com/adventibus/entelia-formal/blob/develop/spec/cem.md#the-execution-contract) of the Concrete Execution Model |
| `entelia` | the [Standard Program Model](https://github.com/adventibus/entelia-formal/blob/develop/spec/core.md#standard-program-model), as natural Python |

Fixed principles:

1. The raw SDK implements the execution contract as directly as possible.
2. The Executor SDK implements the Standard Program Model as a natural Python interface.
3. All durable execution state is in the executor's committed state.
4. Interaction between executors is expressed with channels and endpoints.
5. Developers write their program; the SDK builds the execution and translates.
6. What a program does outside Entelia is ordinary Python. The SDK neither wraps nor classifies it (§6).

> `StandardExecutor` is a stateless implementation of the raw `Executor` interface. It executes one control state per
> activation, allows explicit intermediate commits, and resumes exclusively from committed state.

One control state per activation is this SDK's policy. Formal allows it and does not require it.

An executor does not wait. It is a durable entity that runs when there is something to do.

## 1. The idea

```python
ctx.state.status = Status.WAITING
ctx.send(service, Request(key, what))
ctx.commit()
```

As with an ORM, a program changes its durable object and commits. Unlike an ORM, **creating, connecting and messaging
other executors, and handing over capabilities, are changes of the same kind in the same commit.** Either the state says
"waiting" and the request is sent, or neither.

| | |
|---|---|
| `ctx.state` | the executor's own durable state |
| `ctx.view` | what it observed: messages, and the endpoints it owns |
| `ctx.send(endpoint, message)` | asks or tells another executor: a compute and a write |
| `ctx.spawn(Type, state)` | a new executor that lives, runs and recovers by itself; returns an endpoint to it |
| `ctx.duplicate(endpoint)` | a new channel to whoever owns the other end of this one |
| `ctx.transfer(endpoint, via=other)` | gives a capability to whoever owns the other end of `other` |
| `ctx.close(channel)` | removes a channel whose two endpoints it owns, with nothing unread |
| `ctx.commit()` | all of it, atomically; then goes on |

There is no way to read or change another executor's state. There is no primitive for a call, a future or a join: these
are state and messages (§2).

## 2. Interaction: what a real program looks like

An Agent whose model, tools, person and subagents are executors of their own. The sketch is complete in structure;
message classes and text handling are left out.

```python
class Work(State):                              # one piece of work asked of someone else
    name: str
    arguments: dict
    status: Status = Status.NEW                 # NEW, ASKED, APPROVED, SENT, DONE
    to: Endpoint | None = None
    result: dict | None = None

class AgentState(State):
    phase: Phase                                # IDLE, REASON, MODEL, ACT, REPLY
    model: Endpoint
    person: Endpoint
    tools: dict[str, Endpoint]
    caller: Endpoint | None = None
    history: list[dict] = []
    next_key: int = 0
    model_call: int | None = None
    work: dict[int, Work] = {}
```

**Ask the model and stop.** The request, its key and the new state are one commit. No Worker is held meanwhile.

```python
@state(Phase.REASON)
def reason(self, ctx):
    s = ctx.state
    s.model_call = self.new_key(s)
    ctx.send(s.model, ModelRequest(s.model_call, s.history))
    ctx.enter(Phase.MODEL)                 # MODEL has no function: only a message moves it on

@handle(ModelResult)
def model_result(self, ctx, message):
    s = ctx.state
    if ctx.via != s.model or message.key != s.model_call:
        return                                  # stale or a duplicate: read and dropped
    s.model_call = None
    s.history.append(message.answer)
    for call in message.calls:
        s.work[self.new_key(s)] = Work(call.name, call.arguments)
    ctx.enter(Phase.ACT if message.calls else Phase.REPLY)
```

**Independent pieces of work**, each with its own durable status. One place starts them and one decides that they are done.

```python
@state(Phase.ACT)
def act(self, ctx):
    s = ctx.state
    for key, w in s.work.items():
        if w.status in (Status.NEW, Status.APPROVED):
            self.start(ctx, key, w)
            ctx.commit()                        # after a crash, none is started twice
    if all(w.status is Status.DONE for w in s.work.values()):
        self.collect(ctx)                       # results into history, returned channels closed
        ctx.enter(Phase.REASON)

def start(self, ctx, key, w):
    s = ctx.state
    if w.name in self.RISKY and w.status is Status.NEW:
        ctx.send(s.person, Ask(key, w.name, w.arguments))
        w.status = Status.ASKED                 # for a minute or a month
    elif w.name == "delegate":
        w.to = self.delegate(ctx, key, w)
        w.status = Status.SENT
    elif w.name in s.tools:
        w.to = s.tools[w.name]
        ctx.send(w.to, WorkRequest(key, w.arguments))
        w.status = Status.SENT
    else:
        w.result, w.status = {"error": "no such tool"}, Status.DONE

@handle(WorkResult)                             # from a tool or a subagent: the same protocol
def work_result(self, ctx, message):
    w = ctx.state.work.get(message.key)
    if w is None or w.status is not Status.SENT or ctx.via != w.to:
        return
    w.result, w.status = message.result, Status.DONE    # "uncertain" is a result and is kept as one
```

**A subagent with only what it needs.** One commit creates it, gives it a channel of its own to the workspace, and tells it
what to do. From then on it exists whatever happens to the parent or its Worker.

```python
def delegate(self, ctx, key, w):
    child = ctx.spawn(Subagent)
    files = ctx.duplicate(ctx.state.tools["workspace"])       # a new channel to the Workspace
    ctx.transfer(files, via=child)                          # the child's, no longer ours
    ctx.send(child, Task(key, w.arguments["task"], workspace=files))
    return child

class Subagent(StandardExecutor[SubagentState]):
    @handle(Task)
    def task(self, ctx, message):
        s = ctx.state
        s.parent, s.key, s.task, s.files = ctx.via, message.key, message.task, message.workspace
        ctx.enter(Phase.REASON)
    ...
    @state(Phase.REPLY)
    def reply(self, ctx):
        s = ctx.state
        ctx.send(s.parent, WorkResult(s.key, s.answer))
        ctx.transfer(s.files, via=s.files)                  # each goes to the owner of the other end (tested)
        ctx.transfer(s.parent, via=s.parent)
        ctx.enter(Phase.ENDING)

    @state(Phase.ENDING)
    def ending(self, ctx):
        if not ctx.view.endpoints:
            ctx.terminate()
```

Four things the sketch shows:

- **A stale or duplicate answer is dropped, not deferred.** The key is recorded in the commit that sends the request, so an
  answer is never early. A deferred message stays unread, is sent with every activation, and **a channel with an
  unread message cannot be closed** (tested): the executor could never end. `defer` is for what will be wanted later,
  such as a new request while a turn runs.
- **Phases are for the turn, a table is for concurrent work.** An approval, two tools and a subagent may be open at
  once. SEL's Agent is already so: its phases are Initializing, Idle, Working and Closing.
- **An executor does one thing at a time.** Two calls to the same Tool executor run one after the other, and one Model executor
  serves one inference at a time. Parallel work needs several executors. Waiting Agents hold no Worker; a
  running inference holds one.
- Attenuation is the service's: a new channel to the Workspace means what the Workspace makes it mean.

### 2.1 Requests and replies

Key, outstanding table, matching, dropping strays: every client needs these, and they follow a protocol. SEL's has more in it, the echo of
the request and the release of settled keys. So it is **not in the SDK**: SEL offers it as an ordinary record and shared
handlers on top of §1. The prototypes are first written out as above. What then repeats in Registry, Tool and
Agent becomes that shared part.

### 2.2 What the state must be able to hold

`dict[int, Work]` and `set[str]` are refused today; `dict[str, Work]`, `list[Work]` and `dict[str, Endpoint]` work (tested). Integer keys
and sets are added, with one canonical encoding each. No existing encoding changes.

## 3. Two levels

| Import | Contains |
|---|---|
| `entelia.raw` | the Engine's API, Formal's operations, the raw `Executor` |
| `entelia` | `StandardExecutor` and what its programs use |
| `entelia.testing` | running executors in-process, without a server |
| `entelia._internal` | everything else |

`entelia` uses `entelia.raw`, which uses the Engine's public API; never the other way, and a test checks it. One `Worker` runs
any `Executor`.

**`entelia.raw`**: `Client`, `Executor`, `Activation`, `LocalView`, `Execution`, and the eight primitive steps `Compute`, `Read`, `Write`, `Spawn`,
`Duplicate`, `Transfer`, `Close`, `Terminate`. `Client` is one request per method, with no retry, as today.

```python
class Executor(ABC):
    type: str
    @abstractmethod
    def execute(self, activation: Activation) -> None: ...

class Activation:
    view: LocalView             # data, owned endpoints, their incoming payloads; nothing else
    right_id: RightId
    commit_count: int
    inputs: Sequence[ExternalInput]
    def commit(self, execution: Execution) -> None: ...
```

- A commit advances `view` by the execution itself, and `commit_count` by one. **There is no new observation in an activation**: arrivals, and
  endpoints received since, are seen by the next one. `commit` returns only once the commit is applied.
- The empty `Execution` is the empty commit: the program is done on its present context. It does not give the right back.
- Returning from `execute` releases. A release does not say that the program is done.
- The right id, the commit count and the external inputs are **not part of the local view**. The first two are for canonical channel names; a program must not decide by
  them. Inputs are the program's nondeterminism, and are acknowledged only after the commit that contains them.
- The class defines an executor type and its program. An instance is not an executor and keeps nothing from one activation to the next.

### 3.1 Who answers for what

| | Engine | Worker and raw SDK | Executor SDK | Developer |
|---|---|---|---|---|
| the right, the commit count | checks | keep | – | – |
| an execution is legal on the local view | checks | check before sending | builds only such | – |
| a commit is atomic, durable, applied at most once | guarantees | go on by its result | – | – |
| the type is decoded, its program chosen | – | yes | – | – |
| after a commit the data are a state of the same type | – | – | yes: the final compute | – |
| a spawned executor starts in an initial state of its type | – | – | checks when its program is installed here | otherwise |
| a message is read and handled in one commit, or not at all | – | – | yes | – |
| an empty commit only when the program allows it | – | – | makes it by the contract of §4.2 | **keeps that contract** |
| what is called outside Entelia, and whether it may be repeated | – | – | – | **yes** (§6) |
| what the program means, and that each committed state can be resumed | – | – | a test for it (§5) | **yes** |

The Engine guarantees legality. That the program means the right thing, it cannot check.

## 4. Level 2: one activation

```python
class StandardExecutor(Executor):
    def execute(self, activation):
        self.handle_messages(activation)        # each observed message once
        self.run_control_state(activation)      # once, if it has a function
```

| Entry point | For |
|---|---|
| `@handle(MessageType)` | an observed message of that type |
| `@handle()` | an observed message without a typed handler |
| `@on_input(InputType)` | an external input |
| `@state(S)`, or `@state` without control states | the computation of control state `S`; **a state need not have one** |
| `@on_refusal`, optional | a commit that cannot succeed by retrying |

### 4.1 How a function ends

| | Handler | State function |
|---|---|---|
| returns | the message is accepted: read, and the state change kept | what is not yet committed is committed; the activation ends |
| `ctx.enter(S)` | the same, and the control state becomes `S` | the same, and the control state becomes `S` |
| `ctx.defer()` | the message is not read, changes are dropped | – |
| `ctx.terminate()` | – | the executor ends (§7) |
| `ctx.commit()` | – | commits and **goes on** |

- `enter(S)` ends the computation whatever `S` is: what was done is committed, and the activation ends. Entering the present control state is the same as
  returning: with nothing done there is nothing to commit, and the executor rests until something changes (§4.2).
- `complete()` and `wait()` do not exist. Returning says the first; the second is not something an executor does.
- **The state is final** when the function returns, or at `enter` or `terminate`: a change of the object after one of these two is an error. At `commit()` it is what it is then.
- A `ctx` is over once its function has returned. A state object kept from an earlier activation is nobody's: the next one gets a new object from what is committed.
- After `enter`, `defer` or `terminate`, any further use of `ctx` raises. So forgetting to return after `defer()` fails
  loudly, rather than accepting the message. `return ctx.defer()` is fine; returning any other value is an error.
- `enter` in a handler ends the handling: the runtime commits, and the activation ends.
- **Handlers run in every control state.** One that applies only in some must check `ctx.control` and defer otherwise.
- The control field cannot be assigned.

### 4.2 Empty commit: what a plain return says

That a function changed nothing does not prove that nothing is left to do. Only the program knows that. So it is a contract, which every state function
keeps:

> **A state function that returns without having changed anything says: on this view there is nothing to do; do not run me again until it changes.**

That is the program's `Rest` relation in Formal. The runtime makes the empty commit, then releases, when

1. the control state's function ran from its first line on the present local view and returned so, or the control state has no function; and
2. every message left was deferred on that same view, or none is left.

Otherwise it only releases, and the executor is activated again.

| Case | |
|---|---|
| `REASON` sends and enters `MODEL`, no message left | empty commit: `MODEL` has no function |
| `ACT` runs for an answer that is not the last, sends nothing | the answer is committed, then the empty commit |
| `ACT` sent something | release; the next activation finds nothing to do, then the empty commit |
| a message was deferred, then the state, an endpoint or another message changed | release; the message is offered again |

**The contract is broken by whatever lies outside the view:** a service that was asked and had nothing yet, a time not reached. Such a function says
`raise RetryLater(after_ms)`. An exception never leads to an empty commit.

**Tests** in `entelia.testing`, for every program:

- at each empty commit the function is run again on the same view, by a new instance; if it now changes something, the test fails;
- when nothing is executable and the program's contract is not met, it names the executors that are done and their control states;
- it lists the control states without a function, so that a forgotten one is seen.

The price is one short activation after a function that did something (§10).

**External inputs** do not change the context, so an executor that is done would not run for one. A program says in which states it takes them:

```python
def accepts_input(self, state) -> bool      # default: whether the program has an @on_input
```

Where it does, the activation releases and makes no empty commit. The default can only cost: such an executor is
looked at about once a minute when idle, as today.

### 4.3 What `ctx` offers

| | `HandlerContext` | `TransitionContext` |
|---|---|---|
| `state`, `control`, `view`, `owns` | yes | yes |
| `via`, `input_id` | yes | – |
| the operations of §1, `commit` | – | yes |

`ctx.view.endpoints`, `ctx.view.messages(endpoint=None, type=None)`, `ctx.view.has_message(type)` observe and consume nothing.

`entelia.current_activation()` gives the executor, right id, commit count, the time left and whether the right is known to be lost. It is for libraries and
logs, such as SEL's ledger and request timeouts; it is not part of `ctx`, and a program does not decide by it.

### 4.4 Handling

- A message's type is its tag and the tag's key. The typed handler gets it if it decodes; otherwise `@handle()` does. A typed handler
  that defers is final: the default one is not asked.
- `@handle()` gets `payload`, `tag` and `decode(Type)`. It so receives a known type without a handler, an unknown type and a malformed message.
- **Unhandled messages are kept**: the default `@handle()` defers. The SDK deletes nothing for want of a handler. Since such a message also
  keeps its channel from closing, a service should refuse or drop instead, as SEL does. The log names each kept type once.
- Handlers run on the view before the read, each seeing what the ones before changed, and all before the state function. The state never
  changes under running code.
- Messages are a multiset; the order of offering says nothing about arrival. Of two equal ones, one is taken.
- **Which messages are offered.** Every observed message is offered, until the accepted ones fill a third of a commit (the state function can then answer them in it). A deferred message takes no room, so however many are
  deferred, they keep no other from being offered. What was not reached stays unread, **no empty commit is made**, and a later activation offers it. The order
  starts at another place in each activation (by the right id). This is not a guarantee of fairness: under a flood that never ends, no bound is given for one message.
- A single message whose handling does not fit in a commit is a refusal (`@on_refusal`), not a silent wait.
- `@on_refusal` is called for one thing: **this executor's own next commit is too large** for its budget or the Engine, so trying again cannot help. Nothing of it was applied;
  the function starts from the last committed state. An exception of the program's own code never gets there, whatever its type (a `TooLarge` from another client it uses, say), nor does a commit
  whose outcome is not known: if an earlier attempt of it may still be applied, the activation ends instead.
- So **the first commit of a state function is always the first of its activation**, with the handled messages in it.

### 4.5 Shared handlers

Ordinary inheritance and mixins. The table is built once, when the class is created:

| Case | Result |
|---|---|
| a subclass handles a type its base handles | the subclass's handler; `super()` works |
| two unrelated bases handle the same type, or name an entry point alike | **error**, unless the class itself defines it |
| a method hides an inherited entry point without a decorator | **error** |
| two handled classes have the same tag | **error**: today each decodes the other's messages (tested) |
| assigning a state field that is not declared | **error**: today it is accepted and silently lost (tested) |

`Stop`, `Cancel` and the like are ordinary messages of SEL. A lost right or a stopping Worker ends an activation and never becomes a message.

## 5. Recovery

> **The state after every successful commit must be a valid starting point of a new activation.**

What is recovered is the committed state, never the run of a Python function. A `StandardExecutor` is a **resumable state machine**: a control state is a
computation that can be entered again, from committed state alone.

| | What it answers for |
|---|---|
| **Engine** | keeps the state and the channels as of the last commit; applies a commit whole or not at all; decides what is executable; grants, takes back and revokes rights. It never reads how far a computation is: that is data |
| **Worker, raw SDK** | runs an activation under its right and renews the lease; stops computing once the right is lost or it can no longer tell; gives the right back when it still can. It neither grants nor revokes one |
| **StandardExecutor** | runs one control state in one activation, with as many commits as the program makes; a later activation calls the same function from its first line |
| **Executor program** | from any state it committed, finds out what is left and does that. Effects outside follow a contract of their own (§6) |

**Ending an activation and ending a right are two things.** The Worker stops computing: the function returned, its budget is used up, an error, the right is lost.
The right ends in the Engine: given back by the Worker, or, if the Worker cannot (a crash, no network), by the lease's expiry, or by a revoke or restore.
Only after that is the executor offered again, with the state of its last commit and whatever arrived since.

One control state may take several activations (a crash, the budget, new messages), and nothing a program means may depend on how its commits fall into activations.

A state function starts at its first line. What it needs to go on must be in the state: a value chosen before a commit and used after it is
written first. Formal cannot demand this: a program is a relation, so a different choice after a crash conforms too. It guarantees that the state is kept, not that the work is resumed correctly.

**The test.** `entelia.testing` runs a system of executors undisturbed, then once per commit, stopping the Worker there and resuming with a
new instance. The program states what must hold of the final state, the messages sent and the calls made to outside services. Finishing is not enough.

**If the Engine's answer to a commit is lost**, ending the activation is always correct: the next one starts from what the Engine has, applied or not. To save that, the Worker asks for the
outcome by right id and commit count, and goes on when **everything** the answer said is known: not applied, and the same commit is sent again; or applied, without external inputs, and the view is the
one it computed (a test compares the two after every commit). Anything else ends the activation. Nothing is guessed, and no other commit takes its place.

`ctx.commit()` may not return: when the activation is over it ends the function, by an error derived from `BaseException`, so that `except
Exception` does not swallow it. `ctx.state` stays the same object across a commit.

## 6. The outside world

A Worker may call anything while it computes: a model, a library, a file system. Formal does not define what is external, and puts its correctness in a separate
contract of that program (*external implementation contracts*). So the SDK has nothing for it:

```python
class Model(StandardExecutor[ModelState]):
    @handle(ModelRequest)
    def receive(self, ctx, message):
        if ctx.control is not Phase.IDLE:
            return ctx.defer()                  # otherwise a second request would replace the first
        ctx.state.caller, ctx.state.request = ctx.via, message
        return ctx.enter(Phase.INFERENCE)

    @state(Phase.INFERENCE)
    def inference(self, ctx):
        ctx.state.response = llm.generate(ctx.state.request.messages)      # any library
        return ctx.enter(Phase.REPLY)

    @state(Phase.REPLY)
    def reply(self, ctx):
        ctx.send(ctx.state.caller, ModelResult(ctx.state.request.key, ctx.state.response))
        ctx.state.caller = ctx.state.request = ctx.state.response = None
        return ctx.enter(Phase.IDLE)
```

After a crash in `INFERENCE` the model is asked again. Whether that is acceptable is this executor's contract. Where it is not, state and commit suffice:

```python
@state(Phase.EXECUTE)
def execute_request(self, ctx):
    s = ctx.state
    if s.status is Status.STARTED:              # an earlier activation may have called
        s.status = Status.UNCERTAIN
        return ctx.enter(Phase.RECONCILE)
    s.status = Status.STARTED
    ctx.commit()                                # returns only when applied
    s.result = service.execute(s.request)
    s.status = Status.DONE
    return ctx.enter(Phase.REPLY)
```

A crash, a lost right, a limit or an unexpected exception after the commit leaves `STARTED`, so the call is not made twice. A restore of the Engine to before `STARTED` is not
covered: that needs the service's idempotency key or a record outside the Engine, which is SEL's ledger.

**What the runtime owes such code**, without knowing what it calls:

- `ctx.commit()` returns only when the commit is applied.
- With no handled message, no step and no change of the state since the last one, `ctx.commit()` makes **no commit** and goes on. Only the SDK makes the
  empty commit (*nothing to do until something changes*), at the end of an activation.
- An entry point must not have the name of one of the SDK's own methods, such as `run`: the class is refused.
- A used-up activation budget may end the activation at a commit, but not merely after its first. This is scheduling, so that a call is not left `STARTED` for a trivial reason. **It promises nothing
  about the call**: the hard deadline, a lost right, the size limit of a commit and a Worker's failure end the activation at any point.
- Time limits hold for all code alike. Today code outside `effect()` counts as the program's own computation and may be stopped as a defect of the program; that distinction goes. A
  type whose calls take longer than the default 10 minutes without a commit sets a longer limit.

### 6.1 What is removed

`effect`, `reserve`, `settle`, `EffectUncertain`, the reservations field and method, `repeatable`, `effect_timeout_ms`, `compute_ms` and the effect states in the Worker, the process
slots and the health report. The API exists only on this unmerged branch. **SEL never used it** (searched, at `46860c7` and in the uncommitted work): its intents are in its own state and its
ledger is its own library. So nothing has to be moved to SEL and no recovery is lost. What SEL's ledger reads from the runtime is in `current_activation()`.

## 7. Termination

Formal allows it only in an activation's first commit, when both endpoints of every observed channel were the executor's, and with no endpoint left at that point. `Read → Read → Close → Terminate` in one commit is
therefore legal.

```python
@state(Phase.ENDING)
def ending(self, ctx):
    if not ctx.view.closed:                 # another executor still owns the other end of a channel
        return
    for e in ctx.view.endpoints:
        if e.sign == "+":
            ctx.close(e)
    ctx.terminate()
```

- `ctx.terminate()` adds the Terminate step and nothing else. It closes nothing; `ctx.close()` is the program's.
- Other work may precede it in the same commit. The SDK checks the execution as a whole.
- Where it is not legal it raises `IllegalTermination`, nothing of that commit is applied, and it is **never put off** to a later activation.
- An open view cannot end in the activation that observed it, even if the last endpoint is transferred away: transfer, `enter(ENDING)`, terminate in the next.

## 8. Optional check of changes

`def check(self, before, after) -> bool`, `True` by default (`before` is `None` for an initial state), runs on every step before the commit. No program needs it. SEL
defines it: 118 of its 198 rules declare the changes they allow, the runtime refuses others today, and this keeps that protection.

## 9. Correspondence with the Standard Program Model

`P = (S, D, Init, T, H)`, with `Admit` and `Rest`:

| Formal | Here |
|---|---|
| control state `S`, durable data `D` | `control_field` and the other fields of the state class |
| `H`: an incoming event becomes a change of state, with no channel operation | `@handle`, `@on_input`; their `ctx` has no channel operations |
| `Admit` | a handler that returns; `defer()` is *deferred admission*: the message is not read |
| `T`: a program transition, a new state and channel operations | what a state function does **between two commits** |
| `Rest` | §4.2 |
| one commit: `H₁…H_k · T · F` | each commit separately: handler steps, at most one program transition, the final compute |
| the intended graph `R_h`, `R_t` | optional, through `check` (§8) |

So a state function with three commits makes three program transitions under one right. A commit with neither a handler step nor a transition is not made. Each row
has a translation test.

### 9.1 Names

They follow Formal's glossary: `Activation` at the raw level (a *context* is something else there), `right_id`, `commit_count`, `duplicate`, `transfer`, and `enter(S)`, since a *program
transition* is the work between two commits and not a change of control state. `class Executor` keeps its name although it defines a program; its documentation says so. Fields of the HTTP API and of
stored data (`comp`, `dup`, `xfer`) are names of their own version and stay.

## 10. Cost

From `docs/measurements/sdk-p0.md`, one run, debug Engine, counters: 1,876 commits/s with 20 commits per activation, 782 with one. A change of control state costs a release and
an acquire; so does the extra activation of §4.2. An Agent's turn is a handful of these beside inferences of seconds. A
program of many tiny states would feel it. The prototypes measure both.

## 11. The proof

**The Agent is the test of the interface.** Counter and Router show only that the basics work. It is written with a Model, two Tools, a Person and a
Subagent as separate executors, with scripted answers, and it speaks SEL's present `Call` and `Reply` messages, so that it also runs against SEL's existing
Model and Tool executors in one Engine.

| Scenario | Passes when |
|---|---|
| model inference | the Agent holds no right while the model works, and goes on from the answer |
| parallel tools | both hold a right at the same time |
| partial results | one answer is durable while the other is open; the turn goes on only after both |
| approval | asked, every Worker stopped, all started again, answered: it goes on |
| subagent | the parent's Worker is killed after the spawn; the child finishes, and its answer is taken |
| delegation | the child holds its own channel to the Workspace and nothing else of the parent's |
| crash | stopped after every commit of every executor: same contract, each request sent once |
| duplicate, stale and foreign answers | no effect, and the channel can still be closed |
| unknown effect | `uncertain` reaches the history as `uncertain` |
| concurrency | 1,000 Agents waiting, 4 Worker slots: none held, and any one resumes |
| ending | every channel returned and closed, every subagent gone |
| empty commits | the tests of §4.2 pass for every executor |

The rules of this document, each with a small test:

| | |
|---|---|
| T-01 | read, close and terminate in one first commit |
| T-02 | transferring the last endpoint of an open view and terminating is refused |
| T-03 | terminating in a second commit is refused |
| T-04 | `enter` of the present control state commits what was done and ends the activation; with nothing done it rests |
| T-05 | many deferred messages, and more accepted ones than fit, starve nobody and cause no empty commit |
| T-06 | `defer` and an exception leave neither a read nor a change |
| T-07 | a used-up budget does not end the activation merely after its first commit |
| T-08 | the hard deadline always does |
| T-09 | a lost answer to a commit: applied once; the function goes on, or a new activation does, correctly |
| T-10 | an external call recovers with state and commit alone |
| T-11 | a message that arrives between the observation and the empty commit is handled |
| T-12 | the SDK imports neither SEL nor the Engine's implementation |

All are written and pass (T-07 to T-09 on the real Engine, in thread and process mode, 2026-12-17).

Also Registry, which gives out capabilities, and Tool, with a call that must not be repeated, written as in §6. Each program:

1. uses `entelia` only, with nothing added for it;
2. runs in-process without a server, and against a real Engine with its journal checked by the oracle;
3. is compared in size with the **same features** in SEL: the Agent's calls and delegation (`invocation.py` 297 lines, `delegation.py` 217), `registry.py` (528), `tool.py` (505).

If a program does not come out naturally, the abstraction is changed, not extended.

## 12. SEL and the order of work

In [`sdk-sel-executors.md`](sdk-sel-executors.md): the executors written out, what they say about this interface, what is still missing, and the steps. After them the
Engine is split into a kernel and the parts around it, and one full gate runs on the final revision.

**Open:** the public form of packages and of initialization descriptors for `StandardExecutor`s spawned by type name.
