# Python SDK specification

**Status:** approved (Phase 3, 2026-12-07). The public interface of the package `entelia`
(`sdk/python`), Python ≥ 3.11. Levels: `architecture.md` §2.4. Worker behaviour it implements:
[`worker.md`](worker.md). Wire format: [`api.md`](api.md).

Labels: **[F]** formal, **[I]** implementation decision, **[P]** product detail (a library choice).

The SDK is a convenience. Everything it does can be done with the API alone; the Engine checks
everything again and trusts nothing the SDK computed.

**Two levels.**

- **Standard** (§4, `from entelia import StandardExecutor, State, Message, Endpoint, handle, state, Worker`): a
  program is its state class, its handlers and its state functions, in ordinary Python. Programs are written with
  this level; so is the standard Agent System (`adventibus/entelia-sel`).
- **Raw** (§3, `entelia.raw`): an `Executor` is given an `Activation` and commits `Execution`s, the steps of
  Formal. It adds nothing to the Engine's semantics. It is for other program models, for tools and for what the
  standard level leaves out.

There is no third one. The SDK has no notion of a workflow, a future, a wait, an effect or a retry of a call:
these are state and messages of programs.

## 0. Modules and dependencies

| Module | Level | Content |
|---|---|---|
| `entelia.wire` | 0 | value types of the wire model, JSON conversion |
| `entelia.codec` | 0 | deterministic encoding of program data (CBOR) |
| `entelia.client` | 0 | `EngineClient`, `ExternalClient`, `AdminClient` |
| `entelia.raw` | raw | `Executor`, `Activation`, `Execution`, the steps (§3) |
| `entelia.execution` | raw, internal | the builder and `check` under `entelia.raw` |
| `entelia.standard` | standard | `StandardExecutor` and the decorators (§4), exported by `entelia` |
| `entelia.schema` | standard, internal | `State` and `Message`: their encoding (§4.6) |
| `entelia.errors`, `entelia.budget` | both | the exceptions; the budgets of a commit and an activation (§6.3) |
| `entelia.failures`, `entelia.isolation` | runtime, internal | the classes of failure (§6.4); the process slots (§6.2) |
| `entelia.worker` | runtime | `Worker`: the K3 loop, leases, capacity, outcome handling |
| `entelia.packages`, `entelia.initialization`, `entelia.worker_cli` | runtime | worker packages: found by entry point, initialized from descriptors, hosted by `entelia-worker` (§9) |
| `entelia.artifacts`, `entelia.host` | packages | the package standard's rules (a wheel's digest, state versions, a compatible replacement) and the package host: install, update, uninstall and supervise packages with no SEL ([`worker-package.md`](worker-package.md) §9, §11) |
| `entelia.testing` | tests | the test harness, a pytest plugin: a real server per test, the recorder, the oracle check (§8) |

**What is public.** The modules above that are not marked internal, and in them every name without a
leading underscore. A program, a library of programs or a tool uses nothing else. What a library
needs beyond writing programs is in §7; if something is missing there, it is added there.

[P] Runtime dependencies: `httpx` (HTTP client), `cbor2` (encoding), `pyyaml` (package manifests).
Nothing else. No async
framework is required: the Worker uses threads, one per activation, and by default runs each
slot's programs in a long-lived child process (§6.2).

## 1. Values — `entelia.wire` [F, D2, D3, K2.1, K3.1]

```python
Msg = bytes

class Payload:                      # immutable finite multiset of bytes (K2.1)
    def __init__(self, items: Iterable[Msg] | Mapping[Msg, int] = ()) -> None
    zero: ClassVar[Payload]
    def __add__(self, other: Payload) -> Payload          # multiset sum
    def __sub__(self, other: Payload) -> Payload          # raises ValueError unless other <= self
    def __le__(self, other: Payload) -> bool              # sub-multiset
    def count(self, m: Msg) -> int
    def __iter__(self) -> Iterator[Msg]                   # each occurrence, canonical order
    def __eq__, __hash__, __len__                          # len: OverflowError above sys.maxsize
    size: int                                              # the number of occurrences, unbounded
    # attributes cannot be set or deleted; copy/deepcopy return the value itself

@dataclass(frozen=True) class Init:  k: int                          # channel name init(k)
@dataclass(frozen=True) class Alloc: x: int; n: int; i: int          # channel name alloc(x, n, i)
ChannelName = Init | Alloc

@dataclass(frozen=True) class Endpoint:
    chan: ChannelName; sign: Literal["+", "-"]
    @property def dual(self) -> Endpoint

@dataclass(frozen=True) class View:
    data: Payload
    endpoints: Mapping[Endpoint, Payload]                 # owned endpoint -> incoming payload
    def closed(self) -> bool                              # every endpoint's dual is in it

# local steps (D3); field names follow the JSON of api.md §2.3
Comp(data) · Write(ep, rest, value) · Read(ep, rest, value) · Spawn(init, chan, sign)
Dup(via, chan, sign) · Xfer(ep, via) · Close(chan) · Term()
Step = Comp | Write | Read | Spawn | Dup | Xfer | Close | Term

@dataclass(frozen=True) class Right:
    executor: str; worker: str; x: int; n: int; view: View; observed_at: int
```

Every type converts to and from the JSON of [`api.md`](api.md) §2 (`to_json`, `from_json`).
Payloads always serialize in canonical form. Executor identities are opaque strings to the SDK
except in `AdminClient` and tests.

## 2. Program data encoding — `entelia.codec` [I, `architecture.md` §3.7]

```python
Value = None | bool | int | bytes | str | list[Value] | dict[str, Value]

def encode(v: Value) -> bytes          # deterministic CBOR, RFC 8949 §4.2.1
def decode(b: bytes) -> Value          # rejects anything encode would not produce
def typed(type_: str, state: Value) -> Payload     # {encode({"type": τ, "state": s})}
def decode_typed(data: Payload) -> tuple[str, Value] | None
```

- **Data model:** integers from −2^64 to 2^64 − 1 (CBOR major types 0 and 1; larger ones would need tags), byte strings, UTF-8 text (not normalized), arrays, maps with
  text keys only, `true`, `false`, `null`. No floats, tags, undefined, indefinite lengths, non-text
  keys. Arrays and maps nest at most **100** deep (the outermost counts 1; a typed state's own map
  is one of them), so every SDK decodes what any SDK encodes (`cbor2` alone stops at 400). Text
  is valid UTF-8 (no lone surrogates). `encode` raises `EncodingError` on anything else before
  calling the library.
- **Determinism:** `cbor2.dumps(v, canonical=True)` [P]. With text keys only, its key order is
  RFC 8949 §4.2.1's bytewise order of encoded keys, and integers and lengths are shortest.
- **Strict decoding:** `decode` parses, checks the data model, re-encodes, and requires the same
  bytes; duplicate map keys are rejected.
- **Typed state** `⟨τ, s⟩` is the singleton payload `{encode({"type": τ, "state": s})}`;
  `decode_typed` returns `None` unless the data is exactly one such message (SEM `dec`, K2.3).
- **Vectors:** `tests/vectors/encoding/cbor.json` lists values with their exact bytes, and
  `invalid.json` byte strings `decode` must reject. They bind every SDK, not this library.
- **Messages** programs exchange may use any encoding the programs agree on; `encode` is the
  default; the Core protocol's encoding is decided after the integration gate.

## 3. Raw level — `entelia.raw` [F, D3, K3, K3.2]

```python
class Executor(ABC):
    type: str
    budget: Budget | None = None
    def execute(self, activation: Activation) -> None: ...   # returning releases the right

class Activation:
    view: View                            # the local view: data, owned endpoints, their incoming payloads
    right_id: int; commit_count: int      # for canonical names, not part of the local view
    inputs: Sequence[Input]               # pending external inputs: nondeterminism, not part of the local view
    def commit(self, execution: Execution, inputs: Sequence[int] = ()) -> None
    def output(self, key: str, body: bytes) -> None   # K4 egress of an exposed executor
```

This is the whole program interface of the raw level: a Worker hosts `raw.Executor` programs and nothing
else (it refuses any other object). How it runs one activation (its adapter, its own activation object, the
step checks, the wire encoding) is internal to `entelia.worker` and `entelia.execution`.

- `commit` returns once the commit is applied, and advances `view` by the execution itself. There is no new
  observation in an activation: what has arrived since is seen by the next one.
- An `Execution` without steps is the empty commit: nothing to do until the view changes. It does not give the
  right back, and a release does not say that the program is done.
- If the answer to a commit is lost, its outcome is asked for. Applied: the activation goes on. Not applied: the
  same commit is sent again. Not to be known: the activation ends (`ActivationEnded`). It is never guessed.
- A commit is taken once, when it is committed: its steps, and their encoding made from them then. The local check, the request, every
  resend and the view after a lost answer use that one snapshot; asking the outcome of a lost answer confirms that
  commit, it computes nothing new. An `Execution` is committed only as the commit it was built for, `(x, n)` of the
  right held, else `ProgramError`.
- `output(key, body)` (K4, api.md §3.7) posts an output of an exposed executor, outside the model: post only
  what a commit already applied produced, and keep in the state what is still owed, so a Worker that stops
  in between loses none. The first output per key is kept, so posting again is harmless. An executor that
  is not exposed has no outputs; committed data is observed from outside with `GET /v1/external/{alias}/data`.
- Returning from `execute` gives the right back and says nothing else: not that there is nothing more to do. The
  Worker does not read a meaning into it; when the executor is offered again is the scheduler's policy.

`raw.Execution(activation)` is the builder below on the activation's view:

```python
class Execution:
    def __init__(self, view: View, x: int, n: int) -> None
    # the view reached so far, and the steps
    view: View | None                    # None after terminate
    x: int; n: int                       # read-only: the commit it is built as
    steps: tuple[Step, ...]              # only its methods add or undo steps
    def next_name(self) -> Alloc         # alloc(x, n, i) for the next step's position i
    # one method per local step, named as Formal's steps (D3: Compute, Read, Write, Spawn, Duplicate,
    # Transfer, Close, Terminate; the HTTP API's names are comp, read, write, spawn, dup, xfer, close,
    # term); each checks the premise (§4 of engine.md) on the current view, appends the step, updates
    # the view; raises IllegalStep(index, premise) otherwise
    def compute(self, data: Payload) -> None
    def write(self, ep: Endpoint, value: Payload) -> None             # rest := data - value
    def read(self, ep: Endpoint, value: Payload) -> None              # rest := incoming - value
    def spawn(self, init: Payload, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint
    def duplicate(self, via: Endpoint, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint
    def transfer(self, ep: Endpoint, via: Endpoint) -> None
    def close(self, chan: ChannelName) -> None
    def terminate(self) -> None          # also checks n == 0 and that the initial view is closed
    def spawn_data(self, init: Payload, sign: Sign = "+",
                   chan: ChannelName | None = None) -> Endpoint       # compute(data + init); spawn(init)
    def next_name(self, after: int = 0) -> Alloc  # the name of the allocation `after` steps later
    # helpers, each exactly the listed steps
    def send(self, ep: Endpoint, value: Payload) -> None              # compute(data + value); write(ep, value)
```

- **Any legal execution can be built.** The builder adds no rule: each method is one local step with
  D3's premise; `write` and `read` compute the `rest` field from the current view (the only
  decomposition the premise allows given the value). Raw `Step` lists can also be committed
  directly; the runtime then checks them with `check(view, n, steps)`, the same algorithm.
- **Canonical names by default.** `spawn` and `duplicate` without `chan` use `next_name()`, i.e.
  `alloc(x, n, i)` with `i` the 1-based position of the step being added (K3.2), so the name the
  program writes into data in the same commit is the channel's actual name (K3.1). Passing `chan`
  allows any name not in the view; the Engine renames it (D5).
- **`terminate`** checks `O = ∅`, `n = 0` and that the activation's observed view is closed (D3); with
  endpoints to others, end in two activations ([`worker.md`](worker.md) §7).
- `check(view, n, steps) -> View | None` and `IllegalStep(index, premise)` use the premise names of
  [`engine.md`](engine.md) §4. Counts are unbounded in the check, as in D3, so an illegal step
  is reported as illegal wherever it comes. Only an execution legal to its end, in which some view
  it reaches has a count above `2^64 − 1`, raises `RepresentationLimit(index, limit)` instead, with
  the first such step. That view includes `compute`'s data, so no payload the SDK would send exceeds
  the wire's range. The builder methods check premises only; the limit is checked when the steps
  are checked as a whole. The
  check cannot see a limit on an end whose dual is outside the view; the Engine answers that one
  with `limit_exceeded`.

## 4. Standard level — `entelia` [F, Core C9]

```python
class Phase(Enum): IDLE = "idle"; ASKING = "asking"

class ClientState(State):
    phase: Phase = Phase.IDLE
    service: Endpoint
    open: int | None = None
    answers: list[str] = []

class Client(StandardExecutor[ClientState]):
    type = "example.client"
    control_field = "phase"

    @handle(Answer)
    def answered(self, ctx, message):
        if message.key == ctx.state.open:
            ctx.state.answers.append(message.text)
            ctx.state.open = None

    @state(Phase.ASKING)
    def ask(self, ctx):
        ctx.state.open = 1
        ctx.send(ctx.state.service, Ask(1))
        ctx.enter(Phase.IDLE)
```

An instance is not an executor and keeps nothing between activations: everything is in the state. Every
activation starts from committed state, and **every committed state must be one the program can go on from**.

### 4.1 One activation

1. Each observed message is given to its handler once, then each external input (§4.5).
2. The function of the control state runs once, if it has one.
3. What is not yet committed is committed, and the right is released.

| Entry point | For |
|---|---|
| `@handle(MessageType)`, `@handle()` | a message of that type; any message without a handler of its own (`Unhandled`) |
| `@on_input(InputType)`, `@on_input()` | an external input of that type; any other (`bytes`) |
| `@state(S)`, `@state` | the function of control state `S`; of a program without a control field. A control state need not have one |
| `@on_refusal` | a commit of this executor that is over a budget (§4.4) |

A subclass inherits them; a method that overrides one is decorated again. Two handlers for one tag are refused when the class is made.

| | Handler (`HandlerContext`) | State function (`TransitionContext`) |
|---|---|---|
| both | `ctx.state`, `ctx.control`, `ctx.view`, `ctx.owns(e)`. `ctx.view` is the standard level's own view, not the raw `View` of §3: `endpoints` (a list of the ends owned), `closed` (no channel to another executor), `unread(e)` (how many messages wait on `e`), `messages(e=None, type=None)` (decoded as `type`, else raw bytes), `has_message(type)` | |
| only here | `ctx.via` the endpoint it came through, `ctx.input_id`, `ctx.defer()` | `ctx.send`, `ctx.spawn`, `ctx.duplicate`, `ctx.transfer`, `ctx.close`, `ctx.commit`, `ctx.terminate` |
| returns | the message is read and the state kept | the rest is committed |
| `ctx.enter(S)` | the same, the control state becomes `S`, and the activation ends after the commit | the same |
| `ctx.defer()` | the message stays unread and the changes are dropped | – |
| `ctx.commit()` | – | commits and goes on; with nothing to commit, nothing happens |
| `ctx.terminate()` | – | the executor ends: only in the first commit of an activation, with no endpoint left |

- **A handler acts on the state only.** It can neither send nor commit, and it may run again for the same message,
  so it calls nothing outside.
- Handlers run in every control state. One that applies only in some checks `ctx.control`, and defers otherwise.
- A message without a handler stays unread. A channel with an unread message cannot be closed, so a stale
  answer is read and dropped, not deferred.
- The control field is changed by `enter` only. After `enter`, `defer` or `terminate`, and once its function has
  returned, a `ctx` raises.

### 4.2 One commit (C9.3)

A commit is `H₁ … H_k · T · F`: for each message taken, its `read` and the state after its handler (for an external
input, the state, and its id in the commit's `inputs`); the steps of the state function in their order; `F`, the final
state, unless the steps ended with `terminate`: also when only handlers ran, and when they changed nothing. A commit is made only
if a handler ran or the state function did something. So a message is read in the commit that holds what it changed, or
not at all. The next commits of an activation have no handler steps.

- Messages are offered in the view's order, starting at a place that differs from right to right, so that none waits for ever
  behind others. Handlers may fill a third of a commit's budget (§6.3), the state function the rest; what is left is offered first to a later activation.
  A handler is taken only if room for `F` is left after it: a message whose read, state and `F` together are over a per-commit
  bound is refused (`@on_refusal`, §4.4).
- `ctx.spawn(Program, state)` makes a child and returns this executor's end of a channel to it. `state` is its
  initial state, or a function from the child's own end of that channel to the state. A program given by its type name is made from its
  descriptor (§9), whose code need not be installed.
- The state is encoded at each of these points, and every activation decodes a new object from what is committed.

### 4.3 When nothing is left to do

> A state function that returns without having changed anything says: on this view there is nothing to do; do not run
> me again until it changes.

That is `Rest` in Core C9. The SDK then makes the empty commit, if no message is left, or every message left was deferred on that same view.
If the function did something, the activation only releases, and the next one finds out. What lies outside the view
breaks this contract: a time not reached, a service that had no answer yet. Such a function raises
`RetryLater(after_ms)`. An exception never leads to an empty commit.

An executor that takes external inputs in its present state (`accepts_input(state)`, by default if the program has an `@on_input`)
makes no empty commit: an input does not change the view, so it would not be run for one.

### 4.4 Checks and refusals

- `check(self, before, after) -> bool` is asked about every change of the state, and with `before=None` about an initial
  state. A `False` is a program error: nothing of it is committed. It is where a program states its
  invariants and which changes it allows; it defines no behaviour.
- C9's handler and transition graphs (`R_h`, `R_t` over control states) are not a separate declaration. The control state
  changes only by `ctx.enter`; a program that restricts how it may change says so in `check`, which sees the control field before and
  after. The SDK does not check the graphs themselves; it checks that every commit is the word of §4.2
  (`tests/test_spm_translation.py` compares recorded commits with it).
- Legality is checked step by step as the commit is built, and again by the Engine, which knows nothing of §4.
- `@on_refusal` gets a `TransitionContext` on the state committed last when **this executor's own commit** is over a
  budget or too large for the Engine. What was not committed is dropped, the messages taken in it are unread
  again, and the function commits something smaller. It is a state function like any other: it returns nothing, its
  context ends with it, and nothing changes after `enter` or `terminate`. If it neither committed nor changed
  anything, the refusal stands. Any other failure goes to the Worker (§6.4).

### 4.5 What C9 says and who sees to it

| C9 | Guarantee | By the SDK | The author's obligation |
|---|---|---|---|
| P-1 | every execution is one of the model | the commit's structure and legality, the final state | functions depend on the view and the state only |
| P-2, P-6 | allowed changes, invariants | `check` on every change | `check` says what is intended |
| P-3 | each read message is handled; a deferred one stays | reads only with a handler | deferred work is kept in the state |
| P-5 | a message is taken once, with what it changes | one commit; inputs listed in it | – |
| P-7 | recovery | the state is decoded at every activation | every committed state can be gone on from |

Progress is claimed by none of them.

### 4.6 States and messages

`State` and `Message` are dataclasses; the fields' types are the encoding (§2). Allowed: `bool`, `int`, `str`, `bytes`,
`None`, `Enum`, `Endpoint`, a `State` or `Message`, `list`, `tuple`, `set`, `dict` (keys `str`, `int`, `Endpoint`), unions, `Any`. `float` is refused.

- Decoding is strict: every field, each of its declared type, no other. A `Message` field with a default may be absent.
- `class Order(Message, tag="order")`: the tag is under `"type"`, or under `tag_key=`.
- `omit_defaults = ("field",)` leaves a field out while it has its default; its presence with the default is
  refused, so each state has one encoding. `field(default_factory=…)` as in dataclasses.

### 4.7 Without the SDK

Every part of §4 is a computation over values the API returns and accepts. A Worker written against the API alone can
run the same programs with the same commits; the interoperability test runs one (`verification.md` §8).

## 5. The HTTP API — `entelia.client`

```python
class EngineClient:
    def __init__(self, url: str, token: str | None = None, timeout: float = 60.0)
    def acquire(self, worker: str, *, executor: str | None = None, lease_ms: int | None = None,
                wait_ms: int = 0) -> Right | None
    def commit(self, right: Right, steps: list[Step], inputs: list[int] = ()) -> CommitResult
    def release(self, right: Right, retry_after_ms: int | None = None) -> None
    def heartbeat(self, worker: str, rights: list[Right], lease_ms: int) -> list[Right]   # ended
    def outcome(self, x: int, n: int) -> Outcome
    def rights(self, worker: str) -> list[RightSummary]
    def pending_inputs(self, right: Right) -> list[Input]
    def post_output(self, right: Right, key: str, output: bytes) -> bool   # stored

class ExternalClient:   # submit(alias, bytes) -> id; status(alias, id); outputs(alias, after);
                        # data(alias) -> {generation, journal_length, data: Payload}  (G1)
class ExposureClient:   # claim(alias, executor, worker, right)  (G2, the exposure token)
class AdminClient:      # revoke, restore, set_exposure, delete_exposure, exposure, journal, executors,
                        # channels, rights(worker=None), executable, snapshot(prefix=None)
```

One method per API operation; errors map to exceptions named after the API error codes
(`StaleRight`, `IllegalStepError`, `LimitExceeded`, `NotExecutable`, `Unavailable`, …).

The Worker keeps the classes of [`engine.md`](engine.md) §17 apart. A refused proposal is a
`ProgramError`. A legal one beyond the representation is a `RepresentationLimit`, not a program
defect. An Engine defect is an `EngineDefect`. All three release the right with a growing
`retry_after_ms` and are logged as what they are ([`worker.md`](worker.md) §4.6).

## 6. Worker runtime — `entelia.worker` [F, K3; I, worker.md]

The Worker's own activation (one right, its lease, its requests) is internal: a program sees only
`raw.Activation` (§3), and the runtime context below (§6.1) for its hooks.

```python
class Worker:
    def __init__(self, engine: str, programs: list[type[Executor] | Executor], *,
                 token: str | None = None, worker_id: str | None = None,
                 max_activations: int = 8, lease_ms: int = 30_000, wait_ms: int = 30_000,
                 heartbeat_ms: int | None = None,   # default lease_ms / 3
                 isolation: str = "process",        # or "thread": not for production (§6.2)
                 supervised: bool = False,          # a standalone Worker under a supervisor (§6.2)
                 budget: Budget | None = None,      # the operator's ceiling (§6.3)
                 budgets: Mapping[str, Budget] | None = None,  # the operator's, per type
                 stall_ms: int | None = ...,        # default 600 000; None: no limit (§6.3)
                 transient_retry_ms: int = 1_000, max_transient_retry_ms: int = 60_000,
                 defect_attempts: int = 3,          # §6.4
                 max_zombies: int | None = None,    # default max_activations (§6.2)
                 child_max_activations: int = 1_000,
                 health_file: str | None = None,    # health() written at every heartbeat
                 on_fatal: Callable[[WorkerFatal], None] | None = None,
                 ...)                               # retry hints, backoff: worker.md defaults
    def run(self) -> None                 # until stop(); handles SIGINT/SIGTERM gracefully;
                                          # raises WorkerFatal at the zombie cap (embedded)
    def stop(self) -> None                # finish running activations, then return
    def health(self) -> dict              # stuck, degraded, uncertain, counters, previous (§6.4)
    def classify(self, exc) -> Failure | None   # a subclass's own classification first (§6.4)
```

### 6.1 Activation context and lifecycle hooks [I]

```python
class ActivationContext:                  # the running activation: nothing here can change it
    executor: str; worker: str; right: int
    n: int                                # the number of the next commit under this right
    ended: bool; stopping: bool           # (the lease and budget properties: §6.3, worker.md §3)
    def check_live(self) -> None          # ActivationOver if it can no longer act
    def outcome(self, x, n) -> Outcome    # what the Engine knows of the commit (x, n) of this own right x
    def report(self, part, trouble) -> None   # in the Worker's health report: trouble, or None
def current() -> ActivationContext | None # None outside an activation

class Worker:
    def on_activation(self, program, data: Payload) -> None   # before the first commit
    def on_activation_end(self) -> None                       # always, before release
    def report(self, part: str, trouble: dict | None) -> None # in the Worker's process; overridable
    stopped_by: StopWorker | None                             # what an activation stopped it with
```

- **An activation reaches its Worker only through `current()`**, in both isolation modes. In a
  process slot (§6.2) the program and these hooks run in a child, which has a copy of the `Worker`
  object: a request through the copied Engine client would share the parent's connection, and a
  change of the copy changes nothing. So `Worker.client`, `Worker.stop` and `Worker.report` raise
  `ProgramError` there. Likewise, nothing that must not cross a `fork` (an open database, a connection
  in use) may be opened in the Worker's process before `run()` and used by a program.
- **`raise StopWorker(reason)`**, from a program or `on_activation`: this Worker must host nothing
  more, for example because the system's data are of a format its code does not read. The right is
  released with `unknown_type_retry_ms`, nothing more is acquired, the running activations finish,
  and `run()` returns with `stopped_by` set. It is no failure of the executor (§6.4), and not
  `WorkerFatal`: the host decides what to do, and starting the same Worker again would end the same way.
- **`report(part, trouble)`**: `health()["reports"]` holds, for each part a program or hook named,
  the trouble it last said, or `None`. The last report counts, whichever slot it came from.

- `on_activation` raising is the activation's failure: nothing is committed, the right is released
  with the failure hint. Use it for per-right setup that must hold before any commit (for example
  binding an alias under the current right).
- `on_activation_end` runs whatever happened (normal return, failure, lost right), with
  `current()` still set; for per-right cleanup.
- An exposed executor that made the empty commit is offered again only on a new input or after the idle
  offer interval (K4); a program that takes inputs makes none (§4.3).

### 6.2 Dispatch, lifecycle, isolation and reclaim

- **Dispatch** by the type decoded from the data (K3 step 3). Unknown type or undecodable data →
  release with a `retry_after_ms` hint ([`worker.md`](worker.md) §4.6).
- **Release.** A program that returns is released with hint 0: there may be more to do. The one exception is the
  standard model (§4), which knows when there is nothing to do on this view (it committed nothing): it says so, and
  that release has no hint. Either way, one that comes back at once on the same view having committed nothing gets
  the hint `idle_retry_ms` (default 1 000), so that it does not spin; a pace, not a contract
  ([`worker.md`](worker.md) §4.6).
- **Right lifecycle** ([`worker.md`](worker.md) §3, §4.6):
  - `lease_ms` must be a positive number, and `heartbeat_ms` shorter: the Worker never
    acquires unleased.
  - An activation is lost, and its `ended` becomes true, when a heartbeat reports its right ended,
    or when a renewal has failed and none has succeeded for a whole lease.
  - Past `stall_ms` without a commit (§6.3), the activation is reclaimed.
  - Nothing more is sent under a lost activation.
- **Failure handling** is [`worker.md`](worker.md) §4 and §6.4: heartbeats every `lease_ms / 3`;
  lost responses settled by `outcome`; resubmission of the same `(x, n)` only on
  `possible: true`; backoff on unavailability; `outcome_unknown` settled before any retry. Every
  value (capacity, lease length, heartbeat period, backoff, hints) is a `Worker` parameter with the
  defaults of [`worker.md`](worker.md).
- **A lost answer of an applied commit** (worker.md §4.2): when the execution used canonical names
  and took no external input, the activation continues at `n + 1` with the locally computed view (the
  program does not notice); otherwise the runtime releases and raises `CommitApplied` (an `ActivationOver`) in the
  program, which then derives what it still had to do (outputs) from its state in a later
  activation.
- **Local checks** before sending: legality (`check`), canonical names when the builder chose
  them, the per-commit budget (§6.3). A failed local check never reaches
  the Engine.
- **Graceful stop:** no new acquires; running activations finish or release. What still runs
  `stop_grace_ms` after `stop()` is reclaimed.

**Isolation [I, decided 2026-12-16].** `isolation="process"` is the default, and the production
mode: each slot is one long-lived child process (forked once, reused for up to
`child_max_activations` activations, then replaced). It is forked from a copy of the Worker made
before the Worker starts a thread, never from the running Worker: a lock that one of its threads held
at that moment would stay locked in the child for ever. So a child sees what the process was when `run`
began, not what changed in it since. If that copy is gone, the Worker gives up (`WorkerFatal`). The
program runs in the child; the parent is
the only party that talks to the Engine: it holds the right, sends the heartbeats, checks and sends
each commit the child prepares (`RemoteActivation`, over a pipe), and supervises. The child is a
process-group leader and dies with its parent (`PR_SET_PDEATHSIG` on Linux). The `entelia-worker`
CLI and every supervised standalone Worker run in this mode.

`isolation="thread"` runs each activation on a thread of the Worker process. It must be chosen
explicitly and is for development, tests and embedded use (a Worker inside another program's
process): **thread mode is not for production**. A thread cannot be stopped from outside; see the
zombie cap below.

**Process isolation is not a security sandbox.** The child has the parent's privileges, files,
environment and network. It bounds what a hung or runaway program costs the Worker (a slot, until
it is killed), nothing else. Programs that are not trusted need an operating-system sandbox, which
the SDK does not provide.

**Reclaim.** An activation is reclaimed when its right is lost, past its stall bound, past its
hard deadline, and when it outlives the stop grace. A reclaim:

1. fences the activation: nothing more is sent under its right (`ActivationOver` is raised at the
   next SDK call). Code of a thread slot that calls no SDK function goes on (§6.5);
2. classifies why (§6.4: a stall in program code is a defect, one waiting on the Engine is
   transient) and releases the right with that hint, unless the right was lost;
3. frees the slot. Process mode: SIGTERM to the child's process group, SIGKILL after
   `kill_grace_ms`, and a fresh child for the slot's next activation. Thread mode: an asynchronous
   `ActivationOver` is raised in the thread (best effort: a thread blocked in a C call or holding
   the GIL in C code is not interrupted), and a replacement slot thread takes the slot; the old
   thread is a **zombie** until it returns.

**The zombie cap.** Past `max_zombies` (default `max_activations`) live zombies, a thread-mode
Worker gives up: it stops acquiring, releases what it holds and reports `WorkerFatal`:
- **supervised** (`supervised=True`, a standalone Worker under a supervisor, the CLI): it logs and
  exits with status **75** (`EX_TEMPFAIL`) for its supervisor to restart it;
- **embedded** (the default): it never exits the process. It calls `on_fatal(WorkerFatal)`, and
  `run()` raises `WorkerFatal` (`start()` keeps it in `worker.fatal`). The host decides.
Process mode has no zombies: a killed child is gone.

### 6.3 Budgets [I, decided 2026-12-16]

```python
@dataclass(frozen=True)
class Budget:                    # every field optional: unset fields take the layer below
    # per commit, checked before the commit is sent
    steps: int = 10_000; messages: int = 1_000; bytes: int = 8 * 2**20
    # per activation
    commits: int = 64; activation_messages: int = 10_000; activation_bytes: int = 64 * 2**20
    quantum_ms: int = 60_000               # yield at the next commit boundary past this
    stall_ms: int | None = 600_000         # without a commit or progress: reclaimed
    deadline_ms: int | None = None         # hard deadline of the activation: reclaimed
    stop_grace_ms: int = 30_000; kill_grace_ms: int = 5_000
DEFAULT_BUDGET: Budget                     # the values above

class Executor:
    budget: ClassVar[Budget | None]        # the program's own, over the defaults

class Worker:
    def __init__(..., budget: Budget | None = None,              # the operator's ceiling
                 budgets: Mapping[str, Budget] | None = None,    # the operator's, per type
                 stall_ms=...)
```

The effective budget of a type: `DEFAULT_BUDGET`, then the program's `budget` over it, capped
field by field by the Worker's `budget` (a ceiling: the program cannot ask for more), then the
operator's `budgets[type]` over all of it (the operator's override wins, both ways). Each is
checked when given: positive integers, a commit's bounds within its activation's, and `bytes`
under the server's request body limit (16 MiB).

Three different times are kept apart:

| Time | Field | What happens past it |
|---|---|---|
| The quantum between commits | `quantum_ms` | the activation **yields** at its next commit boundary: it releases with hint 0 and is offered again. Never kills anything: an LLM call longer than 60 s is not cut by the quantum. |
| Hard deadline | `deadline_ms` | reclaimed whatever it does (defect if in program code) |
| Stall | `stall_ms` | no commit for that long: reclaimed (a defect, external calls included: a program gives its requests a timeout well below it; transient while waiting on the Engine) |

**Bounded before the commit is sent.** An execution is measured as it is built. Handlers stop taking messages when a third
of a per-commit bound is used. The bytes are those of the encoded body that is sent. A commit over a bound is never
sent: `BudgetExceeded` goes to `@on_refusal` (§4.4), or is a refusal (§6.4). A commit already built is never dropped for
an activation bound: the activation ends after it, and not after its first.

Activation bounds (`commits`, `activation_messages`, `activation_bytes`, `quantum_ms`) make the
activation end at a commit (`ActivationContext.budget_left`). `stall_ms=None` at the Worker removes the stall bound.

### 6.4 Failures [I, decided 2026-12-16]

Every failure of an activation is classified once (`entelia.failures`), and its class decides what
the Worker does:

| Class | Raised by | The Worker |
|---|---|---|
| `retry_later` | `RetryLater(after_ms)`; `limit_exceeded` (`RepresentationLimit`, a limit of the implementation), `rights_exhausted`, `unauthorized` | releases with exactly `after_ms`, bounded by `max_error_retry_ms` (the longest hint for a limit of the implementation, with a warning naming it) |
| `transient` | `Transient`; `unavailable`, `outcome_unknown`; backend failures (`httpx` transport errors, HTTP 408/425/429/5xx with `Retry-After`, `TimeoutError`, `ConnectionError`); a stall waiting on the Engine | releases with exponential backoff and jitter (`transient_retry_ms` doubling to `max_transient_retry_ms`, each hint uniformly in [½, 1] of its step); reports the executor **degraded**; logs at warning, rate-limited. **Never** becomes a refusal, however many times it repeats. |
| `refusal` | `Refusal(reason)`; `ProgramError`, `IllegalStep` (local), `illegal_step`, `too_large`, `BudgetExceeded` | releases with `max_error_retry_ms` and reports the executor **stuck** at once |
| `defect` | any other exception of the program; a stall or deadline in program code | releases with doubling hints (`error_retry_ms` to `max_error_retry_ms`); at `defect_attempts` (3) failures on the **same view** reports it **stuck**, with the longest hint |
| `engine` | `realization_failed` (`EngineDefect`) | releases with doubling hints; logs at error |
| `over` | `stale_right`, `not_live`, `right_held`, `not_executable`, `ActivationOver` (with `InputsIgnored`, worker.md §6: the commit is applied, the Worker reports it), `StopWorker` | nothing: the activation is over (`StopWorker`: and the Worker stops, §6.1) |

A Worker subclass may classify its own exceptions first: `Worker.classify(exc) -> Failure | None`.

**Stuck** means: nothing was committed, the state is as it was, and the executor is offered again after the longest hint, or at once
when its view changes. It is in the health report and logged once per view and code. The SDK never changes a state on its own.

**Failure counts are per Worker.** Defect attempts are counted in the Worker's memory, per
executor and view: a new view (a new message, another commit) starts the count again, and so does
a restart of the Worker. This is a per-Worker retry policy, not a property of the executor; another
Worker counts on its own. There is no Engine hold: a stuck executor stays executable and is offered
again after its hint. Failures stay traceable across restarts: `health()` (and `health_file`,
written at every heartbeat) carries the stuck, degraded and uncertain executors, the counters, and
`previous`, the report the former run left; a stuck executor keeps its first `since` and counts
`restarts`. The logs carry the same.

**Business deadlines and cancellation are the program's.** The SDK never turns a transient failure
into a refusal on its own clock. A program that must give up keeps its deadline in its state and looks at it
(`RetryLater` until then); a user cancels through an input or a message the program handles.

### 6.5 External calls [I, decided 2026-12-17]

The SDK has no API for them. A program calls other systems like any Python program, and what the state
must hold so that a repeated or unknown call is handled correctly is the program's (C3.7):

- A commit is not a transaction over anything outside the Engine. A call is not undone when its commit is not applied.
- A handler may run again for the same message, so it makes no external call; a state function that starts
  again after a failure makes its calls again.
- A call that must not be repeated needs its intent **committed before it** (`ctx.commit()`), and a
  later activation that finds the intent must take the call as possibly made.
- **Nothing here fences a call.** An activation may lose its right (lease expiry, revoke, restore) at any
  moment, between any check and the call included. `current().check_live()` raises if the Worker already knows that the
  activation is over, and `lease_left_ms` and `deadline_left_ms` say how long it may last. They make a late call unlikely, not
  impossible. Only the other system can refuse it.

### 6.6 Benchmarks [I]

`sdk/python/bench/bench_sdk.py` measures the SDK's own costs on one workload (counters, one
increment per commit) in five configurations: the HTTP client alone, and a `Worker` in thread and in process mode running
a raw program and a `StandardExecutor`. It reports commits per second, the activation latency at p50 and
p95, and the resident memory (with the children's for process slots), with the machine's load.
This is a gate of the SDK, separate from the Engine's floors (`docs/measurements/`): a change that
makes a configuration markedly slower than recorded in `docs/measurements/sdk-p0.md` needs a
reason.

## 7. For libraries and tools [I]

What a library of programs (as the standard Agent System) and a tool that observes executors ask of a program; none of it
can change a program or an execution.

| Name | Gives |
|---|---|
| `Program.State`, `Program.control_field` | its state class; the field of its control state, the program's: two programs on one state class may have different ones |
| `Program.initial(state)`, `Program.initial(**fields)` | the data of a new executor, if `check(None, state)` allows it |
| `State.to_value()`, `State.from_value(v)` | a state's encoded value and back |
| `State.field_schemas()` | each field with the schema of its encoded value |
| `State.complete(value)` | a stored state with the fields `omit_defaults` left out of it, at their encoded defaults; for reading, it is not the state's encoding |

## 8. Testing programs — `entelia.testing`

Programs are tested against a real server started by the test (`entelia-server serve` on a
temporary file), and first without one:

- `entelia.testing.system.System` runs executors in one process, on Formal's steps, for tests of a program's own logic. `crash_everywhere` runs a
  scenario once for every commit in it, with the Worker lost right after that commit, and checks the end each time;
  `same_view_again` finds a function that breaks the contract of §4.3. It does not stand for the Engine: leases, revokes, restores and
  concurrency are tested on a server.

`entelia.testing` is that harness as a pytest plugin (`pytest_plugins = ["entelia.testing"]`), for
this repository's suites and for program repositories alike:

- `start_server(m0, config=None, oracle=True)` → `Server`: a server on a fresh store initialized
  from `m0` (api.md §6); its clients (`engine()`, `admin()`, `external(alias)`) go through the
  **recorder** (`entelia.testing.recorder`), a proxy process that logs every request and answer
  (verification.md §8); `restart()`, `stop(signal)` keep the recorded history whole.
- At teardown the recorded history is checked on the oracle (`oracle-check`; a journal too long for
  one snapshot is read in parts, the last after a `forget`: verification.md §8b), every store must
  still `verify`, and any failure in `HOOK_FAILURES` (also those Worker threads caught) fails the
  test.
- `RESPONSE_HOOKS`: functions that see every response of the clients a `Server` makes. This
  repository's suites add the OpenAPI conformance check (`sdk/python/tests/conftest.py`).
- Binaries: `ENTELIA_SERVER_BIN`, `ENTELIA_ORACLE_BIN`; inside an `entelia` checkout they are built
  with cargo when unset.

## 9. Worker packages — `entelia.packages`, `entelia.initialization`, `entelia-worker`

The Python realization of the worker package contract (worker-package.md, which defines it). A
package is an ordinary Python distribution: one entry point per program type in the group
`entelia.programs`, a manifest `entelia.yaml` beside the package's module, and its initialization
descriptors. `ENTELIA_CATALOG` adds packages known by their metadata only. The SDK knows nothing of
what any package does.

- `installed()`: every package known here, read from manifests without running code, checked
  (worker-package.md §3): its programs are exactly its entry points; compatibility; no type in two
  packages.
- `hosted(names)`: the packages a Worker runs, checked (installed with code, one runtime). Only
  their code is loaded. Their `requires` are not checked.
- `program(type)`: an implementation, where its code is installed. `descriptor(type)`,
  `initial_payload(type, params)`: a type's initial state from its descriptor without its code, or
  else from its code (`initialization.programmatic`); either way the default initial state with the
  given fields.
- `unknown(types)`, `unmet(types)`: diagnostics, never refusals (worker-package.md §4).
- `initialization`: `describe(program, params)` writes a descriptor; `verify(program, descriptor,
  samples)` checks it against the implementation; `check(schema, value)`.
- `State.field_schemas()` / `schema.value_schema(type)`: the schema of each field's encoded values,
  following its codec exactly.
- `entelia-worker [--packages a,b] <engine> <token file> [config.json] [worker id]`: a Worker for the
  named packages (by default every package installed with its code), offered only their types
  (acquire `types`, api.md §3.1). Its runtime is the factory the manifests name (`runtime.worker`,
  `"module:function"`, called as `factory(engine, token, programs, config, **options)`), else the
  SDK's `Worker`. `entelia-worker --list`: the known packages and their types.

Tests: `tests/test_packages.py` (a package declared by a distribution's metadata on `sys.path`,
hosted by `entelia-worker` against a real server), `tests/test_initialization.py` (a type known by its
metadata only, spawned from its descriptor: the same commit as the class-based spawn).
