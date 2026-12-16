# Tutorial: a program with the Program API

This tutorial builds a small program with the Python SDK's Program API (`docs/spec/sdk.md` §7)
and runs it on a server. The whole program is
[`examples/python/orders.py`](../examples/python/orders.py); this page explains it part by part.

What you need: the server built (`cargo build -p entelia-server`) and the SDK installed
(`pip install -e sdk/python`).

## 1. What a program is

An Entelia program is code that the Engine runs one **commit** at a time. A commit reads messages,
changes the program's state, and may send messages, create child programs or move channel ends.
The Engine applies a commit whole or not at all, and it checks every commit. The program's whole
state is in its committed data: a Worker process that dies loses nothing that was committed.

With the Program API you write:

- a **`State` class**: the program's data, with defaults (its initial state);
- **handlers** (`@handle`): what an incoming message changes in the state. A handler only
  changes the state. It sends nothing.
- **transitions** (`@transition`): the commits that act. A transition sends messages, spawns
  children and changes the state. Each runs only when its guard holds.

The SDK turns this into the Standard Program Model of the formal specification (Core C9). You don't
need to know that model to write a program; §7.1 of `sdk.md` lists the correspondence.

## 2. The example: a dispatcher of orders

The dispatcher reads orders from a channel. For each order it starts a **job**: a child program
that does the work and reports back. The dispatcher records every report.

### Messages

```python
class Order(Message, tag="order"):
    name: str

class Done(Message, tag="done"):
    name: str
```

A `Message` is encoded as a map of its fields plus its tag (`{"type": "order", "name": "a"}`). A
message that doesn't decode as the declared class doesn't match its handler.

### State

```python
class Phase(Enum):
    IDLE = "idle"
    BUSY = "busy"

class DispatcherState(State):
    phase: Phase = Phase.IDLE
    queue: list[str] = []
    running: list[str] = []
    done: list[str] = []
    received: int = 0
```

The field types are the encoding: nothing else to write. A state decodes only if every field has
its declared type. The defaults are the initial state.

### Handlers

```python
class Dispatcher(Program[DispatcherState]):
    type = "ex.orders"
    control = "phase"

    @handle(Order, target=Phase.BUSY)
    def take_order(self, ctx, order):
        ctx.state.queue.append(order.name)
        ctx.state.received += 1

    @handle(Done, source=Phase.BUSY, target={Phase.BUSY, Phase.IDLE},
            when=lambda ctx, done: done.name in ctx.state.running)
    def record_done(self, ctx, done):
        s = ctx.state
        s.running.remove(done.name)
        s.done.append(done.name)
        s.phase = Phase.BUSY if s.queue or s.running else Phase.IDLE
```

- `type` names the program; the Engine stores it with the state.
- `control = "phase"` names the **control state**: the field that `source` and `target` refer to.
  `Program.graph()` lists the declared edges.
- `take_order` takes any `Order`. Its single target means the SDK sets `phase` to `BUSY` after
  it runs.
- `record_done` has two targets, so the body must choose one. It also has a guard (`when`): a
  `Done` for an order that isn't running isn't taken.
- A handler only changes `ctx.state`. Reading the message is done by the SDK, in the same commit.

A message that no handler takes **stays on its channel**. It isn't read and isn't lost, and it may
be taken later, when the state allows it. To drop messages, declare a handler that does nothing,
for example `@handle(bytes)`.

### A transition

```python
    @transition(source=Phase.BUSY, when=lambda g: bool(g.state.queue))
    def start_job(self, tx):
        name = tx.state.queue.pop(0)
        tx.state.running.append(name)
        tx.spawn(Job, lambda ends: JobState(order=name, dispatcher=ends.spawn))
```

A transition body gets a **`Transaction`**: one commit under construction. Here it takes the
oldest order, records it as running and spawns a job. The body returns nothing. Whether it runs is
decided by its guard, so the guard must become false once the work is done (here, when the queue
is empty). Otherwise the program would commit forever.

`tx.spawn(Job, state)` creates a child in its initial state and returns this program's end of the
new channel. The child's state may name the child's own end (`ends.spawn`), so the job knows where
to report. The SDK works out the channel names; no program counts steps.

`tx` can also `send`, `dup` (a new channel across one you hold), `xfer` (hand an end over a
channel), `close` and `terminate`. They all go into the one commit.

### An invariant

```python
    @invariant
    def each_order_once(self, s):
        orders = s.queue + s.running + s.done
        return len(orders) == s.received and len(set(orders)) == len(orders)
```

The SDK checks invariants on every state a commit produces. A commit that breaks one is refused
before it is sent.

### The job

```python
class JobState(State):
    order: str = ""
    dispatcher: Endpoint | None = None
    reported: bool = False

class Job(Program[JobState]):
    type = "ex.order_job"

    @transition(when=lambda g: not g.state.reported)
    def report(self, tx):
        tx.state.reported = True
        tx.send(tx.state.dispatcher, Done(tx.state.order))
```

Once it has reported, the job has nothing to do. A program with nothing to do **rests**: it
commits nothing more until a message arrives for it. Programs that take external input
(`@on_input`) instead stay available for input (`idle = Idle.RELEASE`); `sdk.md` §7.1 explains
both.

## 3. Running it

```sh
cd examples/python
mkdir -p /tmp/ex
python orders.py --write-m0 /tmp/ex/m0.json         # the initial configuration: 3 orders waiting
cd /tmp/ex && <repo>/target/debug/entelia-server init --initial m0.json
<repo>/target/debug/entelia-server serve &           # writes worker.token and admin.token
python <repo>/examples/python/orders.py --token-file worker.token
```

The last command starts a **Worker**, the process that runs programs. You can start several and
kill them at any time: no program is bound to a Worker, and another Worker continues from the last
commit. Watch the states with the admin API (`GET /v1/admin/executors`, `/v1/admin/journal`).

In your own code a Worker is one line:

```python
Worker("http://127.0.0.1:7400", [Dispatcher, Job, Source], token=token).run()
```

## 4. Testing it

`examples/python/test_examples.py::test_orders_declared_with_the_program_api` runs the example on
a real server and checks the final states. Each history the tests record is replayed on the
independent oracle, which checks that every commit followed the Engine's rules.

For unit tests without a server, `entelia.program.translate(program, view, …)` builds the commit a
program would propose for a given state and view (`sdk/python/tests/test_declarative.py` has
examples).

## 5. What a commit does not do

A commit is atomic inside the Engine: its reads, writes, spawns and new state are applied together
or not at all. A call to an outside system (an HTTP request, a file write) made inside a body is
**not** part of the commit. It is not undone if the commit is refused, and it may run again when
the program retries. Programs that act on the outside world record what they did and treat an
unknown outcome as uncertain. The standard Agent System (`adventibus/entelia-sel`,
`docs/spec/programs.md` there) shows how.

## Where next

- `docs/spec/sdk.md` §7: the full Program API.
- `docs/spec/sdk.md` §9: distributing programs as worker packages, run by `entelia-worker` (contract: `docs/spec/worker-package.md`).
- `adventibus/entelia-sel`: the standard Agent System, all written with the Program API.
- `docs/spec/sdk.md` §1–§5: the Raw API, for other runtimes and program models.
