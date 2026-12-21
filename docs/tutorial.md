# Tutorial: a first program

This tutorial builds a small program with the Python SDK (`docs/spec/sdk.md` §4) and runs it on a server. The
whole program is [`examples/python/orders.py`](../examples/python/orders.py); this page explains it part by part.

What you need: the server built (`cargo build -p entelia-server`) and the SDK installed
(`pip install -e sdk/python`).

## 1. What a program is

An Entelia program runs one **commit** at a time. A commit reads messages, changes the program's state, and may
send messages, create child programs or hand over channel ends. The Engine applies a commit whole or not at all,
and it checks every commit. The program's whole state is in its committed data: a Worker process that dies loses
nothing that was committed.

You write:

- a **`State` class**: the program's data, with defaults (its initial state);
- **handlers** (`@handle`): what an incoming message changes in the state. A handler sends nothing;
- **state functions** (`@state`): what the program does in each control state. They send, spawn and commit.

## 2. The example: a dispatcher of orders

The dispatcher reads orders from a channel. For each order it starts a **job**: a child program that does the
work and reports back. The dispatcher records every report.

### Messages

```python
class Order(Message, tag="order"):
    name: str

class Done(Message, tag="done"):
    name: str
```

A `Message` is encoded as a map of its fields plus its tag (`{"type": "order", "name": "a"}`).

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

The field types are the encoding: nothing else to write. The defaults are the initial state.

### Handlers

```python
class Dispatcher(StandardExecutor[DispatcherState]):
    type = "ex.orders"
    control_field = "phase"

    @handle(Order)
    def take_order(self, ctx, order):
        ctx.state.queue.append(order.name)
        ctx.state.received += 1

    @handle(Done)
    def record_done(self, ctx, done):
        ctx.state.running.remove(done.name)
        ctx.state.done.append(done.name)
```

- `type` names the program; it is stored with the state.
- `control_field` names the **control state**: the field that decides which state function runs.
- A handler only changes `ctx.state`. The message is read in the same commit, so it is never read without its
  effect, nor the other way round.

A message that no handler takes **stays on its channel**. It isn't lost. A handler can also leave one for later
with `ctx.defer()`.

### State functions

```python
    @state(Phase.IDLE)
    def idle(self, ctx):
        if ctx.state.queue:
            ctx.enter(Phase.BUSY)

    @state(Phase.BUSY)
    def busy(self, ctx):
        s = ctx.state
        while s.queue:
            name = s.queue.pop(0)
            s.running.append(name)
            ctx.spawn(Job, lambda mine: JobState(order=name, dispatcher=mine))
            ctx.commit()
            s = ctx.state
        if not s.running:
            ctx.enter(Phase.IDLE)
```

After the handlers, the function of the present control state runs once. `busy` takes the oldest order, records
it as running, spawns a job, and commits these together. Then it goes on with the next. If the Worker dies in
between, another one starts `busy` from the last commit, so **each state you commit must be one you can go on from**.

`ctx.spawn(Job, …)` creates a child in its initial state and returns this program's end of a new channel to it.
The child's state can name the child's own end (`mine`), so the job knows where to report.

`ctx.enter(S)` ends the function: what was done is committed, and the control state is `S`. What a function leaves
uncommitted when it returns is committed too. A function that returns having changed nothing says that there is
nothing to do until something changes: the program then rests, and uses no Worker, until a message arrives.

`ctx` can also `send`, `duplicate` (a new channel to whoever is at the other end), `transfer` (hand an end over a
channel), `close` and `terminate`.

### A check

```python
    def check(self, before, after):
        orders = after.queue + after.running + after.done
        return len(orders) == after.received and len(set(orders)) == len(orders)
```

`check` is asked about every change of the state. One it does not allow is never sent.

### The job

```python
class JobState(State):
    order: str = ""
    dispatcher: Endpoint | None = None
    reported: bool = False

class Job(StandardExecutor[JobState]):
    type = "ex.order_job"

    @state
    def report(self, ctx):
        s = ctx.state
        if s.dispatcher is not None and not s.reported:
            s.reported = True
            ctx.send(s.dispatcher, Done(s.order))
            ctx.transfer(s.dispatcher, s.dispatcher)  # its end back to the dispatcher, with the report
            s.dispatcher = None
            ctx.commit()
            return  # a terminate is taken only by an activation's first commit
        if s.reported and not ctx.view.endpoints:
            ctx.terminate()
```

Without a control field there is one state function, written `@state`.

A job's life is part of the model, so it is written out. It reports, and in the same commit gives its end of
the channel back (`transfer(e, e)` hands `e` to the owner of the other end). The dispatcher now owns both ends;
once the report is read, its state function closes the empty channel (`close_finished`). The job owns nothing
any more; in its next activation its view is closed, and `terminate` ends it. An executor ends only by its own
`terminate`, and only at the first commit of an activation, from a view with no channel to anyone else.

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

Without a server, `entelia.testing.system` runs programs in one process:

```python
def build():
    system = System([Dispatcher, Job])
    mine, theirs = system.channel()
    system.add("d", Dispatcher, DispatcherState(), [mine])
    system.outside("orders", [theirs]).send(theirs, Order("a"))
    return system

def holds(system):
    assert system.state("d").done == ["a"]

crash_everywhere(build, System.run, holds)
```

`crash_everywhere` runs the scenario again for every commit in it, with the Worker lost right after that commit.

`examples/python/test_examples.py::test_orders_start_a_job_each` runs the example on a real server and checks the
final states. Each history the tests record is replayed on the independent oracle, which checks that every
commit followed the Engine's rules.

## 5. What a commit does not do

A commit is atomic inside the Engine. A call to an outside system (an HTTP request, a file write) is **not** part
of it. It is not undone if the commit is refused, and it runs again when the function starts again. A program that
must not repeat a call commits first that it is going to make it, and treats a call it finds so recorded as
possibly made (`sdk.md` §6.5). The standard Agent System (`adventibus/entelia-sel`, `docs/spec/programs.md` there)
shows how.

## Where next

- `docs/spec/sdk.md` §4: the standard level in full; §3: the raw level.
- `docs/spec/sdk.md` §9: distributing programs as worker packages, run by `entelia-worker` (contract: `docs/spec/worker-package.md`).
- `adventibus/entelia-sel`: the standard Agent System, all written this way.
