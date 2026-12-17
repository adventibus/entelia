# SEL on the new SDK: the plan, with the real executors

Status: **proposal, for review.** The interface is [`sdk-interface.md`](sdk-interface.md), revision 8. SEL is compared at `46860c7`.

The code below is not a sketch. It speaks SEL's present messages (`Call`, `Reply`, `Env`, `Member`, `Leave`, `Stop`, `Release`) and is copied
from files that run (`look/` in the worktree `entelia-sel-look`, not committed). What was checked, and what was not, is in §8.

## 1. The result in short

- Registry, Tool, Model and Agent can be written with `ctx`, three decorators and ordinary Python. **Nothing was added to the SDK for them.**
- They showed one bug in the prototype: a subclass could not give its own `State` (§6). It is fixed.
- Two things read worse than one would like: an answer decided in a handler has to be stored and sent later, and every state function begins with the
  same line (§6). I propose to accept both.
- What remains before SEL can move is listed per executor in §7. The largest are the effect ledger in Tool, and Discovery and Context in the Agent.

| Today, a rule system | Then, a program |
|---|---|
| `@transition(when=…, moves=…)`, the first rule that applies runs | one function per control state, read from top to bottom |
| `@handle(P.Reply, when=Caller.replies("tool.invoke"))`, ten of them | one `answered(ctx, call, out)` with a `match` on what was asked |
| `fragments = (Server(…), OWN, Caller, Returned(…), Invalid)` | `class Registry(Service, StandardExecutor[RegistryState])` |
| `[end, key, request, answer]`, `{"st": "narrowing", …}` | `State` records and enums |
| `Keyed`, `Projection`, `Fragment.writes`, `Idle` | gone |

## 2. What all of them share: keyed calls

`entelia_std/keyed.py` replaces `fragments.py` (`Caller`, `Answers`, `Server`, `Returned`, `Stoppable`, `Invalid`). It belongs to SEL: the SDK knows no request and no reply.

```python
class Job(State):                           # a request read and not answered yet
    via: Endpoint
    key: int | str
    req: dict


class Answer(State):                        # decided where nothing can be sent: in a handler
    job: Job
    out: dict


class Pending(State):                       # a call of ours without an answer yet
    to: Endpoint
    req: dict
    purpose: str
    about: str


class Link(State):                          # what we may tell a server to forget (SEL4 T0')
    to: Endpoint
    low: int                                # keys below it are released
    next: int                               # past the last key sent
    owed: int = 0                           # bytes settled since the last release


class ServiceState(State):
    next_key: int = 0
    calls: dict[int, Pending] = {}
    links: list[Link] = []
    answers: list[Answer] = []
    strays: int = 0                         # invalid messages, and answers to nothing we asked


class Service:
    """A program says what it serves (``OPS``), and what a request and an answer mean to it."""
    OPS: frozenset[str] = frozenset()

    def asked(self, ctx, job: Job): raise NotImplementedError
    def answered(self, ctx, call: Pending, out: dict): raise NotImplementedError

    def named(self, s) -> set:              # the endpoints the program still wants
        return {c.to for c in s.calls.values()} | {a.job.via for a in s.answers}

    # ---- what arrives -------------------------------------------------------------------------
    @handle(P.Call)
    def on_call(self, ctx, m):
        if ctx.owns(ctx.via.dual):
            return                          # our own, on a channel that came back to us
        if not P.is_call(m):
            ctx.state.strays += 1
            return
        job = Job(ctx.via, m.key, m.req)
        if m.req["op"] in self.OPS:
            self.asked(ctx, job)
        else:
            self.answer_later(ctx, job, P.refused("unknown_op"))

    @handle(P.Reply)
    def on_reply(self, ctx, m):
        s = ctx.state
        call = s.calls.get(m.key) if P.is_reply(m) else None
        if call is None or call.to != ctx.via or call.req != m.req:
            s.strays += 1
            return
        del s.calls[m.key]
        link = next(k for k in s.links if k.to == call.to)
        link.owed += bounds.size(m.req) + bounds.size(m.out)
        self.answered(ctx, call, m.out)

    @handle(P.Release)
    def on_release(self, ctx, m):
        pass                                # only a Tool keeps a record

    @handle()
    def on_other(self, ctx, m):
        if well_formed(m.payload):
            return ctx.defer()              # known, but not for this program: kept
        ctx.state.strays += 1

    # ---- what is sent -------------------------------------------------------------------------
    def call(self, ctx, to, req, purpose, about="") -> int:
        s = ctx.state
        key, s.next_key = s.next_key, s.next_key + 1
        s.calls[key] = Pending(to, req, purpose, about)
        link = next((k for k in s.links if k.to == to), None)
        if link is None:
            s.links.append(Link(to, 0, key + 1))
        else:
            link.next = key + 1
        ctx.send(to, P.Call(key, req))
        return key

    def reply(self, ctx, job, out):
        if ctx.owns(job.via):
            ctx.send(job.via, P.Reply(job.key, job.req, bounds.fit(out, bounds.result(), ran=True)))

    def answer_later(self, ctx, job, out):
        ctx.state.answers.append(Answer(job, out))

    def housekeeping(self, ctx):
        """The first line of every state function."""
        s = ctx.state
        for a in s.answers:
            self.reply(ctx, a.job, a.out)
        s.answers = []
        for k in list(s.links):
            open_ = [key for key, c in s.calls.items() if c.to == k.to]
            below = min(open_, default=k.next)
            if not ctx.owns(k.to):
                if not open_:
                    s.links.remove(k)
            elif below - k.low >= 8 or below > k.low and k.owed >= 4096:
                ctx.send(k.to, P.Release(below))
                k.low, k.owed = below, 0 if below == k.next else k.owed
        self.close_returned(ctx)

    def close_returned(self, ctx):
        """A channel whose other end came back to us, with nothing unread and nobody wanting it."""
        for e in ctx.view.endpoints:
            if e.sign == "+" and ctx.owns(e.dual) and not {e, e.dual} & self.named(ctx.state) \
                    and not ctx.view.unread(e) and not ctx.view.unread(e.dual):
                ctx.close(e)

    def give_back(self, ctx):
        """Every endpoint to the owner of its other end (C6.5)."""
        for e in ctx.view.endpoints:
            ctx.transfer(e, via=e)

    def quiet(self, ctx) -> bool:
        s = ctx.state
        return not s.calls and not s.answers and not any(ctx.owns(e.dual) for e in ctx.view.endpoints)
```

A program fills in three things: `OPS`, `asked` (a request arrived) and `answered` (a reply to something it asked).

## 3. Registry

Control states: `OPEN → STOPPING → ENDED`. Everything else is data.

| Message | Does |
|---|---|
| `lookup`, `resolve`, `list`, `members` | answered from the table |
| `resolve` of an unknown name, budget left | asked of the registry above; its answer passed on |
| `register`, `unregister`, `grantAdmin`, `create` | once per (channel, key); the answer is recorded |
| `Member`, `Leave`, `Stop` | the member record; the end |

```python
class Entry(State):
    end: Endpoint
    desc: dict | None = None


class RegistryState(ServiceState):
    format: int = 3
    phase: Phase = Phase.OPEN
    env: Endpoint | None = None             # the registry above this one
    table: dict[str, Entry] = {}
    admins: set[Endpoint] = set()
    members: set[Endpoint] = set()
    retired: set[Endpoint] = set()          # of unregistered names: still owned
    work: list[Job] = []                    # read, not served yet
    forwards: dict[int, Job] = {}           # our key upstream -> the request it is for
    upstream: list[Answer] = []             # answers from above, to pass on
    record: list[Answer] = []               # of the RECORDED requests


class Registry(Service, StandardExecutor[RegistryState]):
    type = "std.registry"
    control_field = "phase"
    OPS = frozenset({"lookup", "resolve", "list"} | ADMIN)

    # ---- what arrives -------------------------------------------------------------------------
    def asked(self, ctx, job):
        s, req = ctx.state, job.req
        if any((j.via, j.key) == (job.via, job.key) for j in [*s.work, *s.forwards.values()]):
            return ctx.defer()              # the same call again, while the first is served
        if req["op"] in ADMIN and ctx.via not in s.admins:
            return self.answer_later(ctx, job, P.refused("not_admin"))
        if req["op"] == "resolve" and not (type(req.get("budget")) is int and req["budget"] >= 0):
            return self.answer_later(ctx, job, P.refused("bad_request"))
        s.work.append(job)

    def answered(self, ctx, call, out):
        ctx.state.upstream.append(Answer(ctx.state.forwards.pop(int(call.about)), out))

    @handle(P.Member)
    def member(self, ctx, m):
        ctx.state.members.add(ctx.via)

    @handle(P.Leave)
    def leave(self, ctx, m):
        ctx.state.members.discard(ctx.via)

    @handle(P.Stop)
    def stop(self, ctx, m):
        if ctx.via not in ctx.state.admins:
            return ctx.defer()
        if ctx.control is Phase.OPEN:
            ctx.enter(Phase.STOPPING)

    # ---- what it does -------------------------------------------------------------------------
    @state(Phase.OPEN)
    def serve(self, ctx):
        s = ctx.state
        self.housekeeping(ctx)
        # SEL5.2, SEL5.3: these three belong to the commit that read them, so nothing commits before
        for a in s.upstream:
            self.pass_on(ctx, a.job, a.out)
        s.upstream = []
        for job in [j for j in s.work if j.req["op"] == "grantAdmin" or self.goes_up(ctx, j)]:
            s.work.remove(job)
            self.perform(ctx, job)
        ctx.commit()
        while s.work:
            self.perform(ctx, s.work.pop(0))
            ctx.commit()

    @state(Phase.STOPPING)
    def stopping(self, ctx):
        self.serve(ctx)
        s = ctx.state
        s.members = {m for m in s.members if ctx.owns(m)}
        if not s.members and not s.forwards and self.quiet(ctx):
            self.give_back(ctx)
            ctx.enter(Phase.ENDED)

    @state(Phase.ENDED)
    def ended(self, ctx):
        if not ctx.view.endpoints:
            ctx.terminate()

    def perform(self, ctx, job):
        s = ctx.state
        op = job.req["op"]
        if op in RECORDED:
            before = next((a for a in s.record if (a.job.via, a.job.key) == (job.via, job.key)), None)
            if before is not None:          # no second effect
                return self.reply(ctx, job, before.out if before.job == job else P.refused("conflict"))
        out = getattr(self, f"do_{op}")(ctx, job)
        if out is None:
            return                          # asked above; answered later
        if op in RECORDED:
            s.record.append(Answer(job, out))
        self.reply(ctx, job, out)
```

Two of the operations, the ones that hand over capabilities:

```python
    def do_lookup(self, ctx, job):
        """A new channel to the service, its far end given to the requester with the answer (R-5)."""
        e = ctx.state.table.get(job.req["name"]) if isinstance(job.req.get("name"), str) else None
        if e is None:
            return P.refused("not_found")
        if not ctx.owns(e.end) or not ctx.owns(job.via):
            return P.refused("unavailable")
        new = ctx.duplicate(e.end)
        ctx.transfer(new, via=job.via)
        return P.ok({"ep": P.ref(new)})
```

```python
    def do_create(self, ctx, job):
        """The child, its channel and the ends it is given: one commit (C11.1)."""
        s, req = ctx.state, job.req
        name, type_, init, move = req.get("name"), req.get("type"), req.get("init", {}), req.get("move", [])
        if not isinstance(name, str) or name in s.table or not known(type_) \
                or not isinstance(init, dict) or not isinstance(move, list):
            return P.refused("bad_create")
        wanted = sorted(_placeholders(init))
        if not set(move) <= set(wanted) or any(n not in s.table or not ctx.owns(s.table[n].end) for n in wanted) \
                or any(s.table[n].end in s.members for n in move):
            return P.refused("bad_grant")
        try:
            initial_payload(type_, _subst(init, {n: SELF_PLACEHOLDER for n in wanted}, SELF_PLACEHOLDER))
        except (InitError, PackageError):
            return P.refused("bad_init")
        given = {n: s.table.pop(n).end if n in move else ctx.duplicate(s.table[n].end) for n in wanted}
        refs = {n: P.ref(e) for n, e in given.items()}
        child = ctx.spawn(type_, lambda me: _subst(init, refs, P.ref(me)))
        for e in given.values():
            ctx.transfer(e, via=child)
        s.table[name] = Entry(child, req.get("desc"))
        return P.ok()
```

The rest (`do_resolve`, `pass_on`, `do_grantAdmin`, `do_list`, `do_members`, `do_register`, `do_unregister`) are 3 to 10 lines each.

**What became simpler.** Formal ties a forward, a passed-on answer and `grantAdmin` to the commit that reads them (SEL5.2, SEL5.3). Today that takes a fragment of its own
(`Relay`) and three extra statuses. Here it is the order of the lines in `serve`: they come before the first `ctx.commit()`. Likewise the flag `changed`, which made `members`
wait for the next commit, is now that `ctx.commit()`.

## 4. Tool and Model

A Tool keeps a record of each call, so that a repeated request gets the same answer and no second effect.

```python
class St(enum.Enum):
    INTENT = "intent"                       # it may have been invoked
    DONE = "done"
    UNCERTAIN = "uncertain"


class Kept(State):                          # the record of a call (SEL4 T0-T3)
    job: Job
    st: St
    out: dict | None = None


class Low(State):                           # the caller sends no key below ``below`` again
    via: Endpoint
    below: int


class ToolState(ServiceState):
    format: int = 3
    work: list[Job] = []
    record: list[Kept] = []
    low: list[Low] = []


class ToolService(Service, StandardExecutor[ToolState]):
    """A Tool implements ``invoke(s, req) -> out`` and says whether a call may be repeated."""
    repeatable = False                      # a Tool that does not say is taken as the most demanding

    def invoke(self, s, req: dict) -> dict: raise NotImplementedError
    def local(self, ctx, job) -> dict | None: return None     # an operation on its own state
```

```python
    @state
    def serve(self, ctx):
        s = ctx.state
        self.housekeeping(ctx)
        for k in s.record:
            if k.st is St.INTENT:           # an earlier activation's: this one has made none yet
                self.settle(ctx, k, P.uncertain(None))
        while s.work:
            job = s.work[0]
            kept = next((k for k in s.record if (k.job.via, k.job.key) == (job.via, job.key)), None)
            if kept is not None:
                s.work.remove(job)
                self.reply(ctx, job, P.refused("conflict") if kept.job != job else kept.out)
            elif (out := self.local(ctx, job)) is not None:
                s.work.remove(job)
                self.keep(ctx, job, out)
            elif self.repeatable:
                out = self.invoke(s, job.req)           # a crash here: read and invoked again
                s.work.remove(job)
                self.keep(ctx, job, out)
            else:
                self.invoke_once(ctx, job)
            ctx.commit()

    def keep(self, ctx, job, out):
        k = Kept(job, St.INTENT)
        ctx.state.record.append(k)
        self.settle(ctx, k, out)

    def settle(self, ctx, k, out):
        k.out, k.st = out, St.UNCERTAIN if P.outcome(out) == "uncertain" else St.DONE
        self.reply(ctx, k.job, out)

    def invoke_once(self, ctx, job):
        s = ctx.state
        k = Kept(job, St.INTENT)
        s.work.remove(job)
        s.record.append(k)
        ctx.commit()                        # from here on, it may have happened
        try:
            out = self.invoke(s, job.req)
        except Exception:
            out = P.uncertain(None)         # it started; what it did is not known
        self.settle(ctx, k, out)
```

**What became simpler.** Today the intent and the invocation are two rules, so the second must find out whether it runs under the right that made the first: `x`, `n`, `runtime.started`,
`runtime.once`. Here they are two lines of one function. An intent found at the function's beginning can only be an earlier activation's, so its effect is unknown.

**The effect ledger** stays SEL's and goes into `invoke_once` (*this version has not been run*):

```python
def invoke_once(self, ctx, job):
    s = ctx.state
    call = self.ledger_call(s, job)         # a ledger that cannot be used: raises; nothing recorded, no answer
    k = Kept(job, St.INTENT, call_id=call.call_id)
    s.work.remove(job)
    s.record.append(k)
    ctx.commit()
    runtime.activation_live()               # the right is lost: nothing is started
    try:
        call.reserve()                      # outside the Engine: no restore takes it back
        out = call.run(lambda: self.invoke(s, job.req))
    except Exception:
        out = P.uncertain(call.call_id)
    self.settle(ctx, k, out)
```

**Model** is a Tool whose calls may be repeated. The whole executor:

```python
class ModelState(ToolState):
    target: dict = {"driver": "scripted"}
    model: str = "echo"
    options: dict = {}


class Model(ToolService):
    type = "std.model"
    State = ModelState
    OPS = frozenset({"infer"})
    repeatable = True                       # asking again costs money and harms nothing

    def invoke(self, s, req):
        if why := request_error(req):
            return P.refused(why)
        backend = targets.resolve(s.target, runtime.config())
        try:
            out = backend.infer(s.model, {"system": req.get("system", ""), "messages": req["messages"],
                                          "tools": req.get("tools", []), "options": s.options})
        except targets.BackendError:
            return P.refused("backend_error")
        return P.ok(out) if out.get("stop") in STOPS else P.refused("backend_error")
```

A crash during the inference leaves the request unread, so it is asked again. No Agent holds a right meanwhile.

## 5. Agent

Control states are for the conversation. What runs at once is in two tables, `work` and `children`.

```text
STARTING ──▶ IDLE ──▶ THINKING ◀──▶ ACTING          CLOSING ──▶ ENDED
               ▲          │            │                ▲
               └──────────┴── answer ──┘      from IDLE ┘
```

| Table | One entry is | Its states |
|---|---|---|
| `work` | a call the Model made, until its result | `UNAPPROVED → ASKED → READY → SENT`, or `DELEGATED` |
| `children` | a subagent | `PROVISION → NARROW → START → RUN → RETURN` |

```python
class Work(State):                          # one call the Model made, until its result
    cid: str
    turn: int
    tool: str
    service: str
    req: dict
    status: Status


class Step(enum.Enum):
    PROVISION = "provision"
    NARROW = "narrow"
    START = "start"
    RUN = "run"
    RETURN = "return"                       # it answered, or was told to end: its end comes back


class Child(State):
    task: str
    prefix: str
    write: bool
    step: Step = Step.PROVISION
    waiting: bool = False                   # for the answer that moves ``step`` on
    stop: bool = False
    end: Endpoint | None = None
    files: Endpoint | None = None
    registry: Endpoint | None = None


class Turn(State):
    seq: int
    job: Job
    inferences: int = 0
    asked: bool = False
    end: str | None = None
```

### 5.1 The conversation

```python
    # ---- the conversation ---------------------------------------------------------------------
    def asked(self, ctx, job):
        s, req = ctx.state, job.req
        closing = s.closer is not None or ctx.control in (Phase.CLOSING, Phase.ENDED)
        match req["op"]:
            case "stop":
                self.answer_later(ctx, job, P.ok({"stopped": self.stop_turn(s, "stopped")}))
            case "close" if not closing:
                s.closer = job              # answered last
                self.stop_turn(s, "closed")
            case _ if closing:
                self.answer_later(ctx, job, P.refused("closed"))
            case _ if not isinstance(req.get("text"), str):
                self.answer_later(ctx, job, P.refused("bad_request"))
            case _:
                if req["op"] == "task":
                    s.once = True
                    s.tools |= {n: P.ep(r) for n, r in req.get("tools", {}).items() if ctx.owns(P.ep(r))}
                s.inbox.append(job)         # state keeps the order of arrival; unread messages do not

    @state(Phase.IDLE)
    def idle(self, ctx):
        s = ctx.state
        self.housekeeping(ctx)
        if s.closer is not None or s.once and s.turns and not s.inbox:
            return ctx.enter(Phase.CLOSING)
        if s.inbox:
            s.turn, s.turns = Turn(s.turns, s.inbox.pop(0)), s.turns + 1
            s.events.append({"kind": "user", "text": s.turn.job.req["text"]})
            ctx.enter(Phase.THINKING)

    @state(Phase.THINKING)
    def think(self, ctx):
        s = ctx.state
        self.housekeeping(ctx)
        if s.turn.end is None and s.turn.inferences == INFERENCES and not s.turn.asked:
            s.turn.end = f"stopped after {INFERENCES} inference steps"
        if s.turn.end is not None:
            return self.answer_turn(ctx)
        if not s.turn.asked:
            s.turn.asked = True
            s.turn.inferences += 1
            self.call(ctx, s.tools["model"], harness.request(s), For.MODEL, str(s.turn.seq))

    @state(Phase.ACTING)
    def act(self, ctx):
        s = ctx.state
        self.housekeeping(ctx)
        if s.turn.end is not None:
            return self.answer_turn(ctx)
        for wid in list(s.work):
            self.advance(ctx, wid, s.work[wid])
            ctx.commit()
        if not any(w.turn == s.turn.seq for w in s.work.values()):
            ctx.enter(Phase.THINKING)

    def answer_turn(self, ctx):
        s = ctx.state
        new = [u for u in s.uncertain if not u["reported"]]
        s.uncertain = [{**u, "reported": True} for u in s.uncertain]
        s.events.append({"kind": "answer", "text": s.turn.end})
        self.reply(ctx, s.turn.job, P.ok({"text": s.turn.end, **({"uncertain": [u["req"] for u in new]} if new else {})}))
        s.turn = None
        ctx.enter(Phase.IDLE)

    def stop_turn(self, s, why) -> bool:
        """Nothing new is started; what was already sent is still waited for, and recorded."""
        if s.turn is None or s.turn.end is not None:
            return False
        s.turn.end = why
        for wid, w in list(s.work.items()):
            if w.status in (Status.UNAPPROVED, Status.ASKED, Status.READY):
                self.result(s, wid, P.refused("stopped"))
        for c in s.children.values():
            c.stop = True
        return True
```

Messages go to an inbox in the state and are not left unread: unread messages are a multiset and have no order.

### 5.2 Answers

One place says what each answer means. An answer that comes after a Stop finds no work or no turn, and changes nothing.

```python
    # ---- answers, by what was asked -----------------------------------------------------------
    def answered(self, ctx, call, out):
        s = ctx.state
        match call.purpose:
            case For.SETUP:
                self.set_up(ctx, call.about, out)
            case For.MODEL if s.turn is not None and str(s.turn.seq) == call.about and s.turn.end is None:
                self.model_answered(ctx, out)
            case For.APPROVAL if call.about in s.work:
                said = str((out.get("ok") or {}).get("answer", "")).strip().lower()
                if said in APPROVED:
                    s.work[call.about].status = Status.READY
                else:
                    self.result(s, call.about, P.refused("not_approved"))
            case For.TOOL:
                self.result(s, call.about, out)
            case For.CHILD:
                self.child_answered(ctx, call.about, out)

    def model_answered(self, ctx, out):
        s = ctx.state
        s.turn.asked = False
        a = read_answer(out)
        if "end" in a:
            s.turn.end = a["end"]
            return
        calls = [{**c, "id": f"c{len(s.events)}_{i}"} for i, c in enumerate(a["calls"])]
        s.events.append({"kind": "assistant", "text": a["text"], "calls": calls})
        for c in calls:
            self.plan(s, c)
        ctx.enter(Phase.ACTING)
```

### 5.3 Tools and approval

```python
    def advance(self, ctx, wid, w):
        s = ctx.state
        match w.status:
            case Status.UNAPPROVED if "ui" not in s.tools:
                self.result(s, wid, P.refused("not_approved: no one to ask"))
            case Status.UNAPPROVED:
                self.call(ctx, s.tools["ui"], {"op": "ask", "question": f"Run {w.tool}?", "about": w.req},
                          For.APPROVAL, wid)
                w.status = Status.ASKED     # for a minute or a month; no Worker is held
            case Status.READY if sum(x.status is Status.SENT for x in s.work.values()) < PARALLEL:
                self.call(ctx, s.tools[w.service], w.req, For.TOOL, wid)
                w.status = Status.SENT

    def result(self, s, wid, out):
        w = s.work.pop(wid)
        if P.outcome(out) == "uncertain":   # never repeated, and told to the user
            s.uncertain.append({"digest": effect_digest(w.service, w.req), "req": w.req, "reported": False})
            out = {"uncertain": UNCERTAIN_NOTE}
        s.events.append({"kind": "result", "cid": w.cid, "content": out})
```

An approval asked today may be answered in a month. The Agent is then simply not executable.

### 5.4 Subagents

The protocol is today's: the provider makes the child, the Workspace narrows its own capability, and one commit gives the child everything.

```python
    # ---- subagents ----------------------------------------------------------------------------
    def advance_child(self, ctx, cid, c):
        s = ctx.state
        if c.stop and not c.waiting and c.step in (Step.PROVISION, Step.NARROW, Step.START):
            if cid in s.work:
                self.result(s, cid, P.refused("stopped"))
            if c.end is None:
                del s.children[cid]
                return
            self.call(ctx, c.end, {"op": "close"}, For.TOLD)
            c.step = Step.RETURN
        match c.step:
            case Step.PROVISION if not c.waiting:
                self.call(ctx, s.tools["agents"], {"op": "prov", "type": "std.agent", "def": {"once": True}}, For.CHILD, cid)
                c.waiting = True
            case Step.NARROW if not c.waiting:          # a new end, limited by the Workspace itself
                self.call(ctx, s.tools["workspace"], {"op": "narrow", "prefix": c.prefix, "mode": "rw" if c.write else "r"},
                          For.CHILD, cid)
                c.waiting = True
            case Step.START:
                self.start_child(ctx, cid, c)
            case Step.RUN if c.stop:
                self.call(ctx, c.end, {"op": "stop"}, For.TOLD)
                c.stop = False
            case Step.RETURN if ctx.owns(c.end.dual):   # it has ended
                if c.registry is not None:
                    ctx.send(c.registry, P.Stop())
                del s.children[cid]                     # housekeeping closes the channels

    def start_child(self, ctx, cid, c):
        """One commit: its own registry with new ends to what it may use, its environment, its
        files, and its task. From here on it exists whatever happens to us."""
        s = ctx.state
        given = {n: ctx.duplicate(e) for n, e in s.tools.items() if n not in ("workspace", "ui", "agents")}
        c.registry = ctx.spawn("std.registry", lambda me: {
            "table": {n: {"end": P.ref(e), "desc": s.services.get(n)} for n, e in given.items()}, "admins": [P.ref(me)]})
        for e in given.values():
            ctx.transfer(e, via=c.registry)
        env = ctx.duplicate(c.registry)
        ctx.transfer(env, via=c.end)
        ctx.send(c.end, P.Env(P.ref(env)))
        ctx.transfer(c.files, via=c.end)
        self.call(ctx, c.end, {"op": "task", "text": c.task, "tools": {"workspace": P.ref(c.files)}}, For.CHILD, cid)
        c.step, c.waiting = Step.RUN, True

    def child_answered(self, ctx, cid, out):
        s = ctx.state
        c, end = s.children[cid], P.ep(P.ok_end(out))
        c.waiting = False
        match c.step:
            case Step.PROVISION if ctx.owns(end):
                c.end, c.step = end, Step.NARROW
            case Step.PROVISION:
                del s.children[cid]
                self.result(s, cid, out)
            case Step.NARROW if ctx.owns(end):
                c.files, c.step = end, Step.START
            case Step.NARROW:
                c.stop = True               # it exists already: it is told to close
                self.result(s, cid, out)
            case Step.RUN:
                c.step = Step.RETURN        # its answer is the tool's result
                self.result(s, cid, out)
```

Today this is 217 lines with ten statuses. `retiring`, `retired` and `close_registry` are gone: a returned channel nobody names is closed by `housekeeping`.

### 5.5 Ending

```python
    @state(Phase.CLOSING)
    def closing(self, ctx):
        s = ctx.state
        self.housekeeping(ctx)
        for job in s.inbox:
            self.reply(ctx, job, P.refused("closed"))
        s.inbox = []
        if s.work or s.children or not self.quiet(ctx):
            return
        if s.closer is not None:
            self.reply(ctx, s.closer, P.ok())
        if s.env is not None:
            ctx.send(s.env, P.Leave())
        self.give_back(ctx)
        ctx.enter(Phase.ENDED)

    @state(Phase.ENDED)
    def ended(self, ctx):
        if not ctx.view.endpoints:
            ctx.terminate()
```

## 6. What the executors say about the SDK

| Found | Proposal |
|---|---|
| A subclass of a typed executor could not set its own `State` | a bug; fixed in the prototype |
| A handler cannot send, so `not_admin` or `unknown_op` is stored in `answers` and sent by the state function, in the same commit | **keep.** It is Formal's rule (a handler has no channel operation) and costs one list |
| Every state function starts with `self.housekeeping(ctx)`; one that forgets it sends no queued answers | **keep.** A hook in the SDK would be a second place where things happen. A SEL test checks the line for every `@state` |
| Therefore no phase of the Agent can be without a function: a phase `MODEL` that only waits could not refuse a message | **keep**; `THINKING` asks and waits. A state without a function stays useful for small programs |
| Two control states with the same work | call the method: `stopping` calls `self.serve(ctx)` |
| An endpoint cannot be a dictionary key in the state | **keep**; a list of records with the endpoint as a field |
| An enum of text does not fit a `str` field | **keep**; plain constants, or an enum as the field's type |
| `defer` was needed only for messages that must wait or are not ours: the same call again while the first is served, a release that came too early, an environment or a `Stop` from the wrong channel, a known message nobody here handles | as designed |

## 7. What is left out, and where it goes

| Executor | Not in the code above | Where it goes |
|---|---|---|
| all | room kept for each answer before a request is read (`bounds.Bounded`) | one condition in `on_call`: no room, `ctx.defer()` |
| all | declared changes (118 rules) and invariants | `check(before, after)`, per record type |
| Registry | member migration: offer, consent, moved | three handlers, one operation `migrateOut`, one entry in `serve`; about 70 lines |
| Tool | the ledger; `deduplicated`; `check_effect`, `record_resolution`; transient failures | `invoke_once` (§4); a third branch in `serve`; two entries in `local`; `raise RetryLater` |
| Model | streaming | inside `invoke`, as today |
| Agent | Discovery of MCP tools and skills | more entries in `start`, the same two-step form |
| Agent | archive and compaction | a method `keep_context(ctx)` called by `think` before it asks the Model |
| Agent | credentials and OAuth consent for MCP | two statuses in `work` before `READY` |
| Agent | plans, `on_stop`, resolutions of uncertain effects, limits | `plan`, `result`, one more table |
| Agent | `harness.py` | its functions stay pure; they read the new field names |

## 8. Evidence, and what it does not show

Run in the in-process system, 8 tests, all passing. The four with a number of commits ran undisturbed, then **once for each commit with the Worker stopped right after it**:

| Test | Commits | Shows |
|---|---|---|
| a plain turn, then close | 43 | the user is answered once, and the Agent returns everything and ends |
| two tools in parallel with approval | 64 | no write is made twice; one that is not made is reported `uncertain`, not done |
| a subagent with its own registry and narrowed files | 93 | it finishes, returns everything, and every executor made for it is gone |
| Registry: resolve, forward, refusals, `grantAdmin`, `create` | 17 | same answers, one child, one admin end |
| Stop during an approval, then "yes" twice | | nothing runs; the late answers have no effect |
| what a child holds | | its own files, registry and model channel, and none of the parent's endpoints |
| an effect that raises | | `uncertain` to the user, never repeated |
| Tool: repeat, conflict, release | | same answer, no second effect |

Cost of one turn, after the start:

| Turn | Agent: activations / commits | All executors: activations / commits |
|---|---|---|
| plain answer | 4 / 4 | 6 / 6 |
| two tools | 8 / 9 | 14 / 20 |
| one subagent | 17 / 17 | 54 / 61 |

Size, in lines of code without comments and text. **Not the same features**: §7 says what is missing, so the final numbers will be higher.

| | Today | Drafts |
|---|---|---|
| shared calls (`fragments.py`) | 194 | 107 |
| Registry | 343 | 174 |
| Tool | 289 | 83 |
| Model | 57 | 24 |
| Agent, the seven files concerned | 801 | 325 |

Not shown: nothing here ran on the real Engine or was checked by the oracle; no real Model was asked; the ledger version was not run; today's cost for the same turns
was not measured. The Model, Files, person and provider of the Agent's tests are small stand-ins.

## 9. The steps

Each step ends with small tests only. Nothing is merged before step 7.

| | Work | Done when |
|---|---|---|
| 1 | **SDK.** Finish `raw.py`, `standard.py`, `testing/system.py`; remove the effect API and its separate time limit; `current_activation()` | T-01 to T-12 of `sdk-interface.md` §11 pass, in process and on the Engine where they concern it |
| 2 | **The same executors on the real Engine**, with SEL's present Workspace, Interaction and Model beside them | the oracle accepts every history; the Engine's answer is lost and Workers are killed; one real model run |
| 3 | **Your review** | you accept the code as it reads. SEL's packages are untouched until then |
| 4 | **SEL core.** `keyed.py`; Tool with the ledger; Registry with migration; Provider, Admin | SEL's present Registry, ledger and provisioning tests pass, rewritten only where they reach into old state |
| 5 | **SEL services.** Model, Workspace, Sandbox, MCP, Auth, Interaction, Session, each by its package | each package's own tests |
| 6 | **Agent** with everything in §7 | its tests, and a run with gpt-oss-20b |
| 7 | The old interface and its tests deleted; states have `format: 3` and older ones are refused unchanged; then one full gate | all suites, the 100,000-command replay and the performance comparison |

The Engine's split into a kernel and the parts around it is independent of this and comes after step 6.

## 10. Choices already made here

1. **Subagents still come from the provider.** An Agent could spawn one directly with `ctx.spawn("std.agent", …)`, which saves a round trip. But the provider is where an operator's policy limits
   what may be made, so it stays.
2. **Requests stay `dict`s inside `Call`.** Typed messages per operation would read better, but change every package's protocol at once. They can follow later, one service at a time.
3. **States change freely**, with no reading of old ones, as you decided for unreleased formats.
