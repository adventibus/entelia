"""The Program API (sdk.md §8).

Equivalence: each declared program here has a hand-written C9 twin (``StandardProgram``) with the
same encoding; ``translate`` must give both the same commit, step for step, on the same views
(intake with deferred admission, control edges, spawn naming the new channel, dup/xfer, send,
term, external input). Then the derived parts (codec, graphs, guards, targets, idle) and a run on a
real server, replayed on the oracle.
"""

from __future__ import annotations

import copy
import itertools
import time
from enum import Enum
from typing import Any

import pytest

from entelia import (
    Endpoint, Idle, Message, Program, State, handle, initial, invariant, on_input, transition,
)
from entelia import codec
from entelia.errors import ProgramError
from entelia.program import NOT_DECODED, ChannelEvent, ExternalEvent, StandardProgram, StateAfter, Transition, translate
from entelia.wire import Alloc, Init, Payload, View
from entelia.worker import Backoff, Worker

from .programs import TEST_ISOLATION
from .standard_programs import m0

FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2), "error_retry_ms": 100, "max_error_retry_ms": 200,
        "isolation": TEST_ISOLATION}


# ---- the declared programs ---------------------------------------------------------------------


class Phase(Enum):
    IDLE = "idle"
    READY = "ready"
    DONE = "done"


class Add(Message):
    amount: int


class Stop(Message, tag="stop"):
    pass


class Cmd(Message):
    want: int


class CounterState(State):
    phase: Phase = Phase.IDLE
    count: int = 0
    pending: list[int] = []
    peer: Endpoint | None = None


class Counter(Program[CounterState]):
    type = "eq.counter"
    control = "phase"

    @handle(Add, when=lambda ctx, e: e.amount >= 0, target=Phase.READY)
    def add(self, ctx, event):
        ctx.state.pending.append(event.amount)

    @handle(Stop, source=Phase.IDLE, target=Phase.DONE)
    def stop(self, ctx, event):
        pass

    @transition(source=Phase.READY, target=Phase.IDLE)
    def apply(self, tx):
        tx.state.count += sum(tx.state.pending)
        tx.state.pending = []
        if tx.owns(tx.state.peer):
            tx.send(tx.state.peer, Add(tx.state.count))

    @transition(source=Phase.DONE)
    def end(self, tx):
        tx.terminate()

    @invariant
    def nonnegative(self, s):
        return s.count >= 0


class ChildState(State):
    parent: Endpoint | None = None
    service: Endpoint | None = None


class Child(Program[ChildState]):
    type = "eq.child"


class ProvState(State):
    service: Endpoint | None = None
    want: int = 0
    children: list[Endpoint] = []


class Prov(Program[ProvState]):
    type = "eq.prov"

    @on_input(Cmd)
    def request(self, ctx, cmd):
        ctx.state.want += cmd.want

    @transition(when=lambda g: g.state.want > 0)
    def provision(self, tx):
        child, (link,) = tx.spawn(Child, lambda ends: ChildState(parent=ends.spawn, service=ends.links[0]), links=1)
        conn = tx.dup(tx.state.service)
        tx.xfer(conn, child)
        tx.send(child, Add(len(tx.state.children)))
        tx.state.children.append(child)
        tx.state.want -= 1


# ---- their hand-written C9 twins ---------------------------------------------------------------


def _one(event: Any) -> Any:
    if not isinstance(event, ChannelEvent) or event.value.size != 1:
        return None
    try:
        return codec.decode(list(event.value)[0])
    except codec.EncodingError:
        return None


class RawCounter(StandardProgram[dict]):
    type = "eq.counter"
    handler_graph = {(a, "ready") for a in ("idle", "ready", "done")} | {("idle", "done")}
    transition_graph = {("ready", "idle")}

    def control(self, x):
        return x["phase"]

    def admit(self, view, x, event):
        m = _one(event)
        if isinstance(m, dict) and set(m) == {"type", "amount"} and m["type"] == "Add" \
                and type(m["amount"]) is int and m["amount"] >= 0:
            return True
        return m == {"type": "stop"} and x["phase"] == "idle"

    def handle(self, view, x, event):
        m = _one(event)
        if m["type"] == "Add":
            return {**x, "pending": [*x["pending"], m["amount"]], "phase": "ready"}
        return {**x, "phase": "done"}

    def transition(self, view, x):
        if x["phase"] == "ready":
            count = x["count"] + sum(x["pending"])
            peer = Endpoint.from_json(x["peer"]) if x["peer"] else None
            y = {**x, "count": count, "pending": [], "phase": "idle"}

            def fragment(ex):
                if peer is not None and peer in ex.view.endpoints:
                    ex.send(peer, Payload([codec.encode({"type": "Add", "amount": count})]))
            return Transition(y, fragment)
        if x["phase"] == "done":
            return Transition(x, lambda ex: ex.term())
        return None

    def rest(self, view, x):
        return True


class RawChild(StandardProgram[dict]):
    type = "eq.child"

    def rest(self, view, x):
        return True


class RawProv(StandardProgram[dict]):
    type = "eq.prov"

    def decode_input(self, body):
        try:
            m = codec.decode(body)
        except codec.EncodingError:
            return NOT_DECODED
        if isinstance(m, dict) and set(m) == {"type", "want"} and m["type"] == "Cmd" and type(m["want"]) is int:
            return m["want"]
        return NOT_DECODED

    def handle(self, view, x, event):
        return {**x, "want": x["want"] + event.value}

    def transition(self, view, x):
        if x["want"] <= 0:
            return None
        made = {}

        def fragment(ex):
            link = Endpoint(ex.next_name(after=2), "-")
            child = ex.spawn_typed(RawChild, lambda end: {"parent": end.dual.to_json(), "service": link.to_json()})
            ex.dup(child)
            conn = ex.dup(Endpoint.from_json(x["service"]))
            ex.xfer(conn, child)
            ex.send(child, Payload([codec.encode({"type": "Add", "amount": len(x["children"])})]))
            made["child"] = child

        return Transition(StateAfter(lambda ex: {**x, "children": [*x["children"], made["child"].to_json()],
                                                 "want": x["want"] - 1}), fragment)

    def rest(self, view, x):
        return False

    def exposed(self, x):
        return True


# ---- equivalence -------------------------------------------------------------------------------


def msg(v: Any) -> bytes:
    return codec.encode(v)


PEER = Endpoint(Init(0), "+")
IN = Endpoint(Init(1), "-")
SERVICE = Endpoint(Init(2), "+")
MESSAGES = [msg({"type": "Add", "amount": 2}), msg({"type": "Add", "amount": -1}),
            msg({"type": "Add", "amount": 5, "x": 1}), msg({"type": "stop"}), b"\xff not cbor",
            msg({"type": "Add", "amount": True})]


def same(decl: StandardProgram, raw: StandardProgram, x_decl: Any, endpoints: dict, inputs=(), hosted=None) -> None:
    b = decl.typed_state(x_decl)
    assert b == codec.typed(raw.type, raw.decode(decl.encode(x_decl))), "the twins encode alike"
    view = View(b, endpoints)
    for n in (0, 1):  # term is taken only by an activation's first commit
        a, r = outcome(decl, view, n, inputs, hosted and hosted[0]), outcome(raw, view, n, inputs, hosted and hosted[1])
        if isinstance(a, str) or isinstance(r, str):
            assert a == r  # both refuse, for the same reason
            continue
        assert (a.kind, a.steps, a.inputs) == (r.kind, r.steps, r.inputs)
        assert [decl.encode(s) for s in a.states] == r.states


def outcome(program, view, n, inputs, hosted):
    try:
        return translate(program, view, x=3, n=n, inputs=inputs, hosted=hosted)
    except ProgramError as e:
        return str(e)


@pytest.mark.parametrize("phase", list(Phase))
def test_counter_commits_equal_its_c9_twin(phase):
    decl, raw = Counter(), RawCounter()
    for k in range(4):
        for chosen in itertools.combinations(MESSAGES, k):
            for peer in (None, PEER):
                x = CounterState(phase=phase, count=1, pending=[3] if phase is Phase.READY else [], peer=peer)
                endpoints = {IN: Payload(list(chosen))}
                if peer is not None:
                    endpoints[PEER] = Payload.zero
                same(decl, raw, x, endpoints)


def test_terminate_equals_its_c9_twin():
    for phase in Phase:
        same(Counter(), RawCounter(), CounterState(phase=phase), {})  # owns nothing: term at n = 0


def test_provisioning_commits_equal_its_c9_twin():
    decl, raw = Prov(), RawProv()
    for want, children, inputs in [(0, [], []), (1, [], []), (2, [PEER], []), (0, [], [(7, msg({"type": "Cmd", "want": 1}))]),
                                   (0, [], [(7, b"junk"), (8, msg({"type": "Cmd", "want": 2}))])]:
        x = ProvState(service=SERVICE, want=want, children=list(children))
        same(decl, raw, x, {SERVICE: Payload.zero}, inputs,
             hosted=({"eq.child": Child()}, {"eq.child": RawChild()}))


def test_spawn_names_the_new_channel_in_the_child():
    c = translate(Prov(), View(Prov().typed_state(ProvState(service=SERVICE, want=1)), {SERVICE: Payload.zero}), x=3, n=1)
    spawn = next(s for s in c.steps if type(s).__name__ == "Spawn")
    assert spawn.chan == Alloc(3, 1, 2)
    child = Child().state_of(spawn.init)
    assert child == ChildState(parent=Endpoint(Alloc(3, 1, 2), "-"), service=Endpoint(Alloc(3, 1, 3), "-"))
    assert c.states[-1].children == [Endpoint(Alloc(3, 1, 2), "+")]


# ---- the derived parts -------------------------------------------------------------------------


class Kind(Enum):
    A = 1
    B = 2


class Inner(State):
    k: Kind = Kind.A
    tags: dict[str, list[int]] = {}


class Every(State):
    n: int = 0
    flag: bool = False
    text: str = ""
    raw: bytes = b""
    maybe: int | None = None
    either: int | str = 0
    pair: tuple[int, str] = (0, "")
    seq: tuple[int, ...] = ()
    inner: Inner = Inner()
    inners: list[Inner] = []
    any_value: Any = None
    ep: Endpoint | None = None


def test_codec_round_trip_and_strict_decoding():
    x = Every(n=-3, flag=True, text="é", raw=b"\x00", maybe=4, either="s", pair=(1, "a"), seq=(1, 2),
              inner=Inner(Kind.B, {"a": [1]}), inners=[Inner()], any_value={"k": [None, 2**64 - 1]},
              ep=Endpoint(Alloc(1, 2, 3), "-"))
    v = x.to_value()
    assert codec.decode(codec.encode(v)) == v
    assert Every.from_value(v) == x
    assert Every.from_value({**v, "extra": 1}) is NOT_DECODED
    assert Every.from_value({k: v[k] for k in v if k != "n"}) is NOT_DECODED
    assert Every.from_value({**v, "n": True}) is NOT_DECODED  # bool is not int
    assert Every.from_value({**v, "inner": {"k": 3, "tags": {}}}) is NOT_DECODED
    assert Every().inners is not Every().inners and Every().inner is not Every().inner  # copied defaults
    with pytest.raises(ProgramError):
        Every(n=1.5).to_value()


def test_unsupported_field_types_are_refused():
    class Bad(State):
        f: float = 0.0
    with pytest.raises(TypeError):
        Bad().to_value()


def test_message_tags_and_defaults():
    class Base(Message, tag_key="p"):
        pass

    class Call(Base, tag="call"):
        key: int
        req: dict = {}

    m = Call(1)
    assert m.to_value() == {"p": "call", "key": 1, "req": {}}
    assert Call.from_value({"p": "call", "key": 1}) == m  # a defaulted field may be absent
    assert Call.from_value({"p": "other", "key": 1}) is NOT_DECODED
    assert Call.from_value({"p": "call"}) is NOT_DECODED
    assert Call.from_value({"p": "call", "key": 1, "z": 0}) is NOT_DECODED


def test_graph_is_the_decorators():
    g = Counter.graph()
    assert (None, Phase.READY, "add") in g["handler"] and (Phase.IDLE, Phase.DONE, "stop") in g["handler"]
    assert g["transition"] == [(Phase.READY, Phase.IDLE, "apply")]
    assert Counter.handler_graph(Phase.DONE, Phase.READY) and not Counter.handler_graph(Phase.READY, Phase.DONE)


def test_targets_and_invariants_are_enforced():
    class S(State):
        phase: Phase = Phase.IDLE
        n: int = 0

    class Wrong(Program[S]):
        type = "eq.wrong"
        control = "phase"

        @transition(source=Phase.IDLE, when=lambda g: g.state.n == 0)
        def sneaky(self, tx):  # no target: may not change the control state
            tx.state.phase = Phase.DONE

        @transition(source=Phase.IDLE, target={Phase.READY, Phase.DONE}, when=lambda g: g.state.n == 1)
        def unchosen(self, tx):  # several targets: the body must choose one
            pass

        @transition(source=Phase.IDLE, target=Phase.READY, when=lambda g: g.state.n == 2)
        def negative(self, tx):
            tx.state.n = -1

        @invariant
        def nonnegative(self, s):
            return s.n >= 0

    p = Wrong()
    for n in (0, 1, 2):
        with pytest.raises(ProgramError):
            translate(p, View(p.typed_state(S(n=n)), {}), x=1, n=1)

    with pytest.raises(TypeError):
        class NoControl(Program[S]):
            type = "eq.nocontrol"

            @transition(target=Phase.DONE)
            def t(self, tx):
                pass


def test_initial_and_idle():
    class S(State):
        n: int = 0

    class P(Program[S]):
        type = "eq.idle"
        idle = Idle.REST

        @initial
        def zero(self, s):
            return s.n == 0

    p = P()
    assert p.make_initial() == S() and translate(p, View(p.typed_state(S()), {}), x=1, n=1).kind == "rest"
    with pytest.raises(ProgramError):
        p.make_initial(n=1)
    P.idle = Idle.RELEASE
    assert translate(p, View(p.typed_state(S()), {}), x=1, n=1).kind == "none" and p.exposed(S())
    assert Prov().exposed(ProvState()) and not Counter().exposed(CounterState())  # inputs: release


def test_a_subclass_redefinition_replaces_an_inherited_rule():
    class S(State):
        n: int = 0

    class Base(Program[S]):
        type = "eq.base"
        idle = Idle.REST

        @transition(when=lambda g: g.state.n == 0)
        def bump(self, tx):
            tx.state.n = 1

    class Plain(Base):
        type = "eq.plain"

        def bump(self, tx):  # a plain method: no longer a transition
            raise AssertionError("not a rule")

    class Again(Base):
        type = "eq.again"

        @transition(when=lambda g: g.state.n == 0)
        def bump(self, tx):  # the subclass's rule, in place of the inherited one
            tx.state.n = 2

    assert [r.name for r in Plain._rules] == [] and [r.name for r in Again._rules] == ["bump"]
    assert translate(Plain(), View(Plain().typed_state(S()), {}), x=1, n=1).kind == "rest"
    assert translate(Again(), View(Again().typed_state(S()), {}), x=1, n=1).states[-1] == S(n=2)


def test_each_handler_keeps_to_its_own_target():
    """A handler's target is checked against the state before that handler ran, so a handler cannot
    borrow a control step that only another handler declares (here IDLE -> DONE, declared by stop)."""
    class S(State):
        phase: Phase = Phase.IDLE

    class Borrow(Program[S]):
        type = "eq.borrow"
        control = "phase"

        @handle(Add, source=Phase.IDLE, when=lambda ctx, e: e.amount == 0)
        def sneaky(self, ctx, event):  # no target: may not change the control state
            ctx.state.phase = Phase.DONE

        @handle(Add, source=Phase.IDLE, target=Phase.READY)
        def wrong(self, ctx, event):  # one target: may not set another
            ctx.state.phase = Phase.DONE

        @handle(Stop, source=Phase.IDLE, target=Phase.DONE)
        def stop(self, ctx, event):
            pass

    p = Borrow()
    assert (Phase.IDLE, Phase.DONE, "stop") in p.graph()["handler"]  # the step is in the handler graph
    for amount in (0, 1):
        v = View(p.typed_state(S()), {IN: Payload([msg({"type": "Add", "amount": amount})])})
        with pytest.raises(ProgramError, match="sneaky|wrong"):
            translate(p, v, x=1, n=1)
    done = translate(p, View(p.typed_state(S()), {IN: Payload([msg({"type": "stop"})])}), x=1, n=1)
    assert done.states[-1].phase is Phase.DONE


def test_handlers_cannot_write_and_unhandled_messages_stay():
    v = View(Counter().typed_state(CounterState()), {IN: Payload([b"\xff", msg({"type": "Add", "amount": -1})])})
    c = translate(Counter(), v, x=1, n=1)
    assert c.kind == "rest"  # nothing admitted: nothing read, nothing dropped (deferred admission)


# ---- on a real server ---------------------------------------------------------------------------


def until(condition, timeout: float = 30.0, what: str = "") -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.05)


def test_declared_programs_run_on_a_server(start_server):
    """A provider makes children on external commands; each child gets a dup of the provider's
    service channel and a first message; a counter takes the messages it is sent."""
    prov = Prov().encode(ProvState(service=Endpoint(Init(0), "+")))
    counter = Counter().encode(CounterState())
    server = start_server(m0([("eq.prov", prov), ("eq.counter", counter)], channels=[(0, 1)], exposure={"prov": 0}))
    admin, ext = server.admin(), server.external("prov")
    w = Worker(server.url, [Prov, Child, Counter], client=server.engine(), worker_id="w", **FAST)
    t = w.start()
    ext.submit("prov", Cmd(2).payload().items()[0][0])

    def state(executor):
        e = next(e for e in admin.executors() if e["executor"] == executor)
        return codec.decode_typed(Payload.from_json(e["data"]))[1]

    until(lambda: len(state("gen:0")["children"]) == 2, what="two children")
    w.stop()
    t.join(15)
    assert not t.is_alive()
    children = [e for e in admin.executors() if e["executor"] not in ("gen:0", "gen:1")]
    assert len(children) == 2
    for e in children:
        s = Child().state_of(Payload.from_json(e["data"]))
        assert isinstance(s, ChildState) and s.parent is not None


def test_a_worker_is_offered_only_the_types_it_hosts(start_server, caplog):
    """Type-aware acquire (api.md §3.1, engine.md §7.1): the Worker names the types it hosts, and
    the server's typed-state classifier reads them from the executors' data."""
    counter = Counter().encode(CounterState(phase=Phase.READY, pending=[1]))
    child = Child().encode(ChildState())
    server = start_server(m0([("eq.counter", counter), ("eq.child", child)]))
    engine, admin = server.engine(), server.admin()
    assert engine.acquire("probe", lease_ms=5000, types=["eq.nothing"]) is None
    r = engine.acquire("probe", lease_ms=5000, types=["eq.child"])
    assert r is not None and r.executor == "gen:1"
    engine.release(r)
    w = Worker(server.url, [Counter], client=server.engine(), worker_id="w", **FAST)
    assert w.offer_types == ["eq.counter"]
    caplog.set_level("INFO", logger="entelia.worker")
    t = w.start()
    until(lambda: Counter().state_of(Payload.from_json(
        next(e for e in admin.executors() if e["executor"] == "gen:0")["data"])).count == 1, what="counted")
    time.sleep(0.5)  # time enough for further acquires
    w.stop()
    t.join(15)
    assert not any("no program for" in r.getMessage() for r in caplog.records), "offered a type it does not host"
