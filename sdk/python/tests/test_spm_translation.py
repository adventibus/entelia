"""The Standard Program Model's translation, read from the Engine's journal (Formal C9.3).

Each commit of a standard program is ``w = H₁ … H_k · T · F``: ``H_i`` handles one event (a read and
the compute of the state it gives; an external input only the compute), ``T`` is the transition's
fragment, which reads nothing, and ``F`` is the compute of the final typed state, present unless the
fragment ended with terminate, even when no transition is taken. A rest is the empty commit.

The Engine's oracle checks that a history is legal; it does not check this translation. Here the
recorded steps of each commit are compared with the word the model gives for that program on that
view, written out by hand, and every commit of the programs below is parsed as such a word. Nothing
here uses the SDK's translation code."""

from __future__ import annotations

import base64
import enum
import json

import pytest

from entelia import codec, raw
from entelia.budget import Budget
from entelia.standard import Message, StandardExecutor, State, handle, on_refusal, state
from entelia.wire import Init, plus

from .standard_programs import m0
from .test_worker import Lossy, every, joined, quiet, states, until, worker


# ---- the word, parsed from recorded steps ----------------------------------------------------------------


def typed_state(step: dict, type_: str):
    """The state a compute step writes, if it is exactly one typed state of ``type_``."""
    if step["op"] != "comp" or len(step["data"]) != 1 or step["data"][0]["count"] != 1:
        return None
    found = codec.decode_typed(raw.Payload([base64.b64decode(step["data"][0]["msg"])]))
    return found[1] if found is not None and found[0] == type_ else None


def word(steps: list[dict], type_: str, inputs: int = 0) -> tuple[int, list[dict], dict | None]:
    """``(k, T, F)`` for ``H₁ … H_k · T · F``, or AssertionError naming what is not such a word."""
    if not steps:
        return 0, [], None  # the empty commit: a rest, or nothing to do on this view
    i, k = 0, 0
    while i + 1 < len(steps) and steps[i]["op"] == "read":
        assert typed_state(steps[i + 1], type_) is not None, f"H_{k + 1}: a read not followed by its state: {steps[i:i + 2]}"
        i, k = i + 2, k + 1
    last = steps[-1]
    if last["op"] == "term":
        fragment, final = steps[i:], None
    else:
        assert typed_state(last, type_) is not None, f"no F: the commit ends with {last['op']}, not the final state"
        fragment, final = steps[i:-1], last
    assert not any(s["op"] == "read" for s in fragment), "a read after the handlers"
    return k, fragment, final


def records(admin, actor: str) -> list[dict]:
    out, start = [], 1
    while True:
        page = admin.journal(from_=start, limit=1000)["records"]
        out += page
        if len(page) < 1000:
            return [r for r in out if r["actor"] == actor]
        start = page[-1]["index"] + 1


def ops(record: dict) -> list[str]:
    return [s["op"] for s in record["steps"]]


def run(start_server, program, initial, waiting=(), *, transport=None, until_state=None):
    """``program`` as executor 0 on the real Engine, ``waiting`` messages for it on channel 0; its
    records once everything is quiet. Every commit is parsed as a word of the model."""
    # channel 0 has both ends with executor 0: ``waiting`` was written through + and is read through −
    system = m0([(program.type, initial.to_value())], channels=[(0, 0)])
    system["channels"][0]["minus"]["payload"] = [{"msg": base64.b64encode(m).decode(), "count": 1} for m in waiting]
    server = start_server(system)
    admin = server.admin()
    w = worker(server, [program], transport=transport)
    t = w.start()
    until(lambda: quiet(admin) and (until_state is None or until_state(states(admin)["gen:0"])), what="quiet")
    w.stop()
    joined(t)
    rs = records(admin, "gen:0")
    for r in rs:
        word(r["steps"], program.type)
    return rs, states(admin)["gen:0"]


def msg(m: Message) -> bytes:
    return next(iter(dict(m.payload().items())))


# ---- the programs ------------------------------------------------------------------------------------------


class Ping(Message, tag="ping"):
    n: int


class Done(Message, tag="done"):
    total: int


class Phase(enum.Enum):
    IDLE = "idle"
    RUN = "run"


class S(State):
    phase: Phase = Phase.IDLE
    got: list[int] = []
    sent: bool = False
    n: int = 0
    refused: str = ""
    to: raw.Endpoint | None = None


class Ignores(StandardExecutor[S]):
    """A handler that changes nothing; no state function."""
    type = "spm.ignores"

    @handle(Ping)
    def ping(self, ctx, m):
        pass


class Enters(StandardExecutor[S]):
    """A handler that changes the control state; the next state's function answers and goes back."""
    type = "spm.enters"
    control_field = "phase"

    @handle(Ping)
    def ping(self, ctx, m):
        if ctx.control is not Phase.IDLE:
            return ctx.defer()
        ctx.state.got.append(m.n)
        ctx.enter(Phase.RUN)

    @state(Phase.RUN)
    def answer(self, ctx):
        ctx.send(ctx.state.to, Done(sum(ctx.state.got)))
        ctx.enter(Phase.IDLE)


class Gathers(StandardExecutor[S]):
    """Several handlers, then one transition in the same commit."""
    type = "spm.gathers"

    @handle(Ping)
    def ping(self, ctx, m):
        ctx.state.got.append(m.n)

    @state
    def total(self, ctx):
        if len(ctx.state.got) == 3 and not ctx.state.sent:
            ctx.state.sent = True
            ctx.send(ctx.state.to, Done(sum(ctx.state.got)))


class Counts(StandardExecutor[S]):
    """Several commits in one activation, each only the new state."""
    type = "spm.counts"

    @state
    def count(self, ctx):
        while ctx.state.n < 4:
            ctx.state.n += 1
            ctx.commit()


class Tight(StandardExecutor[S]):
    """A read and its state fit in two steps, F does not: the handler is refused."""
    type = "spm.tight"
    budget = Budget(steps=2)

    @handle(Ping)
    def ping(self, ctx, m):
        if ctx.state.refused:
            return ctx.defer()
        ctx.state.got.append(m.n)

    @on_refusal
    def refused(self, ctx, e):
        ctx.state.refused = e.bound


class Fits(Tight):
    type = "spm.fits"
    budget = Budget(steps=3)


# ---- the cases ---------------------------------------------------------------------------------------------


def test_the_parser_tells_a_commit_without_f(start_server):
    s = {"op": "comp", "data": [{"msg": base64.b64encode(next(iter(dict(codec.typed("t", {}).items())))).decode(), "count": 1}]}
    r = {"op": "read", "ep": {}, "rest": [], "value": []}
    assert word([r, s, s], "t")[0] == 1
    with pytest.raises(AssertionError, match="no F"):
        word([r, s, {"op": "write", "ep": {}, "rest": [], "value": []}], "t")
    with pytest.raises(AssertionError, match="a read after the handlers"):
        word([r, s, {"op": "comp", "data": []}, r, s], "t")


def test_a_handler_that_changes_nothing_still_ends_with_f(start_server):
    rs, st = run(start_server, Ignores(), S(), [msg(Ping(1)), msg(Ping(2))])
    steps = [r for r in rs if r["steps"]]
    assert [ops(r) for r in steps] == [["read", "comp", "read", "comp", "comp"]]
    first = steps[0]["steps"]
    assert typed_state(first[-1], Ignores.type) == typed_state(first[1], Ignores.type) == S().to_value()


def test_a_handler_that_changes_the_control_state(start_server):
    rs, st = run(start_server, Enters(), S(to=plus(Init(0))), [msg(Ping(5))])
    steps = [ops(r) for r in rs if r["steps"]]
    assert steps[0] == ["read", "comp", "comp"]  # H · F: entering ends the activation
    assert steps[1] == ["comp", "write", "comp"]  # T · F in the next one
    assert st["phase"] == "idle" and st["got"] == [5]


def test_several_handlers_then_one_transition(start_server):
    rs, st = run(start_server, Gathers(), S(to=plus(Init(0))), [msg(Ping(n)) for n in (1, 2, 3)])
    steps = [r for r in rs if r["steps"]]
    assert [ops(r) for r in steps] == [["read", "comp"] * 3 + ["comp", "write", "comp"]]
    k, fragment, final = word(steps[0]["steps"], Gathers.type)
    assert k == 3 and [s["op"] for s in fragment] == ["comp", "write"]
    assert typed_state(final, Gathers.type)["sent"] is True and sorted(st["got"]) == [1, 2, 3]


def test_several_commits_in_one_activation(start_server):
    rs, st = run(start_server, Counts(), S())
    steps = [r for r in rs if r["steps"]]
    assert [ops(r) for r in steps] == [["comp"]] * 4
    assert [typed_state(r["steps"][0], Counts.type)["n"] for r in steps] == [1, 2, 3, 4]


@pytest.mark.parametrize("mode", ["before", "after"])
def test_a_lost_answer_changes_no_word(start_server, mode):
    rs, st = run(start_server, Counts(), S(), transport=Lossy(every(2, "/v1/engine/commit", mode)),
                 until_state=lambda s: s["n"] == 4)
    steps = [r for r in rs if r["steps"]]
    assert [ops(r) for r in steps] == [["comp"]] * 4, "each commit applied once, the same word"
    assert [typed_state(r["steps"][0], Counts.type)["n"] for r in steps] == [1, 2, 3, 4]


def test_f_counts_in_the_budget(start_server):
    rs, st = run(start_server, Tight(), S(), [msg(Ping(1))])
    assert [ops(r) for r in rs if r["steps"]] == [["comp"]]  # the refusal's commit: F alone, nothing read
    assert st["refused"] == "steps" and st["got"] == []
    rs, st = run(start_server, Fits(), S(), [msg(Ping(1))])
    assert [ops(r) for r in rs if r["steps"]] == [["read", "comp", "comp"]] and st["got"] == [1]
