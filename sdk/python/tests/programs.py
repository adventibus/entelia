"""Level 1 programs for the Worker tests, and an ``M0`` builder with typed states."""

from __future__ import annotations

import base64
import os
import time
from typing import Any

from entelia import codec, raw
from entelia.wire import Comp, Init, Payload, Write, plus
from entelia.worker import Activation


# The Worker isolation the suites run with (sdk.md §6.2): thread mode, an explicit choice for tests
# that observe their programs in memory; ENTELIA_TEST_ISOLATION=process runs them in process slots.
TEST_ISOLATION = os.environ.get("ENTELIA_TEST_ISOLATION", "thread")


def m0(executors: list[tuple[str, Any]], channels: list[tuple[int, int]] = (), exposure: dict[str, int] | None = None):
    """``M0`` (api.md §6): executor ``k`` holds the typed state ``executors[k]``; channel ``k``
    joins ``channels[k] = (owner of +, owner of −)``."""

    def payload(p: Payload) -> list[dict[str, Any]]:
        return [{"msg": base64.b64encode(m).decode(), "count": c} for m, c in p.items()]

    return {
        "executors": [{"id": k, "data": payload(codec.typed(t, s))} for k, (t, s) in enumerate(executors)],
        "channels": [
            {"id": k, "plus": {"owner": a, "payload": []}, "minus": {"owner": b, "payload": []}}
            for k, (a, b) in enumerate(channels)
        ],
        "exposure": exposure or {},
    }


class OnTheWorker(raw.Executor):
    """A test program written against the Worker's own activation (``entelia.worker.Activation``),
    which is internal to the Worker: these programs test the Worker, not the program interface,
    which is ``raw.Executor.execute`` (sdk.md §3). ``run`` gets it from the public activation."""

    def execute(self, activation: raw.Activation) -> None:
        self.run(activation._act)  # type: ignore[attr-defined]  # defined by each subclass


class Counter(OnTheWorker):
    """Counts to ``limit``, one commit per step, then rests."""

    type = "test.counter"

    def __init__(self, limit: int = 20, pause: float = 0.0) -> None:
        self.limit = limit
        self.pause = pause

    def run(self, act: Activation) -> None:
        while True:
            _, state = act.state
            if state["count"] >= self.limit:
                act.rest()
                return
            time.sleep(self.pause)
            ex = act.execution()
            ex.compute(codec.typed(self.type, {"count": state["count"] + 1}))
            act.commit(ex)


class PingPong(OnTheWorker):
    """Two players on one channel: each counts the balls it receives and returns the ball until it
    has received ``rally``; the one whose state says ``serve`` starts."""

    type = "test.pingpong"

    def __init__(self, rally: int = 10) -> None:
        self.rally = rally

    def run(self, act: Activation) -> None:
        _, x = act.state
        [p] = act.view.endpoints
        incoming = act.view.endpoints[p]
        ex = act.execution()
        if x["serve"] and not x["served"]:
            x = {**x, "served": True}
            ex.compute(codec.typed(self.type, x))
            ex.send(p, Payload.of("ball"))
        elif incoming:
            ex.read(p, incoming)
            x = {**x, "count": x["count"] + len(incoming)}
            ex.compute(codec.typed(self.type, x))
            if x["count"] < self.rally:
                ex.send(p, Payload.of("ball"))
        else:
            act.rest()
            return
        act.commit(ex)


class Sleeper(OnTheWorker):
    """Sleeps ``seconds`` in its activation, then counts once and rests the next time."""

    type = "test.sleeper"

    def __init__(self, seconds: float) -> None:
        self.seconds = seconds

    def run(self, act: Activation) -> None:
        _, state = act.state
        if state["count"] >= 1:
            act.rest()
            return
        time.sleep(self.seconds)
        ex = act.execution()
        ex.compute(codec.typed(self.type, {"count": state["count"] + 1}))
        act.commit(ex)


class Faulty(OnTheWorker):
    """Fails as its state says: ``raise`` (an exception) or ``illegal`` (a step whose premise fails)."""

    type = "test.faulty"

    def run(self, act: Activation) -> None:
        _, state = act.state
        if state["mode"] == "raise":
            raise RuntimeError("the program failed")
        act.commit([Write(plus(Init(99)), Payload.zero, Payload.zero)])


class Flood(OnTheWorker):
    """Writes ``2^64 − 1`` copies of a message on ``init(0)+`` at every activation: the first commit
    fills the channel, the next is beyond the count range (its dual is outside the view, so only
    the Engine sees it)."""

    type = "test.flood"

    def run(self, act: Activation) -> None:
        many = Payload({b"m": 2**64 - 1})
        data = act.view.data
        act.commit([Comp(data + many), Write(plus(Init(0)), data, many)])


class Echo(OnTheWorker):
    """An exposed executor: takes in every pending input (``comp``), commits listing them, then
    posts one output per input, keyed by the input's id (K4: after the commit). What it owes is in its
    state until it is posted, so whatever ends an activation, the next one posts it."""

    type = "test.echo"

    def run(self, act: Activation) -> None:
        inputs = act.inputs()
        _, state = act.state
        seen, owed = state["seen"], state.get("owed", [])
        if inputs:
            seen = seen + [i.body.decode() for i in inputs]
            owed = owed + [[i.id, i.body.decode()] for i in inputs]
            ex = act.execution()
            ex.compute(codec.typed(self.type, {"seen": seen, "owed": owed}))
            act.commit(ex, inputs=[i.id for i in inputs])
        if not owed:
            return  # nothing to do: release, never rest (K4)
        for id_, text in owed:
            act.output(f"echo-{id_}", b"echo:" + text.encode())
        ex = act.execution()
        ex.compute(codec.typed(self.type, {"seen": seen}))
        act.commit(ex)
