"""What an activation asks of its Worker (sdk.md §6.1), the same in a thread and in a process slot:
``StopWorker``, ``report``, ``outcome``; and what a slot's copy of the Worker refuses."""

from __future__ import annotations

import time

import pytest

from entelia import StopWorker, codec
from entelia.errors import ProgramError
from entelia.program import StandardProgram, Transition
from entelia.wire import Payload
from entelia.worker import Backoff, Worker, current

from .standard_programs import m0

MODES = ("thread", "process")
FAST = {"wait_ms": 200, "backoff": Backoff(0.02, 0.2), "error_retry_ms": 50, "max_error_retry_ms": 100}


class Step(StandardProgram[dict]):
    """One commit; then, in the next, records what the Engine says of it."""

    type = "ask.step"

    def transition(self, view, x):
        ctx = current()
        if x["at"] is None:
            return Transition({"at": [ctx.right, ctx.n], "said": None})
        if x["said"] is None:
            with pytest.raises(ProgramError, match="not this activation's"):     # no way to look at other executors
                ctx.outcome(ctx.right + 1, 0)
            return Transition({**x, "said": ctx.outcome(*x["at"]).status})
        return None

    def rest(self, view, x):
        return True


class Old(Step):
    type = "ask.old"


class Asking(Worker):
    """Refuses ``ask.old``; tries what only the Worker's own process may do."""

    told: list

    def on_activation(self, program, data):
        if program.type == "ask.old":
            current().report("format", {"why": "old"})
            raise StopWorker("data of another format")
        for name, use in (("client", lambda: self.client.outcome(1, 1)), ("stop", self.stop)):
            if self.isolation == "process":
                with pytest.raises(ProgramError, match=f"Worker.{name} in a process slot"):
                    use()
        current().report("backend", None)

    def report(self, part, trouble):
        super().report(part, trouble)
        self.told.append((part, trouble))


def until(condition, what: str) -> None:
    deadline = time.monotonic() + 20
    while not condition():
        assert time.monotonic() < deadline, what
        time.sleep(0.05)


def states(admin) -> dict:
    return {e["executor"]: codec.decode_typed(Payload.from_json(e["data"]))[1] for e in admin.executors()}


def asking(server, isolation: str) -> Asking:
    w = Asking(server.url, [Step, Old], client=server.engine(), worker_id="w", isolation=isolation, **FAST)
    w.told = []
    return w


@pytest.mark.parametrize("isolation", MODES)
def test_a_program_asks_the_engine_for_an_outcome_through_its_worker(start_server, isolation):
    server = start_server(m0([("ask.step", {"at": None, "said": None})]))
    w = asking(server, isolation)
    t = w.start()
    try:
        until(lambda: all(x["said"] for x in states(server.admin()).values()), "the outcome is recorded")
    finally:
        w.stop()
        t.join(10)
    assert [x["said"] for x in states(server.admin()).values()] == ["applied"]
    assert ("backend", None) in w.told and w.health()["reports"] == {"backend": None} and w.stopped_by is None


@pytest.mark.parametrize("isolation", MODES)
def test_stop_worker_ends_the_worker_and_changes_nothing(start_server, isolation):
    server = start_server(m0([("ask.old", {"at": None, "said": None})]))
    before = states(server.admin())
    w = asking(server, isolation)
    t = w.start()
    t.join(20)
    assert not t.is_alive() and w.fatal is None and str(w.stopped_by) == "data of another format"
    assert states(server.admin()) == before and w.told == [("format", {"why": "old"})]
    h = w.health()
    assert h["stopped_by"] == "data of another format" and h["reports"] == {"format": {"why": "old"}}
    assert not h["stuck"] and not h["degraded"]  # no failure of the executor
    assert not server.admin().rights()  # released: another Worker can have it
