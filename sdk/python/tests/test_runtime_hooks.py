"""The runtime surface programs and Worker extensions use (sdk.md §4.4, §6.1): the read-only
activation context and the lifecycle hooks, the exposed-executor rest rule, ``spawn_typed`` naming
the new channel in the child's state, and the G1/G2 clients."""

from __future__ import annotations

import time

import pytest

from entelia import codec, errors
from entelia.client import ExposureClient, ExternalClient
from entelia.execution import Execution
from entelia.program import StandardProgram, Transition
from entelia.wire import Alloc, Endpoint, Payload, View
from entelia.worker import Backoff, Worker, current

from .programs import TEST_ISOLATION
from .standard_programs import m0

FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2), "error_retry_ms": 100, "max_error_retry_ms": 200,
        "isolation": TEST_ISOLATION}


def until(condition, timeout: float = 30.0, what: str = "") -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.05)


class Count(StandardProgram[dict]):
    """Counts to 3, recording the activation it ran in; may rest; exposed when its state says so;
    takes inputs ``go`` (a no-op event)."""

    type = "rt.count"
    seen: list = []

    def decode_input(self, body):
        return "go" if body == b"go" else super().decode_input(body)

    def handle(self, view, x, event):
        return {**x, "inputs": x["inputs"] + 1}

    def transition(self, view, x):
        ctx = current()
        Count.seen.append((ctx.executor, ctx.right, ctx.n))
        return Transition({**x, "n": x["n"] + 1}) if x["n"] < 3 else None

    def rest(self, view, x):
        return True

    def exposed(self, x):
        return x["exposed"]


def data(admin, executor):
    e = next(e for e in admin.executors() if e["executor"] == executor)
    return codec.decode_typed(Payload.from_json(e["data"]))[1]


def test_context_hooks_and_exposed_rest(start_server):
    server = start_server(m0([("rt.count", {"n": 0, "inputs": 0, "exposed": True}),
                              ("rt.count", {"n": 0, "inputs": 0, "exposed": False})], exposure={"c": 0}))
    admin, ext = server.admin(), server.external("c")
    events = []

    class Hooked(Worker):
        fail_once = True

        def on_activation(self, program, payload):
            ctx = current()
            events.append(("start", ctx.executor, ctx.right))
            if ctx.executor == "gen:0" and Hooked.fail_once:  # a failing hook: the right is released
                Hooked.fail_once = False
                raise RuntimeError("hook failed")

        def on_activation_end(self):
            events.append(("end", current().executor, current().right))

    Count.seen = []
    ext.submit("c", b"go")  # gen:0 is offered with a pending input (an exposed executor's eligibility)
    w = Hooked(server.url, [Count], client=server.engine(), worker_id="w", **FAST)
    t = w.start()
    until(lambda: data(admin, "gen:0")["n"] == 3 and data(admin, "gen:1")["n"] == 3, what="counted")
    # the non-exposed executor rested; the exposed one never does, and runs for a later input
    until(lambda: "gen:1" not in {e["executor"] for e in admin.executable()}, what="gen:1 rests")
    ext.submit("c", b"go")
    until(lambda: data(admin, "gen:0")["inputs"] == 2, what="a later input taken: gen:0 never rested")
    w.stop()
    t.join(15)
    assert not t.is_alive()
    rests = {r["actor"] for r in admin.journal(limit=1000)["records"] if r["steps"] == []}
    assert rests == {"gen:1"}, rests
    # every start has exactly one end, under the same right; the failed hook ran no program
    starts = [e[1:] for e in events if e[0] == "start"]
    ends = [e[1:] for e in events if e[0] == "end"]
    assert sorted(starts) == sorted(ends) and len(set(starts)) == len(starts)
    failed = next(e[1:] for e in events if e[0] == "start" and e[1] == "gen:0")
    assert all((ex, x) != failed for ex, x, _ in Count.seen)
    # the context the program saw is its own activation's
    assert {(ex, x) for ex, x, _ in Count.seen} <= set(starts)
    assert current() is None


def test_spawn_typed_names_the_new_channel():
    ex = Execution(View(Payload.zero), x=7, n=2)
    end = ex.spawn_typed(Count, lambda e: {"n": 0, "inputs": 0, "exposed": False, "parent": e.dual.to_json()})
    assert end == Endpoint(Alloc(7, 2, 2), "+")  # comp at 1, spawn at 2
    spawned = ex.steps[1]
    _, child = codec.decode_typed(spawned.init)
    assert child["parent"] == end.dual.to_json()
    assert ex.next_name(after=2) == Alloc(7, 2, 5)


def test_data_and_exposure_clients(start_server):
    from tests.conftest import ring
    server = start_server(ring(2, exposed=1, data=[codec.encode({"k": 1}), b"e1"]),
                          {"server.exposure_token_file": "exposure.token"})
    (server.dir / "aliases" / "x0").write_text("tok-x0")
    ext = ExternalClient(server.url, "tok-x0")
    got = ext.data("x0")
    assert got["generation"] == 0 and got["data"] == Payload([codec.encode({"k": 1})])
    (server.dir / "aliases" / "nope").write_text("tok-nope")  # a token, but no binding
    with pytest.raises(errors.UnknownAlias):
        ExternalClient(server.url, "tok-nope").data("nope")
    right = server.engine().acquire("w1", executor="gen:1", lease_ms=60000)
    expose = ExposureClient(server.url, server.token("exposure.token"))
    with pytest.raises(errors.StaleRight):
        expose.claim("x1", "gen:1", "w1", right.x + 1)
    expose.claim("x1", "gen:1", "w1", right.x)
    with pytest.raises(errors.AliasInUse):
        expose.claim("x0", "gen:1", "w1", right.x)
