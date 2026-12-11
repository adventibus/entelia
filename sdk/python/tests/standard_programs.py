"""Standard Programs (sdk.md §4) for the Level 2 tests, and an ``M0`` builder with messages
waiting on channels. Each program is small and exercises one part of C9; ``SPY`` records what
``admit`` and ``handle`` were given (a test spy: not program state)."""

from __future__ import annotations

import base64
import threading
import time
from typing import Any

from entelia import codec
from entelia.execution import Execution
from entelia.program import (
    NOT_DECODED,
    ChannelEvent,
    DefaultSchedule,
    ExternalEvent,
    Projection,
    StandardProgram,
    Transition,
)
from entelia.wire import Payload, View


def m0(executors: list[tuple[str, Any]], channels: list[tuple] = (), exposure: dict[str, int] | None = None):
    """Executor ``k`` holds the typed state ``executors[k]``. Channel ``k`` is
    ``(owner of +, owner of −, messages for the owner of +, messages for the owner of −)``, the
    last two optional (lists of ``str``). Messages for the owner of ``−`` were written through
    ``+``: they are ``h(+)`` (api.md §6), the incoming payload of ``−`` in its owner's view."""

    def payload(p: Payload) -> list[dict[str, Any]]:
        return [{"msg": base64.b64encode(m).decode(), "count": c} for m, c in p.items()]

    def waiting(ms) -> list[dict[str, Any]]:
        return payload(Payload([m.encode() for m in ms]))

    return {
        "executors": [{"id": k, "data": payload(codec.typed(t, s))} for k, (t, s) in enumerate(executors)],
        "channels": [
            {"id": k, "plus": {"owner": c[0], "payload": waiting(c[3] if len(c) > 3 else [])},
             "minus": {"owner": c[1], "payload": waiting(c[2] if len(c) > 2 else [])}}
            for k, c in enumerate(channels)
        ],
        "exposure": exposure or {},
    }


class Spy:
    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.calls: list[tuple[str, str, Any, Any, View]] = []  # (what, type, x, event, view)

    def __call__(self, what: str, program: StandardProgram, x: Any, event: Any, view: View) -> None:
        with self.lock:
            self.calls.append((what, program.type, x, event, view))

    def of(self, type_: str, what: str | None = None) -> list[tuple[str, str, Any, Any, View]]:
        with self.lock:
            return [c for c in self.calls if c[1] == type_ and (what is None or c[0] == what)]


SPY = Spy()


def text(event: ChannelEvent) -> str:
    [(m, _)] = event.value.items()
    return m.decode()


class Idle(StandardProgram[dict]):
    """Declines every event and rests: the other end of a channel."""

    type = "sp.idle"

    def admit(self, view, x, event):
        return False

    def rest(self, view, x):
        return True


def occurrences(event: ChannelEvent) -> list[str]:
    return [m.decode() for m, c in event.value.items() for _ in range(c)]


class Collect(StandardProgram[Any]):
    """Collects the messages it reads in a list; once it holds ``trigger`` of them a transition
    sets the state to ``final`` (falsy in the tests). Rests when nothing is left."""

    type = "sp.collect"
    trigger = 3
    final: Any = 0

    def admit(self, view, x, event):
        SPY("admit", self, x, event, view)
        return True

    def handle(self, view, x, event):
        SPY("handle", self, x, event, view)
        return x + [text(event)]

    def transition(self, view, x):
        if isinstance(x, list) and len(x) == self.trigger:
            return Transition(self.final)
        return None

    def rest(self, view, x):
        return True


class Inbox(StandardProgram[dict]):
    """An exposed executor summing typed inputs ``n:<int>``; other bodies are not inputs of the
    program. It never rests (K4)."""

    type = "sp.inbox"

    def decode_input(self, body):
        if body.startswith(b"n:") and body[2:].isdigit():
            return int(body[2:])
        return NOT_DECODED

    def handle(self, view, x, event):
        SPY("handle", self, x, event, view)
        if isinstance(event, ExternalEvent):
            return {**x, "total": x["total"] + event.value}
        return {**x, "words": x["words"] + [text(event)]}


class Batch(DefaultSchedule):
    """Every endpoint's whole incoming payload as one event (a batch), then external inputs."""

    def next_event(self, view, x, external, declined):
        for ep, incoming in view.endpoints.items():
            if incoming and ChannelEvent(ep, incoming) not in declined:
                return ChannelEvent(ep, incoming)
        return next((e for e in external if e not in declined), None)


class ExternalFirst(DefaultSchedule):
    def next_event(self, view, x, external, declined):
        for e in external:
            if e not in declined:
                return e
        return super().next_event(view, x, (), declined)


class Reverse(DefaultSchedule):
    """Endpoints and messages in reverse canonical order."""

    def next_event(self, view, x, external, declined):
        for ep, incoming in reversed(list(view.endpoints.items())):
            for m, _ in reversed(incoming.items()):
                event = ChannelEvent(ep, Payload([m]))
                if event not in declined:
                    return event
        return next((e for e in external if e not in declined), None)


class BatchInbox(Inbox):
    type = "sp.inbox.batch"
    schedule = Batch()

    def handle(self, view, x, event):
        SPY("handle", self, x, event, view)
        if isinstance(event, ExternalEvent):
            return {**x, "total": x["total"] + event.value}
        return {**x, "words": x["words"] + sorted(m.decode() for m, c in event.value.items() for _ in range(c))}


class ExternalFirstInbox(Inbox):
    type = "sp.inbox.external-first"
    schedule = ExternalFirst()


# ---- graphs, invariants, projections (P-2, P-4, P-6) ------------------------------------------------


class Door(StandardProgram[dict]):
    """Control ``closed → open`` by a handler (an ``open`` message), ``open → closed`` by a
    transition that sends a ``closed`` notice; other messages are kept in ``D`` without changing
    control (P-4). The invariant: ``count`` is the number of messages handled; π maps the
    state to the number of doors opened, R_base is ``k → k + 1``."""

    type = "sp.door"
    handler_graph = frozenset({("closed", "open")})
    transition_graph = frozenset({("open", "closed")})
    projection = Projection(image=lambda x: x["opened"], base=lambda a, b: b == a + 1)

    def control(self, x):
        return x["ctl"]

    def is_initial(self, x):
        return x["ctl"] == "closed" and x["count"] == 0 and x["opened"] == 0 and x["kept"] == []

    def initial(self, **params):
        return {"ctl": "closed", "count": 0, "opened": 0, "kept": []}

    def invariant(self, x):
        return x["count"] == len(x["kept"]) + x["opened"] and x["ctl"] in ("closed", "open")

    def admit(self, view, x, event):
        """An ``open`` alone while open waits for the next commit (deferred admission, P-3)."""
        return not (x["ctl"] == "open" and occurrences(event) == ["open"])

    def handle(self, view, x, event):
        for m in occurrences(event):  # one occurrence, or a batch
            if m == "open" and x["ctl"] == "closed":
                x = {**x, "ctl": "open", "count": x["count"] + 1, "opened": x["opened"] + 1}
            else:
                x = {**x, "count": x["count"] + 1, "kept": x["kept"] + [m]}
        return x

    def transition(self, view, x):
        if x["ctl"] != "open":
            return None
        [notify] = [p for p in view.endpoints if p.sign == "+"]
        return Transition({**x, "ctl": "closed"}, lambda ex: ex.send(notify, Payload.of("closed")))

    def rest(self, view, x):
        return True


class Ledger(StandardProgram[dict]):
    """Sums numbers it reads; the invariant is ``total == sum(items)``. With ``cheat``, a
    message ``bad`` makes the handler break it (P-6: refused locally)."""

    type = "sp.ledger"

    def invariant(self, x):
        return x["total"] == sum(x["items"])

    def handle(self, view, x, event):
        m = text(event)
        if m == "bad":
            return {**x, "total": x["total"] + 1}
        return {**x, "items": x["items"] + [int(m)], "total": x["total"] + int(m)}

    def rest(self, view, x):
        return True


class BadDoor(Door):
    """Its handler moves control ``closed → jammed``, outside ``Rh``: refused locally (P-2)."""

    type = "sp.door.bad"

    def invariant(self, x):
        return True

    def handle(self, view, x, event):
        return {**x, "ctl": "jammed", "count": x["count"] + 1}


class Lossy(StandardProgram[dict]):
    """``encode`` drops ``scratch``: not injective, refused locally (P-1)."""

    type = "sp.lossy"

    def encode(self, x):
        return {"n": x["n"]}

    def decode(self, v):
        return {"n": v["n"], "scratch": None}

    def handle(self, view, x, event):
        return {"n": x["n"] + 1, "scratch": text(event)}


# ---- deferral (P-3) -------------------------------------------------------------------------------


class Picky(StandardProgram[dict]):
    """Admits ``b`` only in phase 1; a transition moves to phase 1 once ``a`` was read. The ``b``
    waiting at the start is declined in the first commit and taken by a later one. ``pause``
    slows the handler of ``b`` (to kill a Worker in it)."""

    type = "sp.picky"
    pause = 0.0

    def admit(self, view, x, event):
        return text(event) != "b" or x["phase"] == 1

    def handle(self, view, x, event):
        if self.pause and text(event) == "b":
            SPY("handle b", self, x, event, view)
            time.sleep(self.pause)
        return {**x, "read": x["read"] + [text(event)]}

    def transition(self, view, x):
        if x["phase"] == 0 and "a" in x["read"]:
            return Transition({**x, "phase": 1})
        return None

    def rest(self, view, x):
        return True


class Worklist(StandardProgram[dict]):
    """Deferred work (P-3): its handler only queues a job in ``D``; a later transition does it
    (sends the job's result), one job per commit. ``pause`` slows the handler, ``work_pause``
    every transition after the first job is done (to kill a Worker in them)."""

    type = "sp.worklist"
    pause = 0.0
    work_pause = 0.0

    def handle(self, view, x, event):
        if self.pause:
            SPY("handle", self, x, event, view)
            time.sleep(self.pause)
        return {**x, "queue": x["queue"] + [text(event)]}

    def transition(self, view, x):
        if not x["queue"]:
            return None
        if self.work_pause and x["done"]:
            SPY("work", self, x, None, view)
            time.sleep(self.work_pause)
        job, rest = x["queue"][0], x["queue"][1:]
        [out] = [p for p in view.endpoints if p.sign == "+"]

        def fragment(ex: Execution) -> None:
            ex.send(out, Payload.of(f"done:{job}"))

        return Transition({**x, "queue": rest, "done": x["done"] + [job]}, fragment)

    def rest(self, view, x):
        return True


# ---- transitions only, typed spawn ---------------------------------------------------------------


class Ticker(StandardProgram[int]):
    """No events: transitions ``x → x + 1`` up to ``limit``, then rests. With ``mark``, each
    transition first writes its count of calls to that file and sleeps ``pause`` (so a test can
    kill the Worker while no request is in flight)."""

    type = "sp.ticker"
    limit = 5
    mark: str | None = None
    pause = 0.0
    calls = 0

    def transition(self, view, x):
        if self.mark:
            Ticker.calls += 1
            with open(self.mark, "w") as f:
                f.write(str(Ticker.calls))
            time.sleep(self.pause)
        return Transition(x + 1) if x < self.limit else None

    def rest(self, view, x):
        return True


class Child(StandardProgram[dict]):
    """A spawned child: initial when ``born`` is false; its first activation marks it born."""

    type = "sp.child"

    def decode(self, v):
        return v if isinstance(v, dict) and set(v) == {"born", "name"} else NOT_DECODED

    def is_initial(self, x):
        return x.get("born") is False

    def initial(self, **params):
        return {"born": False, "name": params["name"]}

    def transition(self, view, x):
        if x["born"]:
            return None
        SPY("first", self, x, None, view)
        return Transition({**x, "born": True})

    def rest(self, view, x):
        return True


class Parent(StandardProgram[dict]):
    """Spawns ``children`` children, one per commit, with ``spawn_typed``."""

    type = "sp.parent"
    children = 2

    def transition(self, view, x):
        if x["spawned"] >= self.children:
            return None
        k = x["spawned"]
        return Transition({"spawned": k + 1},
                          lambda ex: ex.spawn_typed(Child, Child().make_initial(name=f"c{k}")))

    def rest(self, view, x):
        return True


class Relay(StandardProgram[dict]):
    """Collects channel messages and typed external inputs (``v:<text>``) in ``got``; declines
    ``late`` while it holds fewer than two (deferred admission); a transition forwards what it
    has not forwarded yet, joined by ``|``, through its endpoint ``+``. Rests unless exposed (K4).
    ``tests/interop_worker.py`` translates it by hand."""

    type = "sp.relay"

    def decode_input(self, body):
        return body[2:].decode() if body.startswith(b"v:") else NOT_DECODED

    def admit(self, view, x, event):
        return not (isinstance(event, ChannelEvent) and text(event) == "late" and len(x["got"]) < 2)

    def handle(self, view, x, event):
        value = text(event) if isinstance(event, ChannelEvent) else event.value
        return {**x, "got": x["got"] + [value]}

    def transition(self, view, x):
        out = [p for p in view.endpoints if p.sign == "+"]
        if not out or len(x["got"]) <= x["sent"]:
            return None
        v = Payload.of("|".join(x["got"][x["sent"]:]))
        return Transition({**x, "sent": len(x["got"])}, lambda ex: ex.send(out[0], v))

    def rest(self, view, x):
        return True

    def exposed(self, x):
        return x["exposed"]
