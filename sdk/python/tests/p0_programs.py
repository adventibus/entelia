"""Programs for the budget, reclaim, failure and effect tests (sdk.md §6.2–§6.5). Module-level so
that a Worker in a subprocess can import them. Where a test observes a program in memory (a call
counter), it runs the Worker in thread mode; in process mode the counters are files."""

from __future__ import annotations

import os
import signal
import socket
import subprocess
import time
from pathlib import Path
from typing import Any

from entelia import EffectUncertain, Endpoint, Message, Program, State, codec, field, handle, transition
from entelia.wire import Payload

# ---- a backend for effects: counts its calls in memory and, if given, in a file ------------------


class Backend:
    def __init__(self, path: str | None = None, behaviour: str = "ok") -> None:
        self.calls = 0
        self.path = path
        self.behaviour = behaviour  # ok | block | timeout | big | sleep

    def __call__(self, *args: Any) -> str:
        self.calls += 1
        if self.path:
            with open(self.path, "a") as f:
                f.write("call\n")
        if self.behaviour == "block":
            a, _ = socket.socketpair()
            a.recv(1)
        if self.behaviour == "sleep":
            time.sleep(3.0)
        if self.behaviour == "timeout":
            raise TimeoutError("no answer from the backend")
        if self.behaviour == "big":
            return "x" * 5_000
        return "answer"


def file_calls(path: str) -> int:
    return len(Path(path).read_text().splitlines()) if os.path.exists(path) else 0


# ---- Level 2 programs --------------------------------------------------------------------------------


class Count(State):
    n: int = 0
    reason: str = ""


class Forever(Program[Count]):
    """A transition whose guard never turns false: it commits for ever (sdk.md §7.1)."""

    type = "p0.forever"
    failure_contract = "never fails; it commits for ever, and its budget makes it yield"

    @transition()
    def step(self, tx):
        tx.state.n += 1


class Slow(Program[Count]):
    """Takes 0.3 s per commit, up to 12 commits."""

    type = "p0.slow"
    failure_contract = "never fails"

    @transition(when=lambda g: g.state.n < 12)
    def step(self, tx):
        time.sleep(0.3)
        tx.state.n += 1


class Ping(Message):
    k: int = 0


class FanState(State):
    phase: str = "ok"
    n: int = 0
    out: Endpoint | None = None
    size: int = 1
    reason: str = ""


class Fan(Program[FanState]):
    """Sends ``n`` messages of ``size`` bytes each on its channel in one commit. A refusal
    transition records the refusal's code."""

    type = "p0.fan"
    control = "phase"

    @transition(source="ok", target="sent", when=lambda g: g.state.n > 0)
    def fan(self, tx):
        for k in range(tx.state.n):
            tx.send(tx.state.out, b"m" * tx.state.size + str(k).encode())

    @transition(source="ok", target="failed", on_refusal=True)
    def failed(self, tx, error):
        tx.state.reason = error.code


class Chatty(Program[FanState]):
    """Sends two messages per commit, nine commits."""

    type = "p0.chatty"
    failure_contract = "never fails"

    @transition(when=lambda g: g.state.size < 10)
    def chat(self, tx):
        tx.send(tx.state.out, b"a" + str(tx.state.size).encode())
        tx.send(tx.state.out, b"b" + str(tx.state.size).encode())
        tx.state.size += 1


class Reader(Program[Count]):
    """Reads every message that arrives, one handler step each."""

    type = "p0.reader"
    failure_contract = "never fails"

    @handle(bytes)
    def got(self, ctx, m):
        ctx.state.n += 1


class HangState(State):
    mode: str = "spin"
    n: int = 0


class Hang(Program[HangState]):
    """Never returns from its transition (``spin``: a busy loop; ``recv``: blocked in a C call),
    or from its handler (``handler``: a busy loop on any message)."""

    type = "p0.hang"
    failure_contract = "a hang is reclaimed, and the executor is retried"

    @handle(bytes, when=lambda ctx, m: ctx.state.mode == "handler")
    def stuck_handler(self, ctx, m):
        while True:
            pass

    @transition(when=lambda g: g.state.mode in ("spin", "recv") and g.state.n == 0)
    def hang(self, tx):
        if tx.state.mode == "spin":
            while True:
                pass
        a, _ = socket.socketpair()
        a.recv(1)


class Counter(Program[Count]):
    """Counts to 5, then rests."""

    type = "p0.counter"
    failure_contract = "never fails"

    @transition(when=lambda g: g.state.n < 5)
    def step(self, tx):
        tx.state.n += 1


class Brittle(Program[FanState]):
    """``work`` raises ``ValueError`` for ever; the refusal transition records the code."""

    type = "p0.brittle"
    control = "phase"

    @transition(source="ok", target="ok", when=lambda g: g.state.n == 0)
    def work(self, tx):
        raise ValueError("boom")

    @transition(source="ok", target="failed", on_refusal=True)
    def failed(self, tx, error):
        tx.state.reason = error.code


class BrittleNoRefusal(Program[FanState]):
    type = "p0.brittle2"
    control = "phase"
    failure_contract = "a failing step is retried; the executor is reported stuck"

    @transition(source="ok", target="ok", when=lambda g: g.state.n == 0)
    def work(self, tx):
        raise ValueError("boom")


class Fat(Program[FanState]):
    """Its committed state may be over the commit's bytes budget."""

    type = "p0.fat"
    failure_contract = "refused when its state is over budget; reported stuck"

    @transition(when=lambda g: g.state.n == 0)
    def touch(self, tx):
        tx.state.n = 1


# ---- the effect protocol (sdk.md §6.5) --------------------------------------------------------------


class Call(State):
    phase: str = "idle"
    pending: dict[str, int] = field(default_factory=dict)
    result: str = ""
    outcome: str = ""
    pad: int = 0


BACKENDS: dict[str, Backend] = {}


class Remote(Program[Call]):
    """Reserves its call (one commit), runs it under the right that reserved it (the next commit),
    records the answer; an uncertain call is recorded as such, never retried."""

    type = "p0.remote"
    control = "phase"
    reservations = "pending"
    failure_contract = "an uncertain call is recorded as 'uncertain'; other failures are retried"

    @transition(source="idle", target="reserved")
    def reserve(self, tx):
        tx.reserve("call")

    @transition(source="reserved", target="done")
    def call(self, tx):
        try:
            tx.state.result = tx.effect(BACKENDS["remote"], key="call", repeatable=False)
            if tx.state.pad:
                tx.state.result = tx.state.result * tx.state.pad
        except EffectUncertain as e:
            tx.state.outcome = "uncertain: " + e.reason
        tx.settle("call")


class Looker(Program[Call]):
    """A repeatable call in each commit, then a computation that may hang before a second call."""

    type = "p0.looker"
    failure_contract = "a failing call is retried"

    @transition(when=lambda g: g.state.phase == "idle")
    def look(self, tx):
        if tx.state.pad:
            time.sleep(tx.state.pad / 1000)  # a computation that outlives the stall bound
        tx.state.result = tx.effect(BACKENDS["looker"], timeout_ms=200)
        tx.state.phase = "done"


# ---- Level 1 programs -----------------------------------------------------------------------------


class Grouped:
    """Starts ``sleep 1000``, writes its pid, ignores SIGTERM and blocks (process slots only)."""

    type = "p0.grouped"
    failure_contract = "a hang is reclaimed"

    def __init__(self, pidfile: str) -> None:
        self.pidfile = pidfile

    def run(self, act) -> None:
        p = subprocess.Popen(["sleep", "1000"])
        Path(self.pidfile).write_text(str(p.pid))
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        a, _ = socket.socketpair()
        a.recv(1)


class LateCommit:
    """At its first activation (``flag`` absent) sleeps ``seconds``, then tries to commit (a
    reclaimed program waking up); later activations commit at once."""

    type = "p0.late"
    failure_contract = "never fails"

    def __init__(self, seconds: float, flag: str) -> None:
        self.seconds = seconds
        self.flag = flag

    def run(self, act) -> None:
        _, x = act.state
        if x["n"]:
            act.rest()
            return
        if not os.path.exists(self.flag):
            Path(self.flag).write_text("first")
            time.sleep(self.seconds)
        ex = act.execution()
        ex.comp(codec.typed(self.type, {"n": 1}))
        act.commit(ex)


class Ticker:
    """Commits every 0.1 s for ever, ignoring its budget (it catches nothing)."""

    type = "p0.ticker"
    failure_contract = "never fails"

    def run(self, act) -> None:
        while True:
            _, x = act.state
            time.sleep(0.1)
            ex = act.execution()
            ex.comp(codec.typed(self.type, {"n": x["n"] + 1}))
            act.commit(ex)


class Raiser:
    """Raises what ``make(k)`` returns at its k-th activation (1-based), ``None``: commits and
    rests. ``k`` counts activations in this process (a test spy)."""

    type = "p0.raiser"
    failure_contract = "transient failures are retried; others take the refusal path"

    def __init__(self, make) -> None:
        self.make = make
        self.k = 0

    def run(self, act) -> None:
        _, x = act.state
        if x["n"]:
            act.rest()
            return
        self.k += 1
        e = self.make(self.k)
        if e is not None:
            raise e
        ex = act.execution()
        ex.comp(codec.typed(self.type, {"n": 1}))
        act.commit(ex)


def typed_payload(type_: str, state: Any) -> Payload:
    return codec.typed(type_, state)
