"""Programs for the budget, reclaim, failure tests (sdk.md §6.2–§6.4). Module-level so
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

from entelia import Endpoint, StandardExecutor, State, codec, current, handle, on_refusal, state
from entelia.wire import Payload

from .programs import OnTheWorker

# ---- an external system: counts its calls in memory and, if given, in a file ------------------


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


# ---- Standard programs ------------------------------------------------------------------------------


class Count(State):
    n: int = 0
    reason: str = ""


class Forever(StandardExecutor[Count]):
    """It commits for ever; its budget makes it yield."""

    type = "p0.forever"

    @state()
    def step(self, ctx):
        while True:
            ctx.state.n += 1
            ctx.commit()


class Slow(StandardExecutor[Count]):
    """Takes 0.3 s per commit, up to 12 commits."""

    type = "p0.slow"

    @state()
    def step(self, ctx):
        while ctx.state.n < 12:
            time.sleep(0.3)
            ctx.state.n += 1
            ctx.commit()


class FanState(State):
    phase: str = "ok"
    n: int = 0
    out: Endpoint | None = None
    size: int = 1
    reason: str = ""


class Fan(StandardExecutor[FanState]):
    """Sends ``n`` messages of ``size`` bytes each on its channel in one commit. If that is refused, it
    keeps why."""

    type = "p0.fan"
    control_field = "phase"

    @state("ok")
    def fan(self, ctx):
        if ctx.state.n > 0:
            for k in range(ctx.state.n):
                ctx.send(ctx.state.out, b"m" * ctx.state.size + str(k).encode())
            ctx.enter("sent")

    @on_refusal
    def failed(self, ctx, error):
        ctx.state.reason = error.code
        ctx.enter("failed")


class Chatty(StandardExecutor[FanState]):
    """Sends two messages per commit, nine commits."""

    type = "p0.chatty"

    @state()
    def chat(self, ctx):
        while ctx.state.size < 10:
            ctx.send(ctx.state.out, b"a" + str(ctx.state.size).encode())
            ctx.send(ctx.state.out, b"b" + str(ctx.state.size).encode())
            ctx.state.size += 1
            ctx.commit()


class Reader(StandardExecutor[Count]):
    """Reads every message that arrives, one handler step each."""

    type = "p0.reader"

    @handle()
    def got(self, ctx, m):
        ctx.state.n += 1


class HangState(State):
    mode: str = "spin"
    n: int = 0


class Hang(StandardExecutor[HangState]):
    """Never returns from its state function (``spin``: a busy loop; ``recv``: blocked in a C call),
    or from its handler (``handler``: a busy loop on any message)."""

    type = "p0.hang"

    @handle()
    def stuck_handler(self, ctx, m):
        if ctx.state.mode != "handler":
            return ctx.defer()
        while True:
            pass

    @state()
    def hang(self, ctx):
        while ctx.state.mode == "spin":
            pass
        if ctx.state.mode == "recv":
            a, _ = socket.socketpair()
            a.recv(1)


class Counter(StandardExecutor[Count]):
    """Counts to 5, then rests."""

    type = "p0.counter"

    @state()
    def step(self, ctx):
        while ctx.state.n < 5:
            ctx.state.n += 1
            ctx.commit()


class Brittle(StandardExecutor[FanState]):
    """Raises ``ValueError`` for ever."""

    type = "p0.brittle"

    @state()
    def work(self, ctx):
        raise ValueError("boom")


class Fat(StandardExecutor[FanState]):
    """Its committed state may be over the commit's bytes budget."""

    type = "p0.fat"

    @state()
    def touch(self, ctx):
        ctx.state.n = 1


# ---- external calls -------------------------------------------------------------------------------


class Call(State):
    phase: str = "idle"
    result: str = ""
    outcome: str = ""
    pad: int = 0


BACKENDS: dict[str, Backend] = {}


class Looker(StandardExecutor[Call]):
    """A computation that may outlive its activation, then a call, only if the activation is live."""

    type = "p0.looker"

    @state()
    def look(self, ctx):
        if ctx.state.phase == "idle":
            if ctx.state.pad:
                time.sleep(ctx.state.pad / 1000)  # a computation that outlives the stall bound
            current().check_live()
            ctx.state.result = BACKENDS["looker"]()
            ctx.state.phase = "done"


# ---- on the Worker's own activation -----------------------------------------------------------------------------


class Grouped(OnTheWorker):
    """Starts ``sleep 1000``, writes its pid, ignores SIGTERM and blocks (process slots only)."""

    type = "p0.grouped"

    def __init__(self, pidfile: str) -> None:
        self.pidfile = pidfile

    def run(self, act) -> None:
        p = subprocess.Popen(["sleep", "1000"])
        Path(self.pidfile).write_text(str(p.pid))
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        a, _ = socket.socketpair()
        a.recv(1)


class LateCommit(OnTheWorker):
    """At its first activation (``flag`` absent) sleeps ``seconds``, then tries to commit (a
    reclaimed program waking up); later activations commit at once."""

    type = "p0.late"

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
        ex.compute(codec.typed(self.type, {"n": 1}))
        act.commit(ex)


class Ticker(OnTheWorker):
    """Commits every 0.1 s for ever, ignoring its budget (it catches nothing)."""

    type = "p0.ticker"

    def run(self, act) -> None:
        while True:
            _, x = act.state
            time.sleep(0.1)
            ex = act.execution()
            ex.compute(codec.typed(self.type, {"n": x["n"] + 1}))
            act.commit(ex)


class Raiser(OnTheWorker):
    """Raises what ``make(k)`` returns at its k-th activation (1-based), ``None``: commits and
    rests. ``k`` counts activations in this process (a test spy)."""

    type = "p0.raiser"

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
        ex.compute(codec.typed(self.type, {"n": 1}))
        act.commit(ex)


def typed_payload(type_: str, state: Any) -> Payload:
    return codec.typed(type_, state)
