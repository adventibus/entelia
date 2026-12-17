"""``StandardExecutor`` on the real Engine, its history checked by the oracle (``start_server``)."""

from __future__ import annotations

import time

import pytest

from entelia import raw
from entelia.standard import Message, StandardExecutor, State, handle, state
from entelia.wire import Init, plus

from .standard_programs import m0
from .test_worker import joined, quiet, states, until, worker


class Ask(Message, tag="ask"):
    key: int


class Answer(Message, tag="answer"):
    key: int


class ClientState(State):
    to: raw.Endpoint
    asked: int = 0
    open: set[int] = set()
    answered: list[int] = []


class Asker(StandardExecutor[ClientState]):
    type = "asker"

    @handle(Answer)
    def answer(self, ctx, m):
        if m.key in ctx.state.open:
            ctx.state.open.remove(m.key)
            ctx.state.answered.append(m.key)

    @state
    def ask(self, ctx):
        while ctx.state.asked < 12:
            ctx.state.asked += 1
            ctx.state.open.add(ctx.state.asked)
            ctx.send(ctx.state.to, Ask(ctx.state.asked))
            ctx.commit()


class ServerState(State):
    served: int = 0


class Slow(StandardExecutor[ServerState]):
    type = "slow"

    @state
    def serve(self, ctx):
        pass

    @handle(Ask)
    def asked(self, ctx, m):
        ctx.state.served += 1


class Relay(State):
    keys: list[int] = []
    via: raw.Endpoint | None = None


class Answerer(StandardExecutor[Relay]):
    type = "answerer"

    @handle(Ask)
    def asked(self, ctx, m):
        ctx.state.via = ctx.via
        ctx.state.keys.append(m.key)

    @state
    def serve(self, ctx):
        for key in ctx.state.keys:
            time.sleep(0.01)  # a plain call to the outside
            ctx.send(ctx.state.via, Answer(key))
        ctx.state.keys = []


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_two_executors_on_the_engine(start_server, isolation):
    server = start_server(m0([("asker", ClientState(to=plus(Init(0))).to_value()), ("answerer", Relay().to_value())],
                             channels=[(0, 1)]))
    admin = server.admin()
    w = worker(server, [Asker(), Answerer()], isolation=isolation)
    t = w.start()
    until(lambda: quiet(admin), what="everything is done")
    s = states(admin)["gen:0"]
    assert sorted(s["answered"]) == list(range(1, 13)) and s["open"] == []
    w.stop()
    joined(t)
