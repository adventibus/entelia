"""An ``M0`` builder with messages waiting on channels, and the two programs a Worker written by hand also runs."""

from __future__ import annotations

import base64
from typing import Any

from entelia import (DEFAULT_BUDGET, HandlerContext, StandardExecutor, State, TransitionContext, Unhandled, codec, handle,
                     on_input, raw, state)
from entelia.wire import Input, Payload, Right, View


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


class _Kept(BaseException):
    pass


class _Act:
    budget = DEFAULT_BUDGET

    def __init__(self, view: View, right_id: int, inputs) -> None:
        self.right, self.view = Right("gen:0", "test", right_id, 0, view, 0), view
        self.inputs = lambda: [Input(i, body, 0) for i, body in inputs]

    def commit(self, execution, inputs, refusal=False) -> None:
        self.made = execution.steps, inputs
        raise _Kept


def first_commit(program, view: View, right_id: int = 0, inputs=()) -> tuple[list, list[int]]:
    """The steps and the inputs of the first commit ``program`` makes on ``view``; nothing is applied."""
    act = _Act(view, right_id, inputs)
    try:
        program().execute(raw.Activation(act))
    except _Kept:
        return act.made
    raise AssertionError("no commit")


class IdleState(State):
    pass


class Idle(StandardExecutor[IdleState]):
    """Leaves every message unread and rests: the other end of a channel."""

    type = "sp.idle"


class RelayState(State):
    got: list[str] = []
    sent: int = 0
    exposed: bool = False


class Relay(StandardExecutor[RelayState]):
    """Collects messages and external inputs (``v:<text>``) in ``got``; leaves ``late`` while it holds fewer than
    two; forwards what it has not forwarded yet, joined by ``|``, through its endpoint ``+``.
    ``tests/interop_worker.py`` does the same by hand."""

    type = "sp.relay"

    def accepts_input(self, state: RelayState) -> bool:
        return state.exposed

    @handle()
    def take(self, ctx: HandlerContext[RelayState], message: Unhandled) -> None:
        text = message.payload.decode()
        if text == "late" and len(ctx.state.got) < 2:
            return ctx.defer()
        ctx.state.got.append(text)

    @on_input()
    def put(self, ctx: HandlerContext[RelayState], body: bytes) -> None:
        if not body.startswith(b"v:"):
            return ctx.defer()
        ctx.state.got.append(body[2:].decode())

    @state
    def forward(self, ctx: TransitionContext[RelayState]) -> None:
        out = [p for p in ctx.view.endpoints if p.sign == "+"]
        new = ctx.state.got[ctx.state.sent:]
        if out and new:
            ctx.state.sent = len(ctx.state.got)
            ctx.send(out[0], "|".join(new).encode())
