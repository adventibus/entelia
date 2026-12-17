"""Checked by a type checker, not run: what it must know of an executor written with the SDK."""
from typing import assert_type

from entelia.raw import Endpoint
from entelia.standard import HandlerContext, Message, StandardExecutor, State, TransitionContext, handle, state


class Ask(Message):
    n: int


class Job(State):
    via: Endpoint
    n: int


class Jobs(State):
    open: list[Job] = []


class Worker(StandardExecutor[Jobs]):
    type = "typed.worker"

    @handle(Ask)
    def asked(self, ctx: HandlerContext[Jobs], m: Ask) -> None:
        assert_type(ctx.state, Jobs)
        assert_type(m.n, int)
        ctx.state.open.append(Job(ctx.via, m.n))
        ctx.send(ctx.via, Ask(1))  # type: ignore[attr-defined]  # a handler sends nothing

    @state
    def work(self, ctx: TransitionContext[Jobs]) -> None:
        for job in ctx.state.open:
            ctx.send(job.via, Ask(n=job.n + 1))
        ctx.state.open = []
        Job(n="x", via=None)  # type: ignore[arg-type]  # the constructor is known
        ctx.commit()
