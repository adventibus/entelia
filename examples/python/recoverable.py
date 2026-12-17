"""A recoverable program: Worker failure and restore lose nothing committed (P-7, D7).

The tally sums the numbers it reads from its channel: it takes a number only while it holds fewer than
``window``, leaves the others unread, and widens the window by one once it is full. Its whole state is in its
data, decoded at every activation; nothing is kept in a Worker. A Worker killed at any moment loses only what
it had not committed: its right ends when the lease expires, and another Worker continues from the last
committed state. A restore to a prefix of the journal brings back the state the prefix wrote, and the messages
read after it are unread again, so the tally reaches the same total.
"""

from __future__ import annotations

from entelia import HandlerContext, StandardExecutor, State, TransitionContext, Unhandled, handle, state

TALLY, FEEDER = "ex.tally", "ex.feeder"


class TallyState(State):
    items: list[int] = []
    total: int = 0
    window: int = 1


class Tally(StandardExecutor[TallyState]):
    type = TALLY

    def check(self, before: TallyState | None, after: TallyState) -> bool:
        return after.total == sum(after.items) and len(after.items) <= after.window

    @handle()
    def number(self, ctx: HandlerContext[TallyState], message: Unhandled) -> None:
        if len(ctx.state.items) >= ctx.state.window:
            return ctx.defer()
        n = int(message.payload.decode())
        ctx.state.items.append(n)
        ctx.state.total += n

    @state
    def widen(self, ctx: TransitionContext[TallyState]) -> None:
        if len(ctx.state.items) == ctx.state.window and ctx.view.messages():
            ctx.state.window += 1


class FeederState(State):
    pass


class Feeder(StandardExecutor[FeederState]):
    """Holds the other end of the tally's channel; takes nothing and rests."""

    type = FEEDER


PROGRAMS = [Tally, Feeder]


def initial(numbers=range(1, 21)):
    from common import m0

    return m0([(TALLY, TallyState().to_value()), (FEEDER, {})], [(1, 0, [], [str(n) for n in numbers])])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
