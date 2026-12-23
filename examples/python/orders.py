"""A dispatcher and its jobs, with the SDK's standard level (docs/spec/sdk.md §4).

Orders arrive on the dispatcher's source channel. Its handler only queues them; its state function starts
each by spawning a job, a child program in its initial state. A job's whole life is shown:

1. spawned, with its end of a new channel to the dispatcher;
2. it runs on its own, in its own activations;
3. it reports back through that channel and, in the same commit, gives its end back;
4. the dispatcher records the report and, owning both ends of the now empty channel, closes it;
5. the job, its view closed and owning nothing, terminates at the first commit of its next activation.

Executors and channel ownership are part of the model, so their ends are written out, not hidden.

What is committed is the state: the class is its encoding, and its defaults are the initial state. A handler
takes a message into the state and sends nothing. A state function sends, spawns and commits. ``check`` is asked about
every commit. A message no handler takes stays on its channel.

The tutorial (docs/tutorial.md) walks through this file.
"""

from __future__ import annotations

from enum import Enum

from entelia import Endpoint, HandlerContext, Message, StandardExecutor, State, TransitionContext, codec, handle, state

DISPATCHER, JOB, SOURCE = "ex.orders", "ex.order_job", "ex.order_source"


# ---- messages -----------------------------------------------------------------------------------


class Order(Message, tag="order"):
    name: str


class Done(Message, tag="done"):
    name: str


# ---- the dispatcher ------------------------------------------------------------------------------


class Phase(Enum):
    IDLE = "idle"  # nothing queued or running
    BUSY = "busy"


class DispatcherState(State):
    phase: Phase = Phase.IDLE
    queue: list[str] = []
    running: list[str] = []
    done: list[str] = []
    received: int = 0


class Dispatcher(StandardExecutor[DispatcherState]):
    type = DISPATCHER
    control_field = "phase"

    def check(self, before: DispatcherState | None, after: DispatcherState) -> bool:
        """Each order is in one place, once."""
        orders = after.queue + after.running + after.done
        return len(orders) == after.received and len(set(orders)) == len(orders)

    @handle(Order)
    def take_order(self, ctx: HandlerContext[DispatcherState], order: Order) -> None:
        ctx.state.queue.append(order.name)
        ctx.state.received += 1

    @handle(Done)
    def record_done(self, ctx: HandlerContext[DispatcherState], done: Done) -> None:
        ctx.state.running.remove(done.name)
        ctx.state.done.append(done.name)

    @state(Phase.IDLE)
    def idle(self, ctx: TransitionContext[DispatcherState]) -> None:
        self.close_finished(ctx)
        if ctx.state.queue:
            ctx.enter(Phase.BUSY)

    @state(Phase.BUSY)
    def busy(self, ctx: TransitionContext[DispatcherState]) -> None:
        s = ctx.state
        while s.queue:
            name = s.queue.pop(0)
            s.running.append(name)
            ctx.spawn(Job, lambda mine: JobState(order=name, dispatcher=mine))
            ctx.commit()  # each job is its own commit: a Worker that dies here loses none already started
            s = ctx.state
        self.close_finished(ctx)
        if not s.running:
            ctx.enter(Phase.IDLE)

    def close_finished(self, ctx: TransitionContext[DispatcherState]) -> None:
        """Closes each channel to a job that gave its end back: both ends here, nothing on them."""
        ends = set(ctx.view.endpoints)
        for p in sorted(ends, key=lambda e: e.sort_key()):
            if p.sign == "+" and p.dual in ends and not ctx.view.unread(p) and not ctx.view.unread(p.dual):
                ctx.close(p)


# ---- a job ------------------------------------------------------------------------------------------


class JobState(State):
    order: str = ""
    dispatcher: Endpoint | None = None  # the job's end of the channel it was spawned with
    reported: bool = False


class Job(StandardExecutor[JobState]):
    type = JOB

    @state
    def report(self, ctx: TransitionContext[JobState]) -> None:
        s = ctx.state
        if s.dispatcher is not None and not s.reported:
            s.reported = True
            ctx.send(s.dispatcher, Done(s.order))
            ctx.transfer(s.dispatcher, s.dispatcher)  # its end back to the dispatcher, with the report
            s.dispatcher = None
            ctx.commit()
            return  # a terminate is taken only by an activation's first commit
        if s.reported and not ctx.view.endpoints:
            ctx.terminate()


# ---- the other end of the orders channel -------------------------------------------------------------


class SourceState(State):
    pass


class Source(StandardExecutor[SourceState]):
    """Holds the writing end of the orders channel; takes nothing in and rests."""

    type = SOURCE


PROGRAMS = [Dispatcher, Job, Source]


def initial(orders=("a", "b", "c")):
    from common import m0

    return m0([(DISPATCHER, DispatcherState().to_value()), (SOURCE, SourceState().to_value())],
              [(1, 0, [], [codec.encode(Order(o).to_value()) for o in orders])])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
