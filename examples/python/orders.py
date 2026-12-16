"""The dispatcher of ``dispatcher.py``, declared with the Program API (sdk.md §7).

Orders arrive on the dispatcher's source channel. A handler only queues them; a transition starts
the oldest one by spawning a job, a child program in its initial state. The job reports back
through the spawn channel and ends its own work; the dispatcher's handler records the report.

What the declaration gives, without restating it: the state class is the encoding and the initial
state; ``@handle`` declares which messages are taken in and in which control states (C9 ``Admit``,
``H``, ``R_h``); ``@transition`` declares the commits (``T``, ``R_t``); ``@invariant`` is checked on
every state. A message no handler takes stays on its channel (deferred admission).

The tutorial (docs/tutorial.md) walks through this file.
"""

from __future__ import annotations

from enum import Enum

from entelia import Endpoint, Message, Program, State, codec, handle, invariant, transition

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


class Dispatcher(Program[DispatcherState]):
    type = DISPATCHER
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")
    control = "phase"

    @handle(Order, target=Phase.BUSY)
    def take_order(self, ctx, order):
        ctx.state.queue.append(order.name)
        ctx.state.received += 1

    @handle(Done, source=Phase.BUSY, target={Phase.BUSY, Phase.IDLE},
            when=lambda ctx, done: done.name in ctx.state.running)
    def record_done(self, ctx, done):
        s = ctx.state
        s.running.remove(done.name)
        s.done.append(done.name)
        s.phase = Phase.BUSY if s.queue or s.running else Phase.IDLE

    @transition(source=Phase.BUSY, when=lambda g: bool(g.state.queue))
    def start_job(self, tx):
        name = tx.state.queue.pop(0)
        tx.state.running.append(name)
        tx.spawn(Job, lambda ends: JobState(order=name, dispatcher=ends.spawn))

    @invariant
    def each_order_once(self, s):
        orders = s.queue + s.running + s.done
        return len(orders) == s.received and len(set(orders)) == len(orders)


# ---- a job ------------------------------------------------------------------------------------------


class JobState(State):
    order: str = ""
    dispatcher: Endpoint | None = None  # the job's end of the spawn channel
    reported: bool = False


class Job(Program[JobState]):
    type = JOB
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    @transition(when=lambda g: not g.state.reported)
    def report(self, tx):
        tx.state.reported = True
        tx.send(tx.state.dispatcher, Done(tx.state.order))


# ---- the other end of the orders channel -------------------------------------------------------------


class SourceState(State):
    pass


class Source(Program[SourceState]):
    """Holds the writing end of the orders channel; takes nothing in and rests."""

    type = SOURCE
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")


PROGRAMS = [Dispatcher, Job, Source]


def initial(orders=("a", "b", "c")):
    from common import m0

    return m0([(DISPATCHER, DispatcherState().to_value()), (SOURCE, SourceState().to_value())],
              [(1, 0, [], [codec.encode(Order(o).to_value()) for o in orders])])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
