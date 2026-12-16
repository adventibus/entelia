"""A stateful Standard Program (Level 2, sdk.md §4, Core C9): handlers, transitions, typed spawn.

The dispatcher reads orders (``order:<name>``) from its source channel; its handler only queues
them (deferred work, P-3). A transition starts the oldest queued order by spawning a typed job, a
child Standard Program in its initial state (``spawn_typed``, C9.3 clause 4). The job does its work
in its own transition and reports ``done:<name>`` to the dispatcher, whose handler records it.

Control is ``idle`` or ``busy`` (work queued or running); ``handler_graph`` and
``transition_graph`` say which control moves each kind of edge may make (P-2), and the invariant
(every order is queued, running or done, exactly once) is checked on every state (P-6).
"""

from __future__ import annotations

from entelia.program import ChannelEvent, StandardProgram, Transition
from entelia.wire import Payload

DISPATCHER, JOB, SOURCE = "ex.dispatcher", "ex.job", "ex.source"


def text(event: ChannelEvent) -> str:
    [(m, _)] = event.value.items()
    return m.decode()


class Dispatcher(StandardProgram[dict]):
    type = DISPATCHER
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")
    handler_graph = frozenset({("idle", "busy"), ("busy", "idle")})
    transition_graph = frozenset()  # starting a job keeps the dispatcher busy

    def control(self, x):
        return "busy" if x["queue"] or x["running"] else "idle"

    def is_initial(self, x):
        return x == self.initial()

    def initial(self, **params):
        return {"queue": [], "running": [], "done": [], "received": 0}

    def invariant(self, x):
        orders = x["queue"] + x["running"] + x["done"]
        return len(orders) == x["received"] and len(set(orders)) == len(orders)

    def handle(self, view, x, event):
        m = text(event)
        if m.startswith("order:"):
            return {**x, "queue": x["queue"] + [m[6:]], "received": x["received"] + 1}
        if m.startswith("done:") and m[5:] in x["running"]:
            name = m[5:]
            return {**x, "running": [r for r in x["running"] if r != name], "done": x["done"] + [name]}
        return x  # anything else is taken in and kept nowhere

    def transition(self, view, x):
        if not x["queue"]:
            return None
        name, rest = x["queue"][0], x["queue"][1:]
        return Transition({**x, "queue": rest, "running": x["running"] + [name]},
                          lambda ex: ex.spawn_typed(Job, {"order": name, "done": False}))

    def rest(self, view, x):
        return True


class Job(StandardProgram[dict]):
    type = JOB
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def is_initial(self, x):
        return not x["done"]

    def initial(self, order: str = ""):
        return {"order": order, "done": False}

    def transition(self, view, x):
        if x["done"]:
            return None
        [to_dispatcher] = view.endpoints  # the end of the spawn channel
        report = Payload.of(f"done:{x['order']}")
        return Transition({**x, "done": True}, lambda ex: ex.send(to_dispatcher, report))

    def rest(self, view, x):
        return True


class Source(StandardProgram[dict]):
    """The other end of the orders channel: holds nothing, declines everything, rests."""

    type = SOURCE
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def admit(self, view, x, event):
        return False

    def rest(self, view, x):
        return True


PROGRAMS = [Dispatcher, Job, Source]


def initial(orders=("a", "b", "c")):
    from common import m0

    return m0([(DISPATCHER, Dispatcher().make_initial()), (SOURCE, {})],
              [(1, 0, [], [f"order:{o}" for o in orders])])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
