"""A recoverable program (Level 2): Worker failure and restore lose nothing committed (P-7, D7).

The tally sums the numbers it reads from its channel, one per commit: it admits a number only
while it holds fewer than ``window`` (deferred admission, P-3), and a transition widens the
window by one once it is full. Its whole state is in its data, decoded at
every activation; nothing is kept in a Worker. A Worker killed at any moment loses only the
activation it was running: its right is revoked when the lease expires, and another Worker
continues from the last committed state. A restore to a prefix of the journal brings the state
the prefix wrote back, and the messages read after it are unread again, so the tally reaches the
same total.
"""

from __future__ import annotations

from entelia.program import ChannelEvent, StandardProgram, Transition

TALLY, FEEDER = "ex.tally", "ex.feeder"


class Tally(StandardProgram[dict]):
    type = TALLY
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def invariant(self, x):
        return x["total"] == sum(x["items"]) and len(x["items"]) <= x["window"]

    def admit(self, view, x, event):
        return len(x["items"]) < x["window"]

    def handle(self, view, x, event: ChannelEvent):
        [(m, _)] = event.value.items()
        n = int(m.decode())
        return {**x, "items": x["items"] + [n], "total": x["total"] + n}

    def transition(self, view, x):
        if len(x["items"]) < x["window"] or not any(view.endpoints.values()):
            return None
        return Transition({**x, "window": x["window"] + 1})

    def rest(self, view, x):
        return True


class Feeder(StandardProgram[dict]):
    """Holds the other end of the tally's channel; declines everything and rests."""

    type = FEEDER
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def admit(self, view, x, event):
        return False

    def rest(self, view, x):
        return True


PROGRAMS = [Tally, Feeder]


def initial(numbers=range(1, 21)):
    from common import m0

    return m0([(TALLY, {"items": [], "total": 0, "window": 1}), (FEEDER, {})], [(1, 0, [], [str(n) for n in numbers])])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
