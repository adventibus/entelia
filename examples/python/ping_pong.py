"""Ping-pong over one channel (Level 1).

Two players own the two ends of ``init(0)``. The serving player (``serve``) sends the first ball; each player reads
the balls that arrived, counts them and sends one back, until it has received ``rally``. With
nothing to read, a player rests: a ball written toward it changes its context and makes it
executable again (E12.3).
"""

from __future__ import annotations

from entelia import codec
from entelia.wire import Payload
from entelia.worker import Activation

TYPE = "ex.pingpong"
BALL = Payload.of("ball")


class Player:
    type = TYPE
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        _, x = act.state
        [p] = act.view.endpoints
        incoming = act.view.endpoints[p]
        ex = act.execution()
        if x["serve"] and not x["served"]:
            x = {**x, "served": True}
            ex.comp(codec.typed(TYPE, x))
            ex.send(p, BALL)
        elif incoming:
            ex.read(p, incoming)  # the ball becomes data, then is replaced by the new state
            x = {**x, "received": x["received"] + len(incoming)}
            ex.comp(codec.typed(TYPE, x))
            if x["received"] < x["rally"]:
                ex.send(p, BALL)
        else:
            act.rest()
            return
        act.commit(ex)


PROGRAMS = [Player]


def initial(rally: int = 10):
    from common import m0

    def player(serve: bool):
        return (TYPE, {"serve": serve, "served": False, "received": 0, "rally": rally})

    return m0([player(True), player(False)], [(0, 1)])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
