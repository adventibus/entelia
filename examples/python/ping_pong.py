"""Ping-pong over one channel (Level 1).

Two players own the two ends of ``init(0)``. The serving player (``serve``) sends the first ball; each player reads
the balls that arrived, counts them and sends one back, until it has received ``rally``. With
nothing to read, a player rests: a ball written toward it changes its context and makes it
executable again (E12.3).
"""

from __future__ import annotations

from entelia import codec, raw
from entelia.wire import Payload

TYPE = "ex.pingpong"
BALL = Payload.of("ball")


class Player(raw.Executor):
    type = TYPE

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        [p] = activation.view.endpoints
        incoming = activation.view.endpoints[p]
        ex = raw.Execution(activation)
        if x["serve"] and not x["served"]:
            x = {**x, "served": True}
            ex.compute(codec.typed(TYPE, x))
            ex.send(p, BALL)
        elif incoming:
            ex.read(p, incoming)  # the ball becomes data, then is replaced by the new state
            x = {**x, "received": x["received"] + len(incoming)}
            ex.compute(codec.typed(TYPE, x))
            if x["received"] < x["rally"]:
                ex.send(p, BALL)
        else:
            activation.commit(raw.Execution(activation))  # a rest
            return
        activation.commit(ex)


PROGRAMS = [Player]


def initial(rally: int = 10):
    from common import m0

    def player(serve: bool):
        return (TYPE, {"serve": serve, "served": False, "received": 0, "rally": rally})

    return m0([player(True), player(False)], [(0, 1)])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
