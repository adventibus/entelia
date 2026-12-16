"""A spawner that allocates with canonical names and hands endpoints over in one commit (Level 1).

In one commit the parent spawns a listener and a speaker, makes a fresh channel with ``dup`` across
its channel to the listener (the listener receives one end), and transfers the other end to the
speaker with ``xfer``: the two children are introduced to each other. The parent knows every
name before it commits: allocation at step ``i`` of commit ``n`` under right ``x`` is
``alloc(x, n, i)`` (K3.1, K3.2), so it writes the peer channel's name into the children's initial
states. The speaker then says ``hello`` through that channel and the listener hears it.
"""

from __future__ import annotations

from entelia import codec
from entelia.wire import Alloc, Endpoint, Payload
from entelia.worker import Activation

PARENT, CHILD = "ex.spawner", "ex.greeter"


class Spawner:
    type = PARENT
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        _, x = act.state
        if x["spawned"]:
            act.rest()
            return
        ex = act.execution()
        # Positions in this commit: 1 comp, 2 spawn listener, 3 spawn speaker, 4 dup, 5 xfer, 6 comp.
        peer = Alloc(ex.x, ex.n, 4)
        listener = codec.typed(CHILD, {"role": "listen", "peer": [peer.x, peer.n, peer.i], "heard": []})
        speaker = codec.typed(CHILD, {"role": "speak", "peer": [peer.x, peer.n, peer.i], "said": False})
        d = act.view.data
        ex.comp(d + listener + speaker)  # a spawn copies a part of the data (D3)
        to_listener = ex.spawn(listener)
        to_speaker = ex.spawn(speaker)
        mine = ex.dup(to_listener)  # the listener receives the other end of the new channel
        assert mine.chan == peer, "the name is canonical"
        ex.xfer(mine, to_speaker)  # ... and the speaker this one
        ex.comp(codec.typed(PARENT, {"spawned": True}))
        act.commit(ex)


class Greeter:
    type = CHILD
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        _, x = act.state
        chan = Alloc(*x["peer"])
        ex = act.execution()
        if x["role"] == "speak" and not x["said"]:
            ex.comp(codec.typed(CHILD, {**x, "said": True}))
            ex.send(Endpoint(chan, "+"), Payload.of("hello"))
        elif x["role"] == "listen" and act.view.endpoints.get(Endpoint(chan, "-")):
            p = Endpoint(chan, "-")
            incoming = act.view.endpoints[p]
            ex.read(p, incoming)
            ex.comp(codec.typed(CHILD, {**x, "heard": x["heard"] + [m.decode() for m in incoming]}))
        else:
            act.rest()
            return
        act.commit(ex)


PROGRAMS = [Spawner, Greeter]


def initial():
    from common import m0

    return m0([(PARENT, {"spawned": False})])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
