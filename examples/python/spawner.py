"""A spawner that allocates with canonical names and hands endpoints over in one commit (Level 1).

In one commit the parent spawns a listener and a speaker, makes a fresh channel with ``duplicate`` across
its channel to the listener (the listener receives one end), and transfers the other end to the
speaker with ``transfer``: the two children are introduced to each other. The parent knows every
name before it commits: allocation at step ``i`` of commit ``n`` under right ``x`` is
``alloc(x, n, i)`` (K3.1, K3.2), so it writes the peer channel's name into the children's initial
states. The speaker then says ``hello`` through that channel and the listener hears it.
"""

from __future__ import annotations

from entelia import codec, raw
from entelia.wire import Alloc, Endpoint, Payload

PARENT, CHILD = "ex.spawner", "ex.greeter"


class Spawner(raw.Executor):
    type = PARENT

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        if x["spawned"]:
            activation.commit(raw.Execution(activation))  # a rest
            return
        ex = raw.Execution(activation)
        # Positions in this commit: 1 compute, 2 spawn listener, 3 spawn speaker, 4 duplicate, 5 transfer, 6 compute.
        peer = Alloc(ex.x, ex.n, 4)
        listener = codec.typed(CHILD, {"role": "listen", "peer": [peer.x, peer.n, peer.i], "heard": []})
        speaker = codec.typed(CHILD, {"role": "speak", "peer": [peer.x, peer.n, peer.i], "said": False})
        d = activation.view.data
        ex.compute(d + listener + speaker)  # a spawn copies a part of the data (D3)
        to_listener = ex.spawn(listener)
        to_speaker = ex.spawn(speaker)
        mine = ex.duplicate(to_listener)  # the listener receives the other end of the new channel
        assert mine.chan == peer, "the name is canonical"
        ex.transfer(mine, to_speaker)  # ... and the speaker this one
        ex.compute(codec.typed(PARENT, {"spawned": True}))
        activation.commit(ex)


class Greeter(raw.Executor):
    type = CHILD

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        chan = Alloc(*x["peer"])
        ex = raw.Execution(activation)
        if x["role"] == "speak" and not x["said"]:
            ex.compute(codec.typed(CHILD, {**x, "said": True}))
            ex.send(Endpoint(chan, "+"), Payload.of("hello"))
        elif x["role"] == "listen" and activation.view.endpoints.get(Endpoint(chan, "-")):
            p = Endpoint(chan, "-")
            incoming = activation.view.endpoints[p]
            ex.read(p, incoming)
            ex.compute(codec.typed(CHILD, {**x, "heard": x["heard"] + [m.decode() for m in incoming]}))
        else:
            activation.commit(raw.Execution(activation))  # a rest
            return
        activation.commit(ex)


PROGRAMS = [Spawner, Greeter]


def initial():
    from common import m0

    return m0([(PARENT, {"spawned": False})])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
