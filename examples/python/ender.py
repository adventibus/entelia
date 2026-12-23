"""A two-phase ender (Level 1): return the endpoint, then ``terminate`` (C3.6, K7, D-I).

An executor ends only by its own ``terminate``, which needs a view that owns no endpoint, at commit
``n = 0`` of a right, observed closed (D3). The ender owns one end ``e`` of a channel to a keeper.
Phase 1: ``transfer(e, e)`` returns ``e`` to the owner of ``ē`` (the keeper), in a commit of its own.
Phase 2, in the next activation (a new right, ``n = 0``): its view is closed, so it terms. The
keeper, now owning both ends of an empty channel, closes it.
"""

from __future__ import annotations

from entelia import codec, raw

ENDER, KEEPER = "ex.ender", "ex.keeper"


class Ender(raw.Executor):
    type = ENDER

    def execute(self, activation: raw.Activation) -> None:
        ex = raw.Execution(activation)
        if activation.view.endpoints:
            for e in list(activation.view.endpoints):
                ex.transfer(e, e)  # to the owner of ē
            ex.compute(codec.typed(ENDER, {"phase": "returned"}))
            activation.commit(ex)
            return  # release: terminate needs the next right's first commit (n = 0)
        ex.terminate()
        activation.commit(ex)


class Keeper(raw.Executor):
    type = KEEPER

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        ex = raw.Execution(activation)
        ends = activation.view.endpoints
        for p in ends:
            if p.sign == "+" and p.dual in ends and not ends[p] and not ends[p.dual]:
                ex.close(p.chan)
        if not ex.steps:
            activation.commit(raw.Execution(activation))  # a rest
            return
        ex.compute(codec.typed(KEEPER, {"closed": x["closed"] + len(ex.steps)}))
        activation.commit(ex)


PROGRAMS = [Ender, Keeper]


def initial():
    from common import m0

    return m0([(ENDER, {"phase": "holding"}), (KEEPER, {"closed": 0})], [(0, 1)])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
