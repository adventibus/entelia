"""A two-phase ender (Level 1): return the endpoint, then ``term`` (C3.6, K7, D-I).

An executor ends only by its own ``term``, which needs a view that owns no endpoint, at commit
``n = 0`` of a right, observed closed (D3). The ender owns one end ``e`` of a channel to a keeper.
Phase 1: ``xfer(e, e)`` returns ``e`` to the owner of ``ē`` (the keeper), in a commit of its own.
Phase 2, in the next activation (a new right, ``n = 0``): its view is closed, so it terms. The
keeper, now owning both ends of an empty channel, closes it.
"""

from __future__ import annotations

from entelia import codec
from entelia.worker import Activation

ENDER, KEEPER = "ex.ender", "ex.keeper"


class Ender:
    type = ENDER
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        ex = act.execution()
        if act.view.endpoints:
            for e in list(act.view.endpoints):
                ex.xfer(e, e)  # to the owner of ē
            ex.comp(codec.typed(ENDER, {"phase": "returned"}))
            act.commit(ex)
            return  # release: term needs the next right's first commit (n = 0)
        ex.term()
        act.commit(ex)


class Keeper:
    type = KEEPER
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        _, x = act.state
        ex = act.execution()
        ends = act.view.endpoints
        for p in ends:
            if p.sign == "+" and p.dual in ends and not ends[p] and not ends[p.dual]:
                ex.close(p.chan)
        if not ex.steps:
            act.rest()
            return
        ex.comp(codec.typed(KEEPER, {"closed": x["closed"] + len(ex.steps)}))
        act.commit(ex)


PROGRAMS = [Ender, Keeper]


def initial():
    from common import m0

    return m0([(ENDER, {"phase": "holding"}), (KEEPER, {"closed": 0})], [(0, 1)])


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
