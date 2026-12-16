"""A counter that rests (Level 1, sdk.md §3).

Each commit writes the next count; at ``limit`` the counter commits ``[]`` (a rest, E12.3): it is
no longer executable until something changes its context, and nothing does.
"""

from __future__ import annotations

from entelia import codec
from entelia.worker import Activation

TYPE = "ex.counter"


class Counter:
    type = TYPE
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        while not act.ended and not act.stopping:
            _, x = act.state
            if x["count"] >= x["limit"]:
                act.rest()
                return
            ex = act.execution()
            ex.comp(codec.typed(TYPE, {**x, "count": x["count"] + 1}))
            act.commit(ex)


PROGRAMS = [Counter]


def initial(counters: int = 3, limit: int = 10):
    from common import m0

    return m0([(TYPE, {"count": 0, "limit": limit})] * counters)


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
