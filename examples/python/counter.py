"""A counter: one activation, several commits, then a rest (Level 1, sdk.md §3).

Each commit computes the next count. The local view advances only by the counter's own commits,
so the loop reads its own last state from it. At ``limit`` it commits the empty execution, a rest
(E12.3): it is no longer executable until something changes its context, and nothing does.
Returning without that commit would only release the right: the counter would be offered again.
"""

from __future__ import annotations

from entelia import codec, raw

TYPE = "ex.counter"


class Counter(raw.Executor):
    type = TYPE

    def execute(self, activation: raw.Activation) -> None:
        while True:  # each commit returns once applied; the activation ends by raising
            _, x = codec.decode_typed(activation.view.data)
            execution = raw.Execution(activation)
            if x["count"] >= x["limit"]:
                activation.commit(execution)  # the empty execution: a rest
                return
            execution.compute(codec.typed(TYPE, {**x, "count": x["count"] + 1}))
            activation.commit(execution)


PROGRAMS = [Counter]


def initial(counters: int = 3, limit: int = 10):
    from common import m0

    return m0([(TYPE, {"count": 0, "limit": limit})] * counters)


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
