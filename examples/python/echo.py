"""An exposed echo using the External API (Level 1, K4, api.md §4).

The echo is exposed under the alias ``echo``. Clients submit inputs; the Worker holding the echo
takes in every pending input with a ``comp`` and lists the ids in its commit, which marks them
taken in the same transaction (P-5); only after the commit is applied does it post one output per
input, keyed by the input id (posting again is harmless: the first output per key is kept). The
outputs it owes are in its state until they are posted, so a Worker that stops in between loses
none. An exposed executor waiting for input never rests: with nothing to do it releases.
"""

from __future__ import annotations

from entelia import codec
from entelia.worker import Activation

ECHO = "ex.echo"


class Echo:
    type = ECHO
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")

    def run(self, act: Activation) -> None:
        inputs = act.inputs()
        _, x = act.state
        echoed, owed = x["echoed"] + len(inputs), x.get("owed", []) + [[i.id, i.body] for i in inputs]
        if inputs:
            ex = act.execution()
            ex.comp(codec.typed(ECHO, {"echoed": echoed, "owed": owed}))
            act.commit(ex, inputs=[i.id for i in inputs])
        if not owed:
            return  # release, never rest (K4)
        for id_, body in owed:
            act.output(f"echo-{id_}", b"echo:" + body)
        ex = act.execution()
        ex.comp(codec.typed(ECHO, {"echoed": echoed}))
        act.commit(ex)


PROGRAMS = [Echo]


def initial():
    from common import m0

    return m0([(ECHO, {"echoed": 0})], exposure={"echo": 0})


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
