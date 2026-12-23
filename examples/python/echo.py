"""An exposed echo using the External API (Level 1, K4, api.md §4).

The echo is exposed under the alias ``echo``. Clients submit inputs; the Worker holding the echo
takes in every pending input with a ``compute`` and lists the ids in its commit, which marks them
taken in the same transaction (P-5). Only after that commit is applied does it post one output per
input, keyed by the input id (``activation.output``: K4 egress, outside the model; posting again is
harmless, the first output per key is kept). The outputs it owes are in its state until they are
posted, so a Worker that stops in between loses none. An exposed executor waiting for input never
rests: with nothing to do it returns, which releases the right.
"""

from __future__ import annotations

from entelia import codec, raw

ECHO = "ex.echo"


class Echo(raw.Executor):
    type = ECHO

    def execute(self, activation: raw.Activation) -> None:
        inputs = activation.inputs
        _, x = codec.decode_typed(activation.view.data)
        echoed, owed = x["echoed"] + len(inputs), x.get("owed", []) + [[i.id, i.body] for i in inputs]
        if inputs:
            execution = raw.Execution(activation)
            execution.compute(codec.typed(ECHO, {"echoed": echoed, "owed": owed}))
            activation.commit(execution, inputs=[i.id for i in inputs])
        if not owed:
            return  # release, never rest (K4)
        for id_, body in owed:
            activation.output(f"echo-{id_}", b"echo:" + body)
        execution = raw.Execution(activation)
        execution.compute(codec.typed(ECHO, {"echoed": echoed}))
        activation.commit(execution)


PROGRAMS = [Echo]


def initial():
    from common import m0

    return m0([(ECHO, {"echoed": 0})], exposure={"echo": 0})


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
