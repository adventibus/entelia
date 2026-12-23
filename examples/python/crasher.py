"""A Worker that crashes in the middle of an activation (Level 1, worker.md §4, D7).

The program does its work in two parts inside one activation: it builds a commit, and before
sending it, the process dies (``os._exit``) — the first time only, as recorded in a marker file
outside the model (a crash is a fact about the Worker, not about the executor). Nothing was
committed, so nothing of it exists: the right it held ends when its lease expires (revoke, D6),
the executor is offered again, and another Worker runs the activation from the committed state.
"""

from __future__ import annotations

import os
from pathlib import Path

from entelia import codec, raw

TYPE = "ex.crashy"


class Crashy(raw.Executor):
    type = TYPE
    marker: Path | None = None  # set by whoever runs the crashing Worker

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        if x["steps"] >= x["limit"]:
            activation.commit(raw.Execution(activation))  # a rest
            return
        ex = raw.Execution(activation)
        ex.compute(codec.typed(TYPE, {**x, "steps": x["steps"] + 1}))
        if self.marker is not None and x["steps"] == x["crash_at"] and not self.marker.exists():
            self.marker.write_text(f"crashed holding right {activation.right_id}\n")
            os._exit(17)  # no release, no heartbeat, nothing flushed: as a crash
        activation.commit(ex)


PROGRAMS = [Crashy]


def initial(limit: int = 6, crash_at: int = 3):
    from common import m0

    return m0([(TYPE, {"steps": 0, "limit": limit, "crash_at": crash_at})])


if __name__ == "__main__":
    import sys

    from common import main

    if "--crash-marker" in sys.argv:
        i = sys.argv.index("--crash-marker")
        Crashy.marker = Path(sys.argv[i + 1])
        del sys.argv[i:i + 2]
    main(PROGRAMS, initial(), __doc__)
