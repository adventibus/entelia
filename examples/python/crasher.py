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

from entelia import codec
from entelia.worker import Activation

TYPE = "ex.crashy"


class Crashy:
    type = TYPE
    failure_contract = ("no refusal transition: a failing activation commits nothing and is retried; "
                        "an executor that cannot progress is reported stuck, unchanged")
    marker: Path | None = None  # set by whoever runs the crashing Worker

    def run(self, act: Activation) -> None:
        _, x = act.state
        if x["steps"] >= x["limit"]:
            act.rest()
            return
        ex = act.execution()
        ex.comp(codec.typed(TYPE, {**x, "steps": x["steps"] + 1}))
        if self.marker is not None and x["steps"] == x["crash_at"] and not self.marker.exists():
            self.marker.write_text(f"crashed holding right {act.right.x}\n")
            os._exit(17)  # no release, no heartbeat, nothing flushed: as a crash
        act.commit(ex)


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
