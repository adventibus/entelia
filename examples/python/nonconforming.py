"""A non-conforming Worker: illegal and stale commits, sent past the SDK's local checks (Level 0).

The Engine checks every commit itself (D3, D6); the SDK's local check is a convenience. This
Worker talks to the Engine API with the raw client and proposes, on one executor:

1. a ``write`` through an endpoint it does not own — ``422 illegal_step``, premise
   ``endpoint_not_owned``;
2. a ``read`` of a message that has not arrived — ``payload_mismatch``;
3. a ``term`` while the view still owns an endpoint — refused;
4. a legal commit, then the same proposal again under the old ``n`` — ``409 stale_right`` (the
   right is ``(worker, right, n)`` exactly, D-3);
5. a commit under a right it has released — ``409 stale_right``.

Nothing refused is applied: the journal holds only the legal commit. Every answer is returned so
a test (or a reader) can compare it with the API document.
"""

from __future__ import annotations

from typing import Any

from entelia import codec, errors
from entelia.client import EngineClient
from entelia.wire import Comp, Endpoint, Init, Payload, Read, Term, Write

TYPE = "ex.victim"


def answer(call) -> Any:
    try:
        return ("applied", call().record)
    except errors.IllegalStepError as e:
        return ("illegal_step", e.index, e.premise)
    except errors.EnteliaError as e:
        return (e.code,)


def misbehave(engine: EngineClient, executor: str = "gen:0", worker: str = "nonconforming") -> dict[str, Any]:
    right = engine.acquire(worker, executor=executor, lease_ms=30_000)
    assert right is not None
    [mine] = right.view.endpoints
    results = {
        "not owned": answer(lambda: engine.commit(right, [Write(Endpoint(Init(99), "+"), Payload.zero, Payload.zero)])),
        "not arrived": answer(lambda: engine.commit(right, [Read(mine, Payload.zero, Payload.of("ghost"))])),
        "term while owning": answer(lambda: engine.commit(right, [Term()])),
    }
    legal = [Comp(codec.typed(TYPE, {"touched": 1}))]
    applied = engine.commit(right, legal)
    results["legal"] = ("applied", applied.record)
    results["old n"] = answer(lambda: engine.commit(right, legal))  # `right` still says n = 0
    assert applied.right is not None
    engine.release(applied.right)
    results["released"] = answer(lambda: engine.commit(applied.right, legal))
    return results


def initial():
    from common import m0

    return m0([(TYPE, {"touched": 0}), (TYPE, {"touched": 0})], [(0, 1)])


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--engine", default="http://127.0.0.1:7400")
    ap.add_argument("--token-file", default="worker.token")
    ap.add_argument("--write-m0", metavar="PATH")
    args = ap.parse_args()
    if args.write_m0:
        Path(args.write_m0).write_text(json.dumps(initial(), indent=2) + "\n")
    else:
        client = EngineClient(args.engine, Path(args.token_file).read_text().strip())
        print(json.dumps(misbehave(client), indent=2))
