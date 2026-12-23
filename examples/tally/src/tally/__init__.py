"""Tally: a Worker Package written by a third party on the raw level, with no SEL.

``tally.desk`` is exposed (K4). A client submits inputs ``{"key", "counter", "n"}`` through the External API. In
one commit the desk takes them in, spawns a ``tally.counter`` for each counter name it has not seen, and writes
``{"key", "counter", "n"}`` to that counter. A counter reads what it is sent, adds it, and replies
``{"key", "counter", "total"}``. The desk reads the reply, records the counter's largest total (replies arrive as a
multiset, in no order; a count only grows), and owes the client an output keyed
by the request's key; once that commit is applied it posts the output (outside the model: posting again is
harmless) and drops it from what it owes. The totals are in the desk's committed data, which the client can also
observe (``GET /v1/external/{alias}/data``).

Every committed state is one a new Worker can go on from: inputs are taken in by the commit that records them,
replies by the commit that reads them, and what is owed is in the state until it is posted. So a Worker killed at
any point loses nothing committed, and no count is added twice.
"""

from __future__ import annotations

import json

from entelia import codec, raw
from entelia.wire import Endpoint, Payload

__version__ = "1.0.0"
DESK, COUNTER = "tally.desk", "tally.counter"


def _bytes(value: dict) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def _request(body: bytes) -> tuple[str, str, int] | None:
    try:
        q = json.loads(body)
        key, name, n = q["key"], q["counter"], q["n"]
    except (ValueError, KeyError, TypeError):
        return None
    if isinstance(key, str) and isinstance(name, str) and type(n) is int and 0 <= n < 2**32:
        return key, name, n
    return None


def _each(incoming: Payload) -> list[bytes]:
    """The messages of a payload (a multiset), each as often as it is there, in a fixed order."""
    return [m for m, c in sorted(incoming.items()) for _ in range(c)]


class Desk(raw.Executor):
    type = DESK

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        counters, totals = dict(x["counters"]), dict(x["totals"])
        waiting, owed = list(x["waiting"]), list(x["owed"])
        ex = raw.Execution(activation)
        for ep, incoming in sorted(activation.view.endpoints.items(), key=lambda e: str(e[0].to_json())):
            if not incoming:
                continue
            ex.read(ep, incoming)                       # the counters' replies
            for m in _each(incoming):
                r = json.loads(m)
                # A payload is a multiset: the replies' order is lost. A count only grows (every n >= 0), so its
                # latest total is the largest one, whatever order the replies are read in.
                totals[r["counter"]] = max(totals.get(r["counter"], 0), r["total"])
                waiting = [w for w in waiting if w != r["key"]]
                owed.append({"key": r["key"], "counter": r["counter"], "total": r["total"], "by": __version__})
        inputs = activation.inputs
        for i in inputs:
            asked = _request(i.body)
            if asked is None:
                owed.append({"key": f"input-{i.id}", "refused": "bad_request", "by": __version__})
                continue
            key, name, n = asked
            if name not in counters:                    # a counter of its own, spawned in this commit
                counters[name] = ex.spawn_data(codec.typed(COUNTER, {"count": 0})).to_json()
            ex.send(Endpoint.from_json(counters[name]), Payload([_bytes({"key": key, "counter": name, "n": n})]))
            waiting.append(key)
        state = {"counters": counters, "totals": totals, "waiting": waiting, "owed": owed}
        if ex.steps or inputs:
            ex.compute(codec.typed(DESK, state))
            activation.commit(ex, inputs=[i.id for i in inputs])
        if not owed:
            return                                      # an exposed executor releases, it never rests (K4)
        for o in owed:                                  # after the commit that owes them is applied
            activation.output(o["key"], _bytes(o))
        done = raw.Execution(activation)
        done.compute(codec.typed(DESK, {**state, "owed": []}))
        activation.commit(done)


class Counter(raw.Executor):
    type = COUNTER

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        count = x["count"]
        ex = raw.Execution(activation)
        for ep, incoming in activation.view.endpoints.items():
            if not incoming:
                continue
            ex.read(ep, incoming)
            replies = []
            for m in _each(incoming):
                q = json.loads(m)
                count += q["n"]
                replies.append(_bytes({"key": q["key"], "counter": q["counter"], "total": count}))
            ex.compute(codec.typed(COUNTER, {"count": count}) + Payload(replies))
            ex.write(ep, Payload(replies))
        if not ex.steps:
            activation.commit(raw.Execution(activation))  # a rest: nothing until a request arrives
            return
        ex.compute(codec.typed(COUNTER, {"count": count}))
        activation.commit(ex)


def initial_desk() -> dict:
    """The desk's initial state, for a system definition that creates one."""
    return {"counters": {}, "totals": {}, "waiting": [], "owed": []}
