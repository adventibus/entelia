"""The API-only Worker of scenario 11 (core-realization.md §5, verification.md §8): the Leaf
witness (``witnesses.Leaf``) reimplemented against the API document alone, on the standard-library
Worker of ``sdk/python/tests/interop_worker.py`` (its hand-written CBOR and payloads). It imports
nothing from the SDK or from the witnesses.

The translation is C9.3's as the SDK makes it with its default schedule (``sdk.md`` §4.3): intake
of each channel occurrence in canonical endpoint and message order (``[read, comp]``), then one
transition (a reply, else the X4.3 observation), then the final ``comp``; a rest when nothing was
taken and the Leaf may rest. A Leaf with a plan or an awaited answer is not run here (released, as
an unhosted type is): the scenario's leaves have none. The SDK's C9 runtime checks are not
repeated: they check the program, not the infrastructure.

It acquires leaf executors by name, as the test lists them, rather than whatever the Engine
offers: an offered executor of another type would come back at once to whichever Worker asks.
The test kills it by ``kill()``: it sends nothing more, releasing nothing (a crashed process), and
``abandon`` makes it die holding a right with its next commit computed but not sent."""

from __future__ import annotations

import threading

from tests.interop_worker import InteropWorker, cbor, counts, ep_key, minus, payload, plus, state_of, typed, uncbor

LEAF = "w.leaf"


class Died(Exception):
    """The Worker was killed: nothing more is sent."""


class RightLost(Exception):
    """The right ended under the Worker (revoked or expired): the activation is over."""


def message(value) -> dict[bytes, int]:
    return {cbor(value): 1}


def owned(view: dict, r) -> bool:
    return isinstance(r, dict) and any(r == e["ep"] for e in view["endpoints"])


def dual(r: dict) -> dict:
    return {"chan": r["chan"], "sign": "-" if r["sign"] == "+" else "+"}


def env_kind(env) -> str:
    return "none" if env is None else env[0]


def value_of(m: bytes):
    try:
        return uncbor(m)
    except (ValueError, KeyError, IndexError, TypeError, UnicodeDecodeError):
        return None


def handle(view: dict, x: dict, via: dict, v) -> dict:
    """``Witness.handle`` for a Leaf without a plan or an awaited answer."""
    if not isinstance(v, list) or not v:
        return x
    if v[0] == "env" and len(v) == 2:  # C6.1 acceptance (a Leaf has no entries)
        if x["env"] != ["pending", via] or not owned(view, v[1]):
            return {**x, "log": [*x["log"], ["env-ignored", v[1]]]}
        return {**x, "env": ["endpoint", v[1]], "log": [*x["log"], ["env", v[1]]]}
    if v == ["stop"]:
        y = {**x, "log": [*x["log"], ["stop", via]]}
        return {**y, "plan": x["on_stop"], "wait": None} if x.get("on_stop") else y
    if v[0] == "echo" and len(v) == 2:
        return {**x, "out": [*x["out"], [via, v[1]]]}
    if v[0] == "slot" and len(v) == 3 and isinstance(v[1], str) and owned(view, v[2]):
        return {**x, "slots": {**x["slots"], v[1]: v[2]}, "log": [*x["log"], v]}
    if v[0] == "forward" and len(v) == 3:
        return {**x, "slots": {**x["slots"], f"fwd:{v[1]}": v[2]}, "log": [*x["log"], v]}
    return x


def transition(view: dict, x: dict):
    """``(x', send)`` with ``send`` ``(endpoint, message)`` or ``None``; ``None`` for no transition."""
    if x["out"]:  # reply
        (via, v), rest = x["out"][0], x["out"][1:]
        if not owned(view, via):
            return {**x, "out": rest}, None
        served = x["served"] + 1
        return {**x, "out": rest, "served": served}, (via, message(["re", v, served]))
    env = x["env"]  # observe (X4.3)
    if env_kind(env) == "endpoint" and not x.get("observed") and owned(view, dual(env[1])):
        return {**x, "observed": True, "log": [*x["log"], ["observed-return", env[1]]]}, None
    return None


class ApiLeafWorker(InteropWorker):
    def __init__(self, *a, **kw) -> None:
        super().__init__(*a, **kw)
        self.dead = threading.Event()
        self.abandon = False  # die before the next commit, holding the right
        self.abandoned: dict | None = None  # that commit's body
        self.error: Exception | None = None
        self.on_abandon = None  # called with (self, body) as it dies
        self.on_commit = None  # called with (self, executor, steps) after each commit it made
        self.on_steps = None  # called with (view, executor, steps or None) for each computation
        self.commits: list[tuple[str, int]] = []  # (executor, record) of every commit it made

    def hosted(self) -> dict:
        return {LEAF: self.leaf}

    def kill(self) -> None:
        self.dead.set()

    def call(self, method, path, body=None, query=None):
        if self.dead.is_set():
            raise Died
        if path == "/v1/engine/commit" and self.abandon:
            self.abandoned, self.abandon = body, False
            self.dead.set()
            if self.on_abandon:
                self.on_abandon(self, body)
            raise Died
        status, answer = super().call(method, path, body, query)
        if status == 409 and answer and answer.get("error") == "stale_right":
            raise RightLost
        if path == "/v1/engine/commit" and status == 200:
            self.commits.append((body["executor"], answer["record"]))
            if self.on_commit:
                self.on_commit(self, body["executor"], body["steps"])
        return status, answer

    def activation(self, right, n, view) -> None:
        try:
            super().activation(right, n, view)
        except RightLost:
            pass

    def serve(self, targets) -> threading.Thread:
        """Acquires by name (the acquire's ``executor``) the executable leaves ``targets()`` lists,
        one activation each, until killed."""
        def loop():
            try:
                while not self.dead.is_set():
                    names = targets()
                    for x in names:
                        status, a = self.call("POST", "/v1/engine/acquire",
                                              {"worker": self.worker_id, "executor": x, "lease_ms": self.lease_ms})
                        if status == 200:
                            right = {"executor": a["executor"], "worker": self.worker_id, "right": a["right"]}
                            self.activation(right, a["n"], a["view"])
                        else:  # taken by another Worker, or no longer executable
                            assert status in (404, 409), (status, a)
                    self.dead.wait(0.05)
            except Died:
                pass
            except Exception as e:  # noqa: BLE001 — reported by the test
                self.error = e
        t = threading.Thread(target=loop, name=self.worker_id, daemon=True)
        t.start()
        return t

    def leaf(self, right, view, x):
        out = self._leaf(view, x)
        if self.on_steps:
            self.on_steps(view, right["executor"], None if out is None else out[0])
        return out

    def _leaf(self, view, x):
        if x["plan"] or x["wait"] is not None:
            return None  # not run here
        endpoints = sorted(view["endpoints"], key=lambda e: ep_key(e["ep"]))
        data = typed(LEAF, x)
        steps, k = [], 0
        for e in endpoints:  # intake: every occurrence, in canonical order (none is declined)
            incoming = counts(e["incoming"])
            for m in sorted(incoming):
                for _ in range(incoming[m]):
                    x = handle(view, x, e["ep"], value_of(m))
                    incoming = minus(incoming, {m: 1})
                    steps.append({"op": "read", "ep": e["ep"], "rest": payload(incoming), "value": payload({m: 1})})
                    data = typed(LEAF, x)
                    steps.append({"op": "comp", "data": payload(data)})
                    k += 1
        t = transition(view, x)
        if t is not None:
            x, send = t
            if send is not None:
                via, v = send
                steps.append({"op": "comp", "data": payload(plus(data, v))})
                steps.append({"op": "write", "ep": via, "rest": payload(data), "value": payload(v)})
        if k or t is not None:
            steps.append({"op": "comp", "data": payload(typed(LEAF, x))})
            return steps, [], []
        return ([], [], []) if x.get("rests", True) else None

