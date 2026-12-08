"""A minimal Worker written against the API document alone (verification.md §8, sdk.md §4.6):
standard library only — ``http.client``, ``json``, ``base64`` — and its own deterministic CBOR
for the typed states (architecture.md §3.7, bound by ``tests/vectors/encoding/``). It imports
nothing from the SDK.

It runs three programs by hand: the counter and the ping-pong player of ``programs.py``, and the
Standard Program ``sp.relay`` of ``standard_programs.py`` translated by hand exactly as C9.3:
intake fragments (``[read, comp]`` for a message, ``[comp]`` for an external input, its id in
``inputs``), then the transition fragment, then the final ``comp``; a rest when nothing is left
and the program may rest; otherwise release.

``observe(method, path, body, status, answer)`` is called after every request (tests check the
answer against the API document and record it for the oracle)."""

from __future__ import annotations

import base64
import http.client
import json
import struct
import time
from urllib.parse import urlencode, urlparse

# ---- deterministic CBOR for the data model (RFC 8949 §4.2.1) -------------------------------------


def _head(major: int, n: int) -> bytes:
    if n < 24:
        return bytes([major << 5 | n])
    for size, info, fmt in ((1, 24, ">B"), (2, 25, ">H"), (4, 26, ">I"), (8, 27, ">Q")):
        if n < 1 << (8 * size):
            return bytes([major << 5 | info]) + struct.pack(fmt, n)
    raise ValueError("integer out of range")


MAX_DEPTH = 100  # arrays and maps nested at most this deep (architecture.md §3.7)


def cbor(v, depth: int = 0) -> bytes:
    if v is None:
        return b"\xf6"
    if v is True:
        return b"\xf5"
    if v is False:
        return b"\xf4"
    if isinstance(v, int):
        return _head(0, v) if v >= 0 else _head(1, -1 - v)
    if isinstance(v, bytes):
        return _head(2, len(v)) + v
    if isinstance(v, str):
        b = v.encode()
        return _head(3, len(b)) + b
    if isinstance(v, (list, dict)) and depth >= MAX_DEPTH:
        raise ValueError("nested too deep")
    if isinstance(v, list):
        return _head(4, len(v)) + b"".join(cbor(x, depth + 1) for x in v)
    if isinstance(v, dict):
        if not all(isinstance(k, str) for k in v):
            raise ValueError("map keys must be text")
        items = sorted((cbor(k), cbor(x, depth + 1)) for k, x in v.items())
        return _head(5, len(items)) + b"".join(k + x for k, x in items)
    raise ValueError(f"not in the data model: {v!r}")


def uncbor(b: bytes):
    def item(i: int, depth: int = 0):
        major, info = b[i] >> 5, b[i] & 31
        if major in (4, 5) and depth >= MAX_DEPTH:
            raise ValueError("nested too deep")
        i += 1
        if major == 7:
            return {20: False, 21: True, 22: None}[info], i
        if info < 24:
            n = info
        else:
            size = {24: 1, 25: 2, 26: 4, 27: 8}[info]
            n, i = int.from_bytes(b[i:i + size], "big"), i + size
        if major == 0:
            return n, i
        if major == 1:
            return -1 - n, i
        if major in (2, 3):
            raw, i = b[i:i + n], i + n
            return (raw if major == 2 else raw.decode()), i
        if major == 4:
            out = []
            for _ in range(n):
                x, i = item(i, depth + 1)
                out.append(x)
            return out, i
        if major == 5:
            out = {}
            for _ in range(n):
                k, i = item(i, depth + 1)
                if not isinstance(k, str):
                    raise ValueError("map keys must be text")
                out[k], i = item(i, depth + 1)
            return out, i
        raise ValueError("not in the data model")

    v, end = item(0)
    if end != len(b) or cbor(v) != b:
        raise ValueError("not a deterministic encoding")
    return v


# ---- payloads and typed states (api.md §2) -------------------------------------------------------


def b64(m: bytes) -> str:
    return base64.b64encode(m).decode()


def payload(counts: dict[bytes, int]) -> list:
    return [{"msg": b64(m), "count": c} for m, c in sorted(counts.items()) if c]


def counts(p: list) -> dict[bytes, int]:
    return {base64.b64decode(e["msg"]): e["count"] for e in p}


def typed(type_: str, state) -> dict[bytes, int]:
    return {cbor({"type": type_, "state": state}): 1}


def state_of(data: list):
    """``(τ, s)`` if the data is exactly one typed state."""
    c = counts(data)
    if len(c) != 1 or list(c.values()) != [1]:
        return None
    try:
        v = uncbor(next(iter(c)))
    except (ValueError, KeyError, IndexError, TypeError, UnicodeDecodeError):
        return None
    if not isinstance(v, dict) or set(v) != {"type", "state"}:
        return None
    return v["type"], v["state"]


def plus(a: dict[bytes, int], b: dict[bytes, int]) -> dict[bytes, int]:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + c
    return out


def minus(a: dict[bytes, int], b: dict[bytes, int]) -> dict[bytes, int]:
    out = dict(a)
    for m, c in b.items():
        out[m] -= c
    return {m: c for m, c in out.items() if c}


def ep_key(ep: dict) -> tuple:
    chan = ep["chan"]
    name = (0, chan["init"]) if "init" in chan else (1, *chan["alloc"])
    return (name, 0 if ep["sign"] == "+" else 1)


# ---- the Worker ----------------------------------------------------------------------------------


class InteropWorker:
    def __init__(self, url: str, token: str, worker_id: str, observe=None, idle_retry_ms: int = 200,
                 lease_ms: int = 30_000) -> None:
        u = urlparse(url)
        self.host, self.port = u.hostname, u.port
        self.token = token
        self.worker_id = worker_id
        self.observe = observe
        self.committed = 0
        self.idle_retry_ms = idle_retry_ms
        self.lease_ms = lease_ms
        self.releases: list[dict] = []  # every release body sent, with "committed": whether its activation committed
        self.deadline = float("inf")

    def call(self, method: str, path: str, body=None, query=None):
        conn = http.client.HTTPConnection(self.host, self.port, timeout=30)
        full = path + ("?" + urlencode(query) if query else "")
        data = json.dumps(body).encode() if body is not None else None
        headers = {"Authorization": f"Bearer {self.token}"}
        if data is not None:
            headers["Content-Type"] = "application/json"
        conn.request(method, full, body=data, headers=headers)
        r = conn.getresponse()
        raw = r.read()
        conn.close()
        answer = json.loads(raw) if raw else None
        if self.observe:
            self.observe(method, full, data, r.status, raw)
        return r.status, answer

    def run(self, until, wait_ms: int = 300, timeout: float = 60.0) -> None:
        """Acquire, run one activation, release; until ``until()`` is true (at most ``timeout``
        seconds: a test that stalls fails instead of hanging)."""
        self.deadline = time.monotonic() + timeout
        while not until():
            self.in_time()
            status, a = self.call("POST", "/v1/engine/acquire",
                                  {"worker": self.worker_id, "lease_ms": self.lease_ms, "wait_ms": wait_ms})
            if status == 204:
                continue
            assert status == 200, (status, a)
            right = {"executor": a["executor"], "worker": self.worker_id, "right": a["right"]}
            self.activation(right, a["n"], a["view"])

    def in_time(self) -> None:
        """Every loop checks the deadline: a stalled or spinning test fails instead of hanging."""
        assert time.monotonic() < self.deadline, "the interop Worker made no end within its timeout"

    def activation(self, right: dict, n: int, view: dict) -> None:
        decoded = state_of(view["data"])
        program = self.hosted().get(decoded[0]) if decoded else None
        before = self.committed
        while program is not None:
            self.in_time()
            step = program(right, view, decoded[1])
            if step is None:  # nothing to commit: release
                break
            steps, inputs, after = step
            body = {**right, "n": n, "steps": steps}
            if inputs:
                body["inputs"] = inputs
            status, c = self.call("POST", "/v1/engine/commit", body)
            assert status == 200, (status, c)
            self.committed += 1
            if c.get("ended"):
                return
            if steps == []:
                break  # a rest ends the activation: release
            n, view = c["n"], c["view"]
            decoded = state_of(view["data"])
            for post in after:
                self.call("POST", "/v1/engine/outputs", {**right, **post})
        # An activation that committed nothing waits (or its type is not hosted here): release with
        # a hint, so the scheduler does not offer the executor straight back (worker.md §4.6).
        idle = self.committed == before
        body = {**right, "retry_after_ms": self.idle_retry_ms} if idle else right
        self.releases.append({**body, "committed": not idle})
        self.call("POST", "/v1/engine/release", body)

    def hosted(self) -> dict:
        """The programs this Worker runs, by type; any other type is released at once."""
        return {"test.counter": self.counter, "test.pingpong": self.pingpong, "sp.relay": self.relay,
                "sp.idle": self.idle}

    # sp.idle (standard_programs.Idle): declines every event and rests
    def idle(self, right, view, x):
        return [], [], []

    # counter (programs.Counter): one increment per commit, then a rest at the limit
    def counter(self, right, view, x, limit: int = 20):
        if x["count"] >= limit:
            return [], [], []
        time.sleep(0.005)
        return [{"op": "comp", "data": payload(typed("test.counter", {"count": x["count"] + 1}))}], [], []

    # ping-pong (programs.PingPong)
    def pingpong(self, right, view, x, rally: int = 10):
        [p] = view["endpoints"]
        ep, incoming = p["ep"], counts(p["incoming"])
        ball = {b"ball": 1}
        steps = []
        if x["serve"] and not x["served"]:
            x = {**x, "served": True}
            send = True
        elif incoming:
            steps.append({"op": "read", "ep": ep, "rest": [], "value": payload(incoming)})
            x = {**x, "count": x["count"] + sum(incoming.values())}
            send = x["count"] < rally
        else:
            return [], [], []
        new = typed("test.pingpong", x)
        steps.append({"op": "comp", "data": payload(new)})
        if send:
            steps.append({"op": "comp", "data": payload(plus(new, ball))})
            steps.append({"op": "write", "ep": ep, "rest": payload(new), "value": payload(ball)})
        return steps, [], []

    # sp.relay (standard_programs.Relay), translated by hand as C9.3
    def relay(self, right, view, x):
        tau = "sp.relay"
        inputs = []
        if x["exposed"]:
            status, got = self.call("GET", "/v1/engine/inputs", query=right)
            assert status == 200, got
            inputs = got["inputs"]
        endpoints = sorted(view["endpoints"], key=lambda e: ep_key(e["ep"]))
        steps, taken, declined, k = [], [], set(), 0
        # 2. intake: channel occurrences in canonical endpoint and message order, then inputs
        while True:
            self.in_time()
            event = None
            for e in endpoints:
                for m in sorted(counts(e["incoming"])):
                    if (ep_key(e["ep"]), m) not in declined:
                        event = ("chan", e, m)
                        break
                if event:
                    break
            if event is None:
                for i in inputs:
                    body = base64.b64decode(i["input"])
                    if i["id"] not in taken and body.startswith(b"v:"):  # decode_input
                        event = ("ext", i["id"], body[2:].decode())
                        break
            if event is None:
                break
            value = event[2].decode() if event[0] == "chan" else event[2]
            if event[0] == "chan" and value == "late" and len(x["got"]) < 2:  # admit
                declined.add((ep_key(event[1]["ep"]), event[2]))
                continue
            x = {**x, "got": x["got"] + [value]}  # handle
            if event[0] == "chan":
                e = event[1]
                rest = minus(counts(e["incoming"]), {event[2]: 1})
                steps.append({"op": "read", "ep": e["ep"], "rest": payload(rest), "value": payload({event[2]: 1})})
                e["incoming"] = payload(rest)
            else:
                taken.append(event[1])
            steps.append({"op": "comp", "data": payload(typed(tau, x))})
            k += 1
        # 3. transition: forward what was not forwarded yet, through the endpoint "+"
        out = [e["ep"] for e in endpoints if e["ep"]["sign"] == "+"]
        transition = bool(out) and len(x["got"]) > x["sent"]
        if transition:
            d = typed(tau, x)
            v = {"|".join(x["got"][x["sent"]:]).encode(): 1}
            x = {**x, "sent": len(x["got"])}
            steps.append({"op": "comp", "data": payload(plus(d, v))})
            steps.append({"op": "write", "ep": out[0], "rest": payload(d), "value": payload(v)})
        # 4. the final state; 5. a step, or a rest, or nothing
        if k or transition:
            steps.append({"op": "comp", "data": payload(typed(tau, x))})
            return steps, taken, []
        if not x["exposed"]:
            return [], [], []
        return None
