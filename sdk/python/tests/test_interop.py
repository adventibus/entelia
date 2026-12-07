"""Interoperability (verification.md §8, criteria 10 and 14): a Worker written against the API
document alone (``interop_worker.py``: standard library only) runs the counter, the ping-pong
players and a Standard Program translated by hand as C9.3, alongside and alternately with SDK
Workers on the same executors; each continues from the state the other committed. Every answer
it gets is checked against the API document, and every run is replayed on the oracle."""

from __future__ import annotations

import json
import threading
from collections import Counter as Tally

import httpx
import pytest

from entelia import codec
from entelia.program import translate
from entelia.wire import Payload, View, step_from_json
from entelia.worker import Worker

from . import interop_worker as raw
from .conftest import REPO, conforms
from .programs import Counter, PingPong
from .programs import m0 as typed_m0
from .standard_programs import Idle, Relay, m0
from .test_program import FAST, states, until

VECTORS = json.loads((REPO / "tests" / "vectors" / "encoding" / "cbor.json").read_text())["vectors"]
INVALID = json.loads((REPO / "tests" / "vectors" / "encoding" / "invalid.json").read_text())["vectors"]


def from_vector(v):
    if isinstance(v, list):
        return [from_vector(x) for x in v]
    if isinstance(v, dict):
        (kind, content), = v.items()
        return {"bytes": lambda: bytes.fromhex(content), "int": lambda: int(content),
                "map": lambda: {k: from_vector(x) for k, x in content}}[kind]()
    return v


@pytest.mark.parametrize("vector", VECTORS, ids=[v["name"] for v in VECTORS])
def test_the_hand_written_cbor_meets_the_vectors(vector):
    value, cbor = from_vector(vector["value"]), bytes.fromhex(vector["cbor"])
    assert raw.cbor(value) == cbor
    assert raw.uncbor(cbor) == value


@pytest.mark.parametrize("vector", INVALID, ids=[v["name"] for v in INVALID])
def test_the_hand_written_cbor_rejects_the_invalid_vectors(vector):
    with pytest.raises((ValueError, KeyError, IndexError, UnicodeDecodeError)):
        raw.uncbor(bytes.fromhex(vector["cbor"]))


def test_the_hand_written_cbor_refuses_values_outside_the_data_model():
    deep: list = []
    for _ in range(raw.MAX_DEPTH):
        deep = [deep]
    for value in ({1: "int key"}, {b"k": "bytes key"}, deep, 1.5):
        with pytest.raises(ValueError):
            raw.cbor(value)


def observer(server):
    """Checks each answer against the API document and records it for the oracle."""
    lock = threading.Lock()

    def observe(method, path, body, status, answer):
        request = httpx.Request(method, server.url + path, content=body or b"")
        response = httpx.Response(status, content=answer, request=request,
                                  headers={"content-type": "application/json"} if answer else {})
        with lock:
            conforms(response)
            server.transcript(response)

    return observe


def interop(server, worker_id: str = "api-only") -> raw.InteropWorker:
    return raw.InteropWorker(server.url, server.token("worker.token"), worker_id, observe=observer(server))


def transcript_commits(server) -> list[dict]:
    lines = server.transcript.path.read_text().splitlines()
    return [json.loads(line)["commit"] for line in lines if line.startswith('{"commit"')]


def commits_per_actor(admin) -> Tally:
    return Tally(r["actor"] for r in admin.journal(limit=1000)["records"] if r["steps"])


def test_counter_and_ping_pong_with_an_sdk_worker_alongside(start_server):
    server = start_server(typed_m0(
        [("test.counter", {"count": 0})] * 3
        + [("test.pingpong", {"count": 0, "serve": True, "served": False}),
           ("test.pingpong", {"count": 0, "serve": False, "served": False})],
        channels=[(3, 4)],
    ), oracle=True)
    admin = server.admin()
    sdk = Worker(server.url, [Counter(20, pause=0.005), PingPong(10)], client=server.engine(),
                 worker_id="sdk", max_activations=2, **FAST)
    t = sdk.start()
    api_only = interop(server)
    done = lambda: not admin.executable() and not admin.rights()
    failures: list[BaseException] = []

    def run_api_only() -> None:
        try:
            api_only.run(done)
        except BaseException as e:  # noqa: BLE001 — re-raised in the test's thread below
            failures.append(e)

    api = threading.Thread(target=run_api_only, daemon=True)
    api.start()
    until(lambda: done() or failures, 60, "all programs rest")
    sdk.stop()
    t.join(15)
    api.join(15)
    assert not t.is_alive() and not api.is_alive()
    if failures:
        raise failures[0]
    s = {e: v[1] for e, v in states(admin).items()}
    assert [s[f"gen:{k}"]["count"] for k in range(3)] == [20, 20, 20]
    assert (s["gen:3"]["count"], s["gen:4"]["count"]) == (9, 10)
    assert [commits_per_actor(admin)[f"gen:{k}"] for k in range(3)] == [20, 20, 20], "each increment once"
    by = Tally(c["worker"] for c in transcript_commits(server) if c["steps"])
    assert by["api-only"] > 0 and by["sdk"] > 0, f"both Workers committed: {by}"


RELAY = [("sp.relay", {"got": [], "sent": 0, "exposed": True}), ("sp.idle", {}),
         ("sp.relay", {"got": [], "sent": 0, "exposed": False})]
RELAY_CHANNELS = [(1, 0, [], ["a", "late"]), (0, 2)]


def test_a_standard_program_translated_by_hand(start_server):
    """The API-only Worker's commits are C9.3's: one with a channel ``[read, comp]`` and an
    external ``[comp]`` listed in ``inputs``, then a transition that writes, then the final
    ``comp``; ``late`` declined and taken in by a later commit; a rest by the executor that may
    rest. They equal the SDK's translation of the same view. Then an SDK Worker continues."""
    server = start_server(m0(RELAY, RELAY_CHANNELS, exposure={"r": 0}), oracle=True)
    admin, ext = server.admin(), server.external("r")
    x_id, junk = ext.submit("r", b"v:x"), ext.submit("r", b"junk")
    api_only = interop(server)
    # Done when gen:0 forwarded ``want`` items and nothing but the exposed gen:0 is executable.
    relayed = lambda want: lambda: (states(admin)["gen:0"][1]["sent"] == want and not admin.rights()
                                    and {e["executor"] for e in admin.executable()} <= {"gen:0"})
    got2 = lambda: states(admin)["gen:2"][1]["got"]
    api_only.run(relayed(3))
    first, second = [c for c in transcript_commits(server) if c["executor"] == "gen:0" and c["steps"]][:2]
    ops = [s["op"] for s in first["steps"]]
    assert ops == ["read", "comp", "comp", "comp", "write", "comp"], ops
    assert first["inputs"] == [x_id]
    assert any(s["op"] == "read" and Payload.from_json(s["value"]) == Payload.of("late") for s in second["steps"])
    assert states(admin)["gen:0"][1]["got"] == ["a", "x", "late"]
    assert ext.status("r", junk)["status"] == "pending"
    assert any(c["executor"] == "gen:2" and c["steps"] == [] for c in transcript_commits(server)), "a rest"
    # gen:2 is a Relay too: the forwarded ``late`` waits in its h(p) while it holds fewer than two.
    assert got2() == ["a|x"]
    assert [Payload.from_json(c["plus"]["h"]) for c in admin.channels() if c["name"] == {"init": 1}] == [Payload.of("late")]
    # The same view through the SDK's translation gives the same steps.
    acquire = next(a for a in (json.loads(line).get("acquire") for line in server.transcript.path.read_text().splitlines())
                   if a and a["executor"] == "gen:0")
    sdk = translate(Relay(), View.from_json(acquire["view"]), acquire["right"], 0,
                    [(x_id, b"v:x"), (junk, b"junk")])
    assert [s.to_json() for s in sdk.steps] == [step_from_json(s).to_json() for s in first["steps"]]
    assert sdk.inputs == first["inputs"]
    # An SDK Worker continues from the committed state.
    y = ext.submit("r", b"v:y")
    w = Worker(server.url, [Relay, Idle], client=server.engine(), worker_id="sdk", **FAST)
    t = w.start()
    until(relayed(4), 30, "the SDK Worker relays y")
    w.stop()
    t.join(15)
    assert not t.is_alive()
    assert states(admin)["gen:0"][1]["got"] == ["a", "x", "late", "y"]
    assert ext.status("r", y)["status"] == "committed"
    assert got2() == ["a|x", "y", "late"]  # y read first ("late" declined in that commit), then late
    # And the API-only Worker once more after it.
    z = ext.submit("r", b"v:z")
    api_only.run(relayed(5))
    assert states(admin)["gen:0"][1]["got"] == ["a", "x", "late", "y", "z"]
    assert ext.status("r", z)["status"] == "committed"
    assert got2() == ["a|x", "y", "late", "z"]
    # gen:0 stays eligible (exposed, the junk input pending): an activation that commits nothing
    # releases with the hint; one that committed releases without (worker.md §4.6).
    api_only.run(lambda: any(not r["committed"] for r in api_only.releases))
    assert all(r.get("retry_after_ms") == (None if r["committed"] else api_only.idle_retry_ms)
               for r in api_only.releases), api_only.releases
    # Every API-only Relay commit equals the SDK's translation of its pre-commit view.
    bodies = {x_id: b"v:x", junk: b"junk", y: b"v:y", z: b"v:z"}
    events = [json.loads(line) for line in server.transcript.path.read_text().splitlines()]
    views = {}  # (executor, right, n) -> the view that commit n is made on
    for e in events:
        if "acquire" in e:
            a = e["acquire"]
            views[(a["executor"], a["right"], 0)] = a["view"]
        elif "commit" in e and e["commit"]["view"] is not None:
            c = e["commit"]
            views[(c["executor"], c["right"], c["n"] + 1)] = c["view"]
    mine = [e["commit"] for e in events if "commit" in e and e["commit"]["worker"] == "api-only"
            and e["commit"]["executor"] in ("gen:0", "gen:2")]
    assert len(mine) >= 4
    for c in mine:
        pending = [(i, bodies[i]) for i in (*c["inputs"], junk) if i in bodies]
        sdk = translate(Relay(), View.from_json(views[(c["executor"], c["right"], c["n"])]), c["right"], c["n"],
                        pending)
        assert [s.to_json() for s in sdk.steps] == [step_from_json(s).to_json() for s in c["steps"]], c
        assert sdk.inputs == c["inputs"]
