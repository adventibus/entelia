"""Level 0 (sdk.md §5): every operation through the clients, and errors as the exceptions named
after the API codes; every response checked against the API document (conftest)."""

from __future__ import annotations

import contextlib
import hashlib
import signal

import httpx
import pytest

from entelia import codec, errors
from entelia.client import EngineClient
from entelia.execution import Execution
from entelia.wire import Comp, Init, Payload, Write, minus, plus

from .conftest import CHECKED, conforms, ring


def test_engine_operations(start_server):
    server = start_server(ring(3))
    engine = server.engine()
    before = CHECKED[0]

    right = engine.acquire("w", lease_ms=60_000)
    assert right.executor == "gen:0" and right.n == 0 and right.view.data == Payload.of("e0")
    assert set(right.view.endpoints) == {plus(Init(0)), minus(Init(2))}
    with pytest.raises(errors.RightHeld):
        engine.acquire("w2", executor="gen:0", lease_ms=60_000)
    with pytest.raises(errors.NotLive):
        engine.acquire("w2", executor="gen:9", lease_ms=60_000)
    assert engine.acquire("w2", executor="gen:1", lease_ms=60_000).executor == "gen:1"

    ex = Execution(right.view, right.x, right.n)
    ex.send(plus(Init(0)), Payload.of("m"))
    result = engine.commit(right, ex.steps)
    assert (result.record, result.generation, result.ended) == (1, 0, False)
    assert result.right.n == 1 and result.right.view == ex.view
    with pytest.raises(errors.StaleRight):
        engine.commit(right, ex.steps)  # the same (right, n) again
    assert engine.outcome(right.x, 0).status == "applied"
    o = engine.outcome(right.x, 1)
    assert (o.status, o.possible) == ("not_applied", True)

    with pytest.raises(errors.IllegalStepError) as e:
        engine.commit(result.right, [ex.steps[1]])  # the write again: the data no longer matches
    assert (e.value.index, e.value.premise, e.value.status) == (1, "data_mismatch", 422)

    assert engine.heartbeat("w", [result.right], 30_000) == []
    assert [(r.executor, r.n) for r in engine.rights("w")] == [("gen:0", 1)]
    engine.release(result.right, retry_after_ms=10)
    assert engine.heartbeat("w", [result.right], 30_000) == [result.right]
    with pytest.raises(errors.StaleRight):
        engine.release(result.right)
    assert CHECKED[0] - before >= 14


def test_a_legal_commit_beyond_the_count_range_is_limit_exceeded(start_server):
    """``422 limit_exceeded`` (engine.md §4): the first commit fills ``init(0)+``, whose dual is
    outside the view; the next legal write there cannot be represented. Nothing is applied and
    the right is kept."""
    engine = start_server(ring(3)).engine()
    right = engine.acquire("w", executor="gen:0", lease_ms=60_000)
    many, data = Payload({b"f": 2**64 - 1}), right.view.data
    right = engine.commit(right, [Comp(data + many), Write(plus(Init(0)), data, many)]).right
    one = Payload.of("f")
    with pytest.raises(errors.LimitExceeded) as e:
        engine.commit(right, [Comp(data + one), Write(plus(Init(0)), data, one)])
    assert (e.value.index, e.value.limit, e.value.status) == (2, "count", 422)
    assert engine.outcome(right.x, right.n).status == "not_applied"
    engine.commit(right, [Comp(data)])


def test_external_and_outputs(start_server):
    server = start_server(ring(2, exposed=1))
    engine, x0 = server.engine(), server.external("x0")
    id = x0.submit("x0", b"hello")
    assert x0.status("x0", id) == {"status": "pending"}
    right = engine.acquire("w", executor="gen:0", lease_ms=60_000)
    [pending] = engine.pending_inputs(right)
    assert (pending.id, pending.body) == (id, b"hello")
    ex = Execution(right.view, right.x, right.n)
    ex.compute(right.view.data + Payload([pending.body]))
    result = engine.commit(right, ex.steps, inputs=[id, 99])
    assert result.inputs_ignored == (99,)
    assert x0.status("x0", id)["status"] == "committed"
    assert engine.post_output(result.right, "k", b"bye") is True
    assert engine.post_output(result.right, "k", b"other") is False
    [out] = x0.outputs("x0")
    assert (out["seq"], out["key"], out["output"]) == (1, "k", b"bye")
    assert x0.outputs("x0", after=1) == []
    with pytest.raises(errors.UnknownInput):
        x0.status("x0", 77)
    server.external("x5")
    with pytest.raises(errors.UnknownAlias):
        server.external("x5").submit("x5", b"?")


def test_a_fenced_input_is_refused_or_never_taken_after_a_restore(start_server):
    """E-09 (engine.md §13): a submit fenced to an old generation stores nothing; one fenced before
    a restore is not offered after it, a commit naming it ignores it, and its status is ``fenced``."""
    server = start_server(ring(2, exposed=1))
    engine, admin, x0 = server.engine(), server.admin(), server.external("x0")
    right = engine.acquire("w", executor="gen:0", lease_ms=60_000)
    ex = Execution(right.view, right.x, right.n)
    ex.compute(right.view.data + Payload([b"one"]))
    engine.commit(right, ex.steps)
    old = x0.submit("x0", b"old", expected_generation=0)
    open_ = x0.submit("x0", b"open")
    generation, _ = admin.restore(0, expected_generation=0)
    assert generation == 1
    with pytest.raises(errors.GenerationChanged):
        x0.submit("x0", b"stale", expected_generation=0)
    assert x0.status("x0", old) == {"status": "fenced", "generation": 0}
    right = engine.acquire("w", executor="gen:0", lease_ms=60_000)
    assert [i.id for i in engine.pending_inputs(right)] == [open_]
    ex = Execution(right.view, right.x, right.n)
    ex.compute(right.view.data + Payload([b"open"]))
    assert engine.commit(right, ex.steps, inputs=[old, open_]).inputs_ignored == (old,)
    assert x0.status("x0", old)["status"] == "fenced"


def test_admin_operations(start_server):
    server = start_server(ring(3))
    engine, admin = server.engine(), server.admin()
    right = engine.acquire("w", executor="gen:2", lease_ms=60_000)
    engine.commit(right, [Comp(Payload.of("x"))])
    assert {e["executor"] for e in admin.executable()} >= {"gen:0", "gen:1"}
    assert admin.rights("w")[0]["executor"] == "gen:2"
    assert len(admin.executors()) == 3 and len(admin.channels()) == 3
    journal = admin.journal(from_=1, limit=5)
    assert journal["journal_length"] == 1 and len(journal["records"]) == 1
    admin.set_exposure("user", "gen:1")
    with pytest.raises(errors.AliasInUse):
        admin.set_exposure("other", "gen:1")
    admin.delete_exposure("user")
    admin.revoke("gen:2")
    admin.revoke("gen:2")
    assert admin.rights() == []
    with pytest.raises(errors.BadPrefix):
        admin.restore(5)
    assert admin.restore(0) == (1, 0)
    assert engine.outcome(right.x, 0).status == "rolled_back"
    assert admin.snapshot()["generation"] == 1


def test_worker_credentials_through_the_admin_client(start_server):
    """E-10 (engine.md §18): a credential added, used, disabled with its right revoked, and refused;
    the recorded history, disable included, is checked by the oracle when the test ends."""

    server = start_server(ring(3))
    admin = server.admin()
    digest = hashlib.sha256(b"a-token").hexdigest()
    added = admin.add_worker_credential("a", digest, classes=None)
    assert (added["name"], added["state"]) == ("a", "enabled")
    assert admin.add_worker_credential("a", digest) == added
    engine = EngineClient(server.url, "a-token", hooks=server.hooks)
    server.clients.append(engine)
    right = engine.acquire("a/1", executor="gen:0", lease_ms=60_000)
    result = engine.commit(right, [Comp(Payload.of("x"))])
    listed = admin.worker_credentials()
    assert listed["unrestricted_token"] is True and listed["quiesced"] is False
    assert listed["credentials"][0]["rights"][0]["right"] == right.x
    done = admin.disable_worker_credential("a")
    assert done["credential"]["state"] == "disabled"
    assert done["revoked"] == [{"executor": "gen:0", "right": right.x}]
    with pytest.raises(errors.EnteliaError) as e:
        engine.commit(result.right, [Comp(Payload.of("y"))])
    assert (e.value.status, e.value.details.get("reason")) == (403, "disabled")
    with pytest.raises(errors.EnteliaError) as e:
        admin.add_worker_credential("b", digest)
    assert e.value.status == 409
    assert admin.disable_all_worker_credentials() == {"disabled": [], "revoked": []}


def test_the_oracle_checks_a_credentials_scope(start_server):
    """A credential with classes asks for an executor of another class by name, then for offers. Nothing here
    asserts the answers: the oracle checks the recorded history, and fails it if any executor outside the
    credential's classes was given (engine.md §18). scripts/engine_mutations.py runs this test against servers
    that give one (its scope mutants) and requires that failure; the Engine's own tests assert the answers."""
    tool, agent = (next(iter(dict(codec.typed(t, 0).items()))) for t in ("a.tool", "b.agent"))
    server = start_server(ring(3, data=[agent, tool, agent]))
    server.admin().add_worker_credential("tools", hashlib.sha256(b"tools-token").hexdigest(), classes=["a.tool"])
    engine = EngineClient(server.url, "tools-token", hooks=server.hooks)
    server.clients.append(engine)
    with contextlib.suppress(errors.EnteliaError):
        engine.acquire("tools/1", executor="gen:0", lease_ms=60_000)       # b.agent, by name
    for k in range(3):                                                    # offers: gen:1 is its only a.tool
        with contextlib.suppress(errors.EnteliaError):
            engine.acquire(f"tools/{k + 2}", lease_ms=60_000)


def test_admin_exposure_and_snapshot_at_a_prefix(start_server):
    server = start_server(ring(3, exposed=1))
    engine, admin = server.engine(), server.admin()
    at_m0 = admin.snapshot()
    right = engine.acquire("w", executor="gen:2", lease_ms=60_000)
    engine.commit(right, [Comp(Payload.of("x"))])
    now = admin.snapshot()
    for prefix, expected in [(0, at_m0), (1, now)]:
        state = admin.snapshot(prefix=prefix)
        assert (state["executors"], state["channels"]) == (expected["executors"], expected["channels"])
        assert (state["generation"], state["journal_length"], state["prefix"]) == (0, 1, prefix)
        assert not {"journal", "rights", "issued", "executable"} & state.keys()
    with pytest.raises(errors.BadPrefix):
        admin.snapshot(prefix=2)
    assert admin.snapshot() == now
    admin.set_exposure("a1", "gen:2")
    listed = [{"alias": "a1", "executor": "gen:2"}, {"alias": "x0", "executor": "gen:0"}]
    assert admin.exposure() == {"generation": 0, "exposure": listed}
    admin.restore(0)
    assert admin.exposure() == {"generation": 1, "exposure": listed}
    admin.delete_exposure("a1")
    assert admin.exposure()["exposure"] == listed[1:]


def test_authentication_and_unreachable_servers(start_server):
    server = start_server(ring(1))
    with pytest.raises(errors.Unauthorized):
        EngineClient(server.url, "wrong", hooks=[conforms]).acquire("w", lease_ms=60_000)
    with pytest.raises(errors.Malformed):
        server.engine().acquire("w", lease_ms=10)
    engine = server.engine()
    server.stop(signal.SIGKILL)
    # No connection: certainly no effect.
    with pytest.raises(errors.Unavailable):
        engine.acquire("w", lease_ms=60_000)
    server.start()
    assert engine.acquire("w", lease_ms=60_000) is not None


@pytest.mark.parametrize(
    "answer,expected",
    [
        ((503, {"error": "store_unavailable", "message": "m"}), errors.Unavailable),
        ((503, {"error": "outcome_unknown", "message": "m"}), errors.OutcomeUnknown),
        ((502, None), errors.OutcomeUnknown),
        ((504, "gateway"), errors.OutcomeUnknown),
        ((500, ["not", "an", "object"]), errors.OutcomeUnknown),
        ((418, ["not", "an", "object"]), errors.EnteliaError),
        (httpx.ReadError("reset"), errors.OutcomeUnknown),
        (httpx.RemoteProtocolError("Server disconnected"), errors.OutcomeUnknown),
        (httpx.ReadTimeout("slow"), errors.OutcomeUnknown),
        (httpx.ConnectError("refused"), errors.Unavailable),
    ],
    ids=repr,
)
def test_failures_map_to_certainly_not_applied_or_unknown(answer, expected):
    """api.md §2.1: only a request that certainly had no effect is ``Unavailable``."""

    def handler(request: httpx.Request) -> httpx.Response:
        if isinstance(answer, Exception):
            raise answer
        status, body = answer
        if body is None:
            return httpx.Response(status)
        if isinstance(body, str):
            return httpx.Response(status, text=body)
        return httpx.Response(status, json=body)

    engine = EngineClient("http://engine", "t", transport=httpx.MockTransport(handler))
    with pytest.raises(expected) as e:
        engine.outcome(1, 0)
    assert type(e.value) is expected


def test_guarded_admin_requests_apply_at_most_once(start_server):
    """api.md §2.1: a restore repeated with its ``expected_generation`` does nothing the second
    time; a revoke naming a right ends no newer one."""
    server = start_server(ring(2))
    admin, engine = server.admin(), server.engine()
    g = admin.journal(limit=1)["generation"]
    assert admin.restore(0, expected_generation=g) == (g + 1, 0)
    with pytest.raises(errors.GenerationChanged) as e:
        admin.restore(0, expected_generation=g)
    assert e.value.generation == g + 1
    assert admin.journal(limit=1)["generation"] == g + 1
    old = engine.acquire("w", executor="gen:0", lease_ms=60_000)
    admin.revoke("gen:0", right=old.x)
    new = engine.acquire("w", executor="gen:0", lease_ms=60_000)
    admin.revoke("gen:0", right=old.x)
    assert [r["right"] for r in admin.rights()] == [new.x]
