"""The formal concrete runs replayed by a Python driver over HTTP (verification.md §3, §8): every
transition of ``tests/vectors/runs/cem-run.json`` and of the scenario runs in ``tests/scenarios/``
is sent through the SDK's clients to a real server, and every expectation of the vector is
checked: acquired views and observation points, appended records (index, generation, actor,
realized steps), views after commits, refusals with their premise, restores' generations. The
whole run is replayed on the oracle as well (``oracle=True``)."""

from __future__ import annotations

import base64
import json

import pytest

from entelia import errors
from entelia.wire import View

from .conftest import REPO

RUNS = [REPO / "tests" / "vectors" / "runs" / "cem-run.json",
        REPO / "tests" / "scenarios" / "execution-run.json",
        REPO / "tests" / "scenarios" / "distributed-run.json"]

PAYLOAD_KEYS = {"data", "init", "rest", "value", "incoming", "payload"}


def api(value, key: str | None = None):
    """The vector's form (payloads as ``[[key, count]]``) in the API's (``[{msg, count}]``)."""
    if isinstance(value, dict):
        return {k: api(v, k) for k, v in value.items()}
    if isinstance(value, list):
        if key in PAYLOAD_KEYS:
            return [{"msg": base64.b64encode(m.encode()).decode(), "count": c} for m, c in value]
        return [api(v) for v in value]
    return value


def m0_of(run: dict) -> dict:
    gen = lambda cre: int(cre.split(":")[1])
    return {
        "executors": [{"id": gen(e["cre"]), "data": api(e["data"], "data")} for e in run["m0"]["executors"]],
        "channels": [{"id": c["name"]["init"],
                      "plus": {"owner": gen(c["plus"]["owner"]), "payload": api(c["plus"]["payload"], "payload")},
                      "minus": {"owner": gen(c["minus"]["owner"]), "payload": api(c["minus"]["payload"], "payload")}}
                     for c in run["m0"]["channels"]],
    }


def refused(expect: dict, e: errors.EnteliaError, what: str) -> None:
    assert expect.get("error") == type(e).code, f"{what}: refused {type(e).code} ({e}), expected {expect}"
    if "premise" in expect:
        assert (e.index, e.premise) == (expect["index"], expect["premise"]), what


@pytest.mark.parametrize("path", RUNS, ids=[p.stem for p in RUNS])
def test_formal_run_over_http(start_server, path):
    run = json.loads(path.read_text())
    server = start_server(m0_of(run), oracle=True)
    engine, admin = server.engine(), server.admin()
    http = engine.http
    replayed = refusals = 0
    for t, step in enumerate(run["transitions"]):
        what = f"{path.name} transition {t} ({step['lean']})"
        expect = step.get("expect", {})
        op = step["op"]
        try:
            if op == "acquire":
                body = {"worker": step["worker"], "executor": step["executor"], "lease_ms": 600_000}
                a = http.request("POST", "/v1/engine/acquire", body=body).json()
                assert "error" not in expect, f"{what}: accepted, expected {expect}"
                assert a["right"] == step["right"], what
                assert View.from_json(a["view"]) == View.from_json(api(expect["view"])), what
                assert a["observed_at"] == expect["observed_at"], what
            elif op == "commit":
                body = {k: step[k] for k in ("executor", "worker", "right", "n")}
                body["steps"] = api(step["steps"])
                c = http.request("POST", "/v1/engine/commit", body=body).json()
                assert "error" not in expect, f"{what}: accepted, expected {expect}"
                record = expect["record"]
                assert (c["record"], c["generation"]) == (record["index"], record["generation"]), what
                [kept] = admin.journal(from_=record["index"], limit=1)["records"]
                assert kept == api(record), f"{what}: the record differs\n{kept}\n{api(record)}"
                if expect.get("view") is None:
                    assert c.get("ended") is True, what
                else:
                    assert View.from_json(c["view"]) == View.from_json(api(expect["view"])), what
            elif op == "release":
                http.request("POST", "/v1/engine/release",
                             body={k: step[k] for k in ("executor", "worker", "right")})
            elif op == "revoke":
                admin.revoke(step["executor"])
            elif op == "restore":
                generation, _ = admin.restore(step["prefix"])
                assert generation == expect["generation"], what
            else:
                raise AssertionError(f"{what}: unknown op {op}")
        except errors.EnteliaError as e:
            refused(expect, e, what)
            refusals += 1
        replayed += 1
    assert replayed == len(run["transitions"])
    assert refusals == sum("error" in s.get("expect", {}) for s in run["transitions"])
