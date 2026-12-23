"""SDK-05, failure classes (sdk.md §6.4), against a real server: ``RetryLater`` gets its exact hint; transient failures follow the transient backoff
and never become refusals; after three attempts on the same view a defect leaves the executor stuck,
and the count starts again on a new view; ``TooLarge`` goes to the program's ``@on_refusal``; the
classification table is complete."""

from __future__ import annotations

import logging

import httpx
import pytest

from entelia import BudgetExceeded, Refusal, RetryLater, Transient, errors
from entelia.execution import IllegalStep
from entelia.failures import (
    DEFECT,
    ENGINE,
    KINDS,
    LONGEST,
    OVER,
    REFUSAL,
    RETRY_LATER,
    SDK_CLASSES,
    TRANSIENT,
    Failure,
    classify,
    default_classify,
    sdk_class,
)
from entelia.worker import Worker

from .p0_programs import Brittle, Fan, Raiser
from .standard_programs import m0
from .test_budgets import Traffic, state
from .test_worker import Answers, joined, until, worker

QUICK = {"lease_ms": 3_000, "heartbeat_ms": 100}


def fan(**kw):
    return {"phase": "ok", "n": 0, "out": None, "size": 1, "reason": "", **kw}


# ---- the classes --------------------------------------------------------------------------------


def test_every_sdk_exception_and_api_code_has_exactly_one_class():
    """A table-driven completeness check: every API error code's exception and every exception
    the SDK defines has its own row (none twice), and its class is one of the kinds."""
    rows = [cls for cls, _, _ in SDK_CLASSES]
    assert len(rows) == len(set(rows)), "a class listed twice"
    assert all(kind in KINDS for _, kind, _ in SDK_CLASSES)
    for cls in errors.BY_CODE.values():
        assert cls in rows, f"{cls.__name__} ({cls.code}) has no class"
    defined = [v for v in vars(errors).values() if isinstance(v, type) and issubclass(v, BaseException)
               and v.__module__ == errors.__name__ and not v.__name__.startswith("_")]
    for cls in [*defined, IllegalStep]:
        assert any(issubclass(cls, row) for row in rows), f"{cls.__name__} is not classified"
    # the decisions of the proposal (sdk-p0.md §3.3)
    expect = {
        errors.ProgramError("x"): REFUSAL, IllegalStep(1, "p"): REFUSAL, BudgetExceeded("steps", 2, 1): REFUSAL,
        errors.TooLarge("x"): REFUSAL, errors.IllegalStepError("x"): REFUSAL, Refusal("x"): REFUSAL,
        errors.RepresentationLimit(2, "count"): RETRY_LATER, errors.LimitExceeded("x"): RETRY_LATER,
        errors.RightsExhausted("x"): RETRY_LATER, RetryLater(5): RETRY_LATER,
        errors.EngineDefect("x"): ENGINE, errors.RealizationFailed("x"): ENGINE,
        errors.Unavailable("x"): TRANSIENT, Transient("x"): TRANSIENT,
        errors.StaleRight("x"): OVER, errors.BudgetSpent("x"): OVER, errors.CommitApplied("x"): OVER,
        ValueError("x"): DEFECT, KeyError("x"): DEFECT,
    }
    for e, kind in expect.items():
        assert classify(e).kind == kind, (e, classify(e))
    assert sdk_class(errors.RepresentationLimit(2, "count")).after_ms == LONGEST
    assert sdk_class(RetryLater(1234)).after_ms == 1234


def test_backend_failures_are_transient_by_default():
    request = httpx.Request("GET", "http://backend")
    def status(code, headers=None):
        response = httpx.Response(code, headers=headers or {}, request=request)
        return httpx.HTTPStatusError("x", request=request, response=response)
    assert default_classify(status(429, {"Retry-After": "7"})) == Failure(TRANSIENT, "http_429", "x", 7_000)
    for code in (408, 425, 500, 502, 503):
        assert default_classify(status(code)).kind == TRANSIENT
    assert default_classify(status(400)) is None and default_classify(status(404)) is None
    assert default_classify(httpx.ConnectError("refused")).kind == TRANSIENT
    assert default_classify(TimeoutError()).kind == TRANSIENT
    assert default_classify(ConnectionResetError()).kind == TRANSIENT
    assert default_classify(ValueError()) is None
    assert classify(ValueError("x"), default_classify).kind == DEFECT

    class Mine(Worker):
        def classify(self, exc):
            return Failure(RETRY_LATER, "busy", str(exc), 50) if isinstance(exc, LookupError) else None
    w = Mine("http://127.0.0.1:1", [], isolation="thread")
    assert classify(KeyError("k"), w.classify) == Failure(RETRY_LATER, "busy", "'k'", 50)


# ---- through the Worker ---------------------------------------------------------------------------


def test_retry_later_gets_its_exact_hint(start_server, caplog):
    server = start_server(m0([("p0.raiser", {"n": 0})]))
    admin = server.admin()
    traffic = Traffic()
    caplog.set_level(logging.WARNING, logger="entelia.worker")
    program = Raiser(lambda k: RetryLater(1234, "not yet") if k == 1 else None)
    w = worker(server, [program], isolation="thread", hooks=[traffic], **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["n"] == 1, what="done after the hint")
    w.stop()
    joined(t)
    assert traffic.hints("gen:0")[0] == 1234
    h = w.health()
    assert h["counters"]["retry_later"] == 1 and h["counters"]["defects"] == 0 and h["stuck"] == []
    assert not caplog.records, [r.getMessage() for r in caplog.records]


def test_transient_failures_back_off_and_never_become_refusals(start_server, caplog):
    """Seven transient failures (a 429, a refused connection, ``Transient``): hints follow the
    transient backoff (here 40 ms doubling to 160 ms, jittered to half), the executor is degraded
    meanwhile, and never stuck though there were more than ``defect_attempts``,
    nothing says 'failed', and the program completes once its backend heals."""
    request = httpx.Request("GET", "http://backend")
    too_many = httpx.HTTPStatusError("429", request=request, response=httpx.Response(429, request=request))
    failures = [too_many, httpx.ConnectError("refused"), Transient("busy")] * 2 + [too_many]
    server = start_server(m0([("p0.raiser", {"n": 0})]))
    admin = server.admin()
    traffic = Traffic()
    caplog.set_level(logging.INFO, logger="entelia.worker")
    seen_degraded: list[dict] = []
    program = Raiser(lambda k: failures[k - 1] if k <= len(failures) else None)
    w = worker(server, [program], isolation="thread", hooks=[traffic], transient_retry_ms=40,
               max_transient_retry_ms=160, **QUICK)
    t = w.start()
    until(lambda: (seen_degraded.extend(w.health()["degraded"]) or True) and state(admin, "gen:0")["n"] == 1,
          what="healed")
    w.stop()
    joined(t)
    hints = traffic.hints("gen:0")[:7]
    bases = [40, 80, 160, 160, 160, 160, 160]
    assert all(b // 2 <= h <= b for h, b in zip(hints, bases)), hints
    assert seen_degraded and seen_degraded[-1]["code"] in ("http_429", "network", "transient")
    h = w.health()
    assert h["counters"]["transient"] == 7 and h["counters"]["defects"] == 0
    assert h["degraded"] == [] and h["stuck"] == [], "healed: no longer degraded"
    assert not any("failed" in r.getMessage() for r in caplog.records)


def test_a_repeated_defect_leaves_the_executor_stuck_and_unchanged(start_server, caplog):
    server = start_server(m0([("p0.brittle", fan())]))
    admin = server.admin()
    traffic = Traffic()
    caplog.set_level(logging.ERROR, logger="entelia.worker")
    w = worker(server, [Brittle], isolation="thread", hooks=[traffic], error_retry_ms=30,
               max_error_retry_ms=100, **QUICK)
    t = w.start()
    until(lambda: len(traffic.hints("gen:0")) >= 5, what="five attempts")
    w.stop()
    joined(t)
    assert traffic.hints("gen:0")[:5] == [30, 60, 100, 100, 100]
    [s] = w.health()["stuck"]
    assert (s["executor"], s["class"], s["code"]) == ("gen:0", DEFECT, "ValueError")
    assert traffic.applied("gen:0") == [] and state(admin, "gen:0")["phase"] == "ok", "the SDK changed nothing"


def test_defect_counts_start_again_on_a_new_view():
    """Counted per view: two defects on view A, one on view B (a new message, say), then two more
    on B: stuck only at the third on B."""
    w = Worker("http://127.0.0.1:1", [Brittle], isolation="thread", error_retry_ms=10, max_error_retry_ms=1_000)
    act = type("A", (), {"right": type("R", (), {"executor": "gen:0"})(), "program_type": "p0.brittle"})()
    f = Failure(DEFECT, "ValueError", "boom")
    steps = [w._decide(act, f, d) for d in ["A", "A", "B", "B", "B", "B", "A"]]
    assert steps == [("failed", 10), ("failed", 20), ("failed", 10), ("failed", 20), ("stuck", 1_000),
                     ("stuck", 1_000), ("failed", 10)]


def test_a_too_large_answer_goes_to_on_refusal(start_server):
    """``413 too_large`` from the server (injected): nothing of the commit was applied, and the program is told."""
    server = start_server(m0([("p0.fan", fan(n=1, out={"chan": {"init": 0}, "sign": "+"})), ("p0.sink", {})], channels=[(0, 1)]))
    admin = server.admin()
    first = Answers("/v1/engine/commit", lambda r, k: httpx.Response(
        413, json={"error": "too_large", "message": "injected"}, request=r) if k == 1 else None)
    w = worker(server, [Fan], isolation="thread", transport=first, **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "failed", what="refused")
    w.stop()
    joined(t)
    assert state(admin, "gen:0")["reason"] == "too_large" and state(admin, "gen:0")["n"] == 1
