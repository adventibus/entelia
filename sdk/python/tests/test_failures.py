"""SDK-05, failure classes (sdk.md §6.4), and SDK-01, the effect protocol (sdk.md §6.5), against a
real server: ``RetryLater`` gets its exact hint; transient failures follow the transient backoff
and never become refusals; defects take the refusal path after three attempts on the same view,
and the count starts again on a new view; ``TooLarge`` takes the refusal path; the classification
table is complete; a non-repeatable effect runs once under its reservation, an uncertain one is
never retried, and an effect whose commit is refused is reported, never dropped silently."""

from __future__ import annotations

import logging

import httpx
import pytest

from entelia import BudgetExceeded, EffectUncertain, Refusal, RetryLater, Transient, errors, transition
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

from .p0_programs import BACKENDS, Backend, Brittle, BrittleNoRefusal, Raiser, Remote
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
        EffectUncertain("k", "r"): REFUSAL,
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
    meanwhile, the refusal path is never taken though there were more than ``defect_attempts``,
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
    assert h["counters"]["transient"] == 7 and h["counters"]["defects"] == 0 and h["counters"]["refusals"] == 0
    assert h["degraded"] == [] and h["stuck"] == [], "healed: no longer degraded"
    assert not any("failed" in r.getMessage() for r in caplog.records)


def test_a_defect_takes_the_refusal_transition_at_the_third_attempt(start_server):
    server = start_server(m0([("p0.brittle", fan())]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Brittle], isolation="thread", hooks=[traffic], error_retry_ms=30, max_error_retry_ms=500,
               **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "failed", what="the refusal transition")
    w.stop()
    joined(t)
    assert state(admin, "gen:0")["reason"] == "ValueError"
    assert traffic.hints("gen:0")[:2] == [30, 60]
    [refusal] = traffic.applied("gen:0")
    assert refusal["n"] == 0, "on the same view, under the same (x, n) as the failed attempt"
    assert w.health()["counters"]["refusals"] == 1 and w.health()["stuck"] == []


def test_without_a_refusal_transition_the_executor_is_stuck_and_unchanged(start_server, caplog):
    server = start_server(m0([("p0.brittle2", fan())]))
    admin = server.admin()
    traffic = Traffic()
    caplog.set_level(logging.ERROR, logger="entelia.worker")
    w = worker(server, [BrittleNoRefusal], isolation="thread", hooks=[traffic], error_retry_ms=30,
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
    on B: the refusal path only at the third on B."""
    w = Worker("http://127.0.0.1:1", [Brittle], isolation="thread", error_retry_ms=10, max_error_retry_ms=1_000)
    act = type("A", (), {"right": type("R", (), {"executor": "gen:0"})(), "program_type": "p0.brittle"})()
    f = Failure(DEFECT, "ValueError", "boom")
    steps = [w._decide(act, f, d) for d in ["A", "A", "B", "B", "B", "B", "A"]]
    assert steps == [("release", 10), ("release", 20), ("release", 10), ("release", 20), ("refuse", 1_000),
                     ("refuse", 1_000), ("release", 10)]


def test_a_too_large_answer_takes_the_refusal_path(start_server):
    """``413 too_large`` from the server (injected): a refusal; the refusal transition is taken."""
    server = start_server(m0([("p0.brittle", fan(n=0, phase="ok"))]))
    admin = server.admin()

    class Works(Brittle):
        type = "p0.brittle"

        @transition(source="ok", target="ok", when=lambda g: g.state.n == 0)
        def work(self, tx):
            tx.state.n = 1

    first = Answers("/v1/engine/commit", lambda r, k: httpx.Response(
        413, json={"error": "too_large", "message": "injected"}, request=r) if k == 1 else None)
    w = worker(server, [Works], isolation="thread", transport=first, **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "failed", what="refused")
    w.stop()
    joined(t)
    assert state(admin, "gen:0")["reason"] == "too_large" and state(admin, "gen:0")["n"] == 0


# ---- the effect protocol ------------------------------------------------------------------------------


def remote(**kw):
    return {"phase": "idle", "pending": {}, "result": "", "outcome": "", "pad": 0, **kw}


def test_a_non_repeatable_effect_runs_once_under_its_reservation(start_server):
    BACKENDS["remote"] = backend = Backend()
    server = start_server(m0([("p0.remote", remote())]))
    admin = server.admin()
    w = worker(server, [Remote], isolation="thread", **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "done", what="called")
    w.stop()
    joined(t)
    assert backend.calls == 1
    assert state(admin, "gen:0") == remote(phase="done", result="answer")


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_an_effect_cut_by_a_reclaim_is_uncertain_and_never_retried(start_server, isolation, tmp_path):
    """The call blocks; the activation is reclaimed; the next activation finds the reservation of
    an earlier right: ``EffectUncertain``, recorded by the program; the backend is never called
    again. The reclaim reports the call uncertain in the health report."""
    calls = tmp_path / "calls"
    BACKENDS["remote"] = Backend(str(calls), behaviour="block")
    server = start_server(m0([("p0.remote", remote())]))
    admin = server.admin()
    w = worker(server, [Remote], isolation=isolation, stall_ms=500, error_retry_ms=50, max_zombies=4, **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "done", what="the uncertain call recorded")
    w.stop()
    joined(t)
    s = state(admin, "gen:0")
    assert s["outcome"].startswith("uncertain: reserved under an earlier right") and s["pending"] == {}
    assert len(calls.read_text().splitlines()) == 1
    [u] = w.health()["uncertain"]
    assert (u["executor"], u["key"]) == ("gen:0", "call")


def test_a_lost_external_answer_is_uncertain(start_server):
    BACKENDS["remote"] = backend = Backend(behaviour="timeout")
    server = start_server(m0([("p0.remote", remote())]))
    admin = server.admin()
    w = worker(server, [Remote], isolation="thread", **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "done", what="recorded")
    w.stop()
    joined(t)
    assert backend.calls == 1 and state(admin, "gen:0")["outcome"].startswith("uncertain: no answer (TimeoutError")


def test_an_effect_whose_commit_is_refused_is_reported_not_dropped(start_server, caplog):
    """The call succeeds, then its commit is over the byte budget (the answer is too big to
    record): the commit is never sent, and the call is reported uncertain (log and health), never
    dropped silently. The next activation finds the reservation of an earlier right, so the call
    is never made again: the program records it as uncertain."""
    from entelia import Budget

    BACKENDS["remote"] = backend = Backend(behaviour="big")
    server = start_server(m0([("p0.remote", remote(pad=2))]))
    admin = server.admin()
    caplog.set_level(logging.ERROR, logger="entelia.worker")
    w = worker(server, [Remote], isolation="thread", max_error_retry_ms=100, budgets={"p0.remote": Budget(bytes=4_000)},
               **QUICK)
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "done", what="recorded as uncertain")
    w.stop()
    joined(t)
    [u] = w.health()["uncertain"]
    assert (u["executor"], u["key"], u["status"]) == ("gen:0", "call", "done")
    assert backend.calls == 1
    s = state(admin, "gen:0")
    assert s["outcome"].startswith("uncertain: reserved under an earlier right") and s["result"] == ""
    assert any("is uncertain" in r.getMessage() for r in caplog.records)
