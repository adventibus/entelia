"""SDK-03, reclaimed activations (sdk.md §6.2), in both isolation modes against a real server: a
never-returning transition or handler, and a program blocked in ``recv``, lose their right and free
their slot, so another executor runs on the same Worker; a reclaimed activation sends nothing
more; process slots are killed with their process group; the zombie cap ends a supervised Worker
with status 75 and never exits an embedded host; the time bounds (deadline, the stop grace) reclaim too."""

from __future__ import annotations

import json
import logging
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

import pytest

from entelia import Budget, WorkerFatal
from entelia.worker import Worker

from .p0_programs import BACKENDS, Backend, Counter, Grouped, Hang, LateCommit, Looker, Ticker
from .standard_programs import m0
from .test_budgets import Traffic, state
from .test_worker import FAST, joined, until, worker

MODES = ["thread", "process"]
QUICK = {"lease_ms": 3_000, "heartbeat_ms": 100}


@pytest.mark.parametrize("mode", ["spin", "recv", "handler"])
@pytest.mark.parametrize("isolation", MODES)
def test_a_hung_activation_frees_its_slot(start_server, isolation, mode):
    """``max_activations=1``: the hung activation (a busy transition, a transition blocked in a C
    call, a busy handler) is reclaimed after ``stall_ms``: its right is released, and a second
    executor on the same Worker commits."""
    channels = [(1, 0, [], ["poke"])] if mode == "handler" else []
    server = start_server(m0([("p0.hang", {"mode": mode, "n": 0}), ("p0.counter", {"n": 0, "reason": ""})],
                             channels=channels))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Hang, Counter], isolation=isolation, max_activations=1, max_zombies=4, hooks=[traffic],
               error_retry_ms=60_000, stall_ms=500, **QUICK)
    t = w.start()
    until(lambda: any(r["executor"] == "gen:0" for r in admin.rights()), what="the hang runs")
    started = time.monotonic()
    until(lambda: state(admin, "gen:1")["n"] == 5, timeout=20, what="the other executor runs on the same Worker")
    assert time.monotonic() - started < 10
    assert not [r for r in admin.rights() if r["executor"] == "gen:0"], "the hung right was released"
    w.stop()
    joined(t)
    assert w.health()["counters"]["reclaims"] >= 1
    assert traffic.applied("gen:0") == [], "nothing committed under the hung right"


@pytest.mark.parametrize("isolation", MODES)
def test_a_reclaimed_activation_commits_nothing_stale(start_server, isolation, tmp_path):
    """The program wakes after its right was reclaimed and commits: nothing is sent under the old
    right (thread mode: the zombie is fenced; process mode: it was killed). The executor's count is
    made by a later right, exactly once."""
    server = start_server(m0([("p0.late", {"n": 0})]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [LateCommit(1.5, str(tmp_path / "flag"))], isolation=isolation, hooks=[traffic], stall_ms=400,
               error_retry_ms=100, max_zombies=8, **QUICK)
    t = w.start()
    until(lambda: traffic.releases, what="the first activation reclaimed")
    first = traffic.releases[0]["right"]
    until(lambda: state(admin, "gen:0")["n"] == 1, timeout=30, what="a later right commits")
    time.sleep(2.0)  # the first program has woken by now
    w.stop()
    joined(t)
    assert all(c["right"] != first for c in traffic.commits), "nothing sent under the reclaimed right"
    assert server.engine().outcome(first, 0).status == "not_applied"
    assert len(traffic.applied("gen:0")) == 1


def test_a_process_slot_is_killed_with_its_process_group(start_server, tmp_path):
    """The child ignores SIGTERM and started ``sleep 1000``: after the kill grace both are gone,
    and the slot's next child serves the next executor."""
    pidfile = tmp_path / "sleep.pid"
    server = start_server(m0([("p0.grouped", {}), ("p0.counter", {"n": 0, "reason": ""})]))
    admin = server.admin()
    w = worker(server, [Grouped(str(pidfile)), Counter], isolation="process", max_activations=1,
               error_retry_ms=60_000, stall_ms=400, budgets={"p0.grouped": Budget(kill_grace_ms=300)}, **QUICK)
    t = w.start()
    until(lambda: pidfile.exists() and pidfile.read_text(), what="the subprocess started")
    pid = int(pidfile.read_text())
    until(lambda: state(admin, "gen:1")["n"] == 5, timeout=20, what="the next child serves")
    until(lambda: not _alive(pid), timeout=5, what="the group's subprocess is gone")
    w.stop()
    joined(t)


LOCK = threading.Lock()  # as the log's or an HTTP client's: held now and then by any thread of the Worker


class LockingWorker(Worker):
    def on_activation(self, program, data) -> None:  # noqa: ANN001
        with LOCK:
            pass


@pytest.mark.parametrize("child_max", [1_000, 1])
def test_a_lock_another_thread_holds_is_free_in_a_new_child(start_server, child_max):
    """A slot's first child and, with ``child_max`` 1, every later one are made while a thread of the Worker
    holds a lock that the child takes too: the child does not come from that process, so it goes on."""
    server = start_server(m0([("p0.counter", {"n": 0, "reason": ""})]))
    admin = server.admin()
    w = LockingWorker(server.url, [Counter], token=server.token("worker.token"),
                      **{**FAST, **QUICK, "isolation": "process", "max_activations": 1,
                         "child_max_activations": child_max, "stall_ms": 5_000})
    acquire, held = w.client.acquire, threading.Event()

    def first(*a, **k):  # the Worker's threads have started; nothing is activated yet
        if not held.is_set():
            LOCK.acquire()
            held.set()
        return acquire(*a, **k)
    w.client.acquire = first
    t = w.start()
    try:
        until(lambda: state(admin, "gen:0")["n"] == 5, timeout=4, what="the counter counts")
    finally:
        w.stop()
        joined(t)
        LOCK.release()
    assert w.health()["counters"]["reclaims"] == 0


def test_a_worker_whose_children_can_no_longer_be_made_gives_up(start_server):
    server = start_server(m0([("p0.counter", {"n": 0, "reason": ""})]))
    w = worker(server, [Counter], isolation="process", max_activations=1, **QUICK)
    acquire = w.client.acquire

    def first(*a, **k):
        os.kill(w._template.pid, signal.SIGKILL)
        return acquire(*a, **k)
    w.client.acquire = first
    joined(w.start())
    assert isinstance(w.fatal, WorkerFatal) and "forked from" in str(w.fatal)
    assert server.admin().rights() == [], "what it held was released"


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    try:
        return Path(f"/proc/{pid}/status").read_text().split("State:")[1].split()[0] != "Z"
    except (OSError, IndexError):
        return False


@pytest.mark.parametrize("isolation", MODES)
def test_no_external_call_starts_after_a_reclaim(start_server, isolation, tmp_path):
    """A transition computes past the stall bound, then would call a backend: the activation was
    reclaimed meanwhile, so the call never starts (thread mode: ``check_live`` ends it; process mode:
    the child is gone)."""
    calls = tmp_path / "calls"
    BACKENDS["looker"] = Backend(str(calls))
    server = start_server(m0([("p0.looker", {"phase": "idle", "result": "", "outcome": "", "pad": 1500})]))
    w = worker(server, [Looker], isolation=isolation, stall_ms=400, error_retry_ms=60_000, max_zombies=8, **QUICK)
    t = w.start()
    until(lambda: w.health()["counters"]["reclaims"] >= 1, what="reclaimed")
    time.sleep(2.0)
    w.stop()
    joined(t)
    assert not calls.exists(), "no call after the reclaim"


@pytest.mark.parametrize("isolation", MODES)
def test_the_hard_deadline_reclaims_a_program_that_ignores_its_budget(start_server, isolation, caplog):
    server = start_server(m0([("p0.ticker", {"n": 0})]))
    traffic = Traffic()
    caplog.set_level(logging.WARNING, logger="entelia.worker")
    w = worker(server, [Ticker()], isolation=isolation, hooks=[traffic], error_retry_ms=60_000, max_zombies=8,
               budgets={"p0.ticker": Budget(deadline_ms=800, quantum_ms=600_000, commits=10_000)}, **QUICK)
    t = w.start()
    until(lambda: w.health()["counters"]["reclaims"] >= 1, what="reclaimed at its deadline")
    w.stop()
    joined(t)
    assert any("past its deadline" in r.getMessage() for r in caplog.records)
    assert max(traffic.per_right("gen:0").values()) <= 12


@pytest.mark.parametrize("isolation", MODES)
def test_stop_reclaims_what_outlives_the_stop_grace(start_server, isolation):
    server = start_server(m0([("p0.hang", {"mode": "recv", "n": 0})]))
    admin = server.admin()
    w = worker(server, [Hang], isolation=isolation, budgets={"p0.hang": Budget(stop_grace_ms=500)}, **QUICK)
    t = w.start()
    until(lambda: admin.rights(), what="the hang runs")
    stopped = time.monotonic()
    w.stop()
    joined(t)
    assert time.monotonic() - stopped < 5
    until(lambda: admin.rights() == [], timeout=5, what="released")


# ---- the zombie cap (thread mode) ------------------------------------------------------------------


def test_an_embedded_worker_reports_the_zombie_cap_and_never_exits(start_server, monkeypatch):
    """Embedded (not supervised): past ``max_zombies`` the Worker releases what it holds and stops;
    ``on_fatal`` and ``run`` report ``WorkerFatal``; ``os._exit`` is never called."""
    exits: list[int] = []
    monkeypatch.setattr(os, "_exit", lambda code: exits.append(code))
    server = start_server(m0([("p0.hang", {"mode": "recv", "n": 0}), ("p0.hang", {"mode": "recv", "n": 0})]))
    admin = server.admin()
    reported: list[WorkerFatal] = []
    raised: list[BaseException] = []
    w = worker(server, [Hang], isolation="thread", max_activations=1, max_zombies=0, stall_ms=300,
               on_fatal=reported.append, **QUICK)

    def run() -> None:
        try:
            w.run()
        except WorkerFatal as e:
            raised.append(e)

    t = threading.Thread(target=run, daemon=True)
    t.start()
    joined(t)  # run returned (with WorkerFatal), though the zombie still blocks
    assert raised and reported and raised[0] is reported[0] and w.fatal is raised[0]
    assert exits == []
    until(lambda: admin.rights() == [], timeout=5, what="every right released")


def test_a_supervised_worker_exits_75_past_the_zombie_cap(start_server, tmp_path):
    server = start_server(m0([("p0.hang", {"mode": "recv", "n": 0})]))
    admin = server.admin()
    script = tmp_path / "supervised.py"
    script.write_text(
        "import sys\n"
        f"sys.path.insert(0, {str(Path(__file__).parent.parent)!r})\n"
        "from entelia.worker import Worker\n"
        "from tests.p0_programs import Hang\n"
        "Worker(sys.argv[1], [Hang], token=sys.argv[2], isolation='thread', supervised=True, max_activations=1,\n"
        "       max_zombies=0, stall_ms=300, lease_ms=3000, heartbeat_ms=100, wait_ms=500).run()\n"
    )
    child = subprocess.run([sys.executable, str(script), server.url, server.token("worker.token")], timeout=60,
                           capture_output=True, text=True)
    assert child.returncode == 75, child.stderr[-2000:]
    assert "exiting with status 75" in child.stderr
    until(lambda: admin.rights() == [], timeout=5, what="released before exiting")


def test_the_health_file_carries_stuck_executors_across_restarts(start_server, tmp_path):
    """Failure counts are a per-Worker policy and reset on restart; the health file keeps the
    stuck executors traceable: a restarted Worker reports the former ``since`` and a restart count."""
    from .p0_programs import BrittleNoRefusal

    health = tmp_path / "health.json"
    server = start_server(m0([("p0.brittle2", {"phase": "ok", "n": 0, "out": None, "size": 1, "reason": ""})]))
    kw = dict(isolation="thread", health_file=health, error_retry_ms=20, max_error_retry_ms=100, **QUICK)
    w = worker(server, [BrittleNoRefusal], **kw)
    t = w.start()
    until(lambda: w.health()["stuck"], what="stuck")
    w.stop()
    joined(t)
    since = w.health()["stuck"][0]["since"]
    assert json.loads(health.read_text())["stuck"][0]["executor"] == "gen:0"
    w2 = worker(server, [BrittleNoRefusal], **kw)
    t2 = w2.start()
    until(lambda: w2.health()["stuck"], what="stuck again")
    w2.stop()
    joined(t2)
    [s] = w2.health()["stuck"]
    assert s["since"] == since and s["restarts"] == 1
    assert w2.health()["previous"]["stuck"][0]["executor"] == "gen:0"


def test_the_failure_contract_check():
    from entelia.lint import failure_contract_problems

    from .p0_programs import Brittle, BrittleNoRefusal, Fan
    from .programs import Counter as Level1Counter

    assert failure_contract_problems([Brittle, BrittleNoRefusal, Fan, Hang, Counter, Ticker()]) == []
    assert failure_contract_problems([Level1Counter()]) == [
        "test.counter: no failure contract (declare a refusal transition, or state 'failure_contract')"]
    with pytest.raises(ValueError, match="no failure contract"):
        Worker("http://127.0.0.1:1", [Level1Counter()], isolation="thread", require_failure_contracts=True)
    Worker("http://127.0.0.1:1", [Brittle], isolation="thread", require_failure_contracts=True)


_ = FAST
