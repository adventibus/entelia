"""The reference Workers (architecture.md §2.6) against a real server, on the oracle."""

from __future__ import annotations

import logging
import signal
import subprocess
import sys
import textwrap
import json
import time
from pathlib import Path

import counter
import crasher
import dispatcher
import echo
import ender
import nonconforming
import orders
import ping_pong
import recoverable
import router
import spawner
from entelia import codec
from entelia.client import EngineClient
from entelia.wire import Payload
from entelia.worker import Backoff, Worker
from tests.programs import TEST_ISOLATION

HERE = Path(__file__).resolve().parent
FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2), "error_retry_ms": 100, "idle_retry_ms": 200,
        "isolation": TEST_ISOLATION}


def until(condition, timeout: float = 30.0, what: str = "") -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.05)


def states(admin) -> dict[str, tuple[str, object]]:
    return {e["executor"]: codec.decode_typed(Payload.from_json(e["data"])) for e in admin.executors()}


def of_type(admin, t: str) -> list[object]:
    return [s for _, (ty, s) in sorted(states(admin).items()) if ty == t]


def quiet(admin) -> bool:
    return not admin.executable() and not admin.rights()


class Failures(logging.Handler):
    """The Worker's warnings: a program that failed (a refused commit, an exception) and was
    released, even if a later activation recovered."""

    def __init__(self) -> None:
        super().__init__(logging.WARNING)
        self.messages: list[str] = []

    def emit(self, record: logging.LogRecord) -> None:
        self.messages.append(record.getMessage())


def run(server, programs, done=quiet, *, timeout: float = 30.0, client=None, **kw) -> None:
    """Runs a Worker until ``done``; every program must have run without a failure."""
    admin = server.admin()
    failures = Failures()
    logging.getLogger("entelia.worker").addHandler(failures)
    w = Worker(server.url, programs, client=client or server.engine(), **{**FAST, **kw})
    t = w.start()
    try:
        until(lambda: done(admin), timeout, "the programs finish")
    finally:
        w.stop()
        t.join(15)
        logging.getLogger("entelia.worker").removeHandler(failures)
    assert not t.is_alive()
    assert not failures.messages, failures.messages


def records(admin) -> list[dict]:
    return admin.journal(limit=1000)["records"]


def ops(record) -> list[str]:
    return [s["op"] for s in record["steps"]]


def test_counter_rests_at_its_limit(start_server):
    server = start_server(counter.initial(counters=3, limit=7))
    admin = server.admin()
    run(server, counter.PROGRAMS)
    assert [s["count"] for s in of_type(admin, counter.TYPE)] == [7, 7, 7]
    for k in range(3):
        mine = [r for r in records(admin) if r["actor"] == f"gen:{k}"]
        assert [ops(r) for r in mine] == [["comp"]] * 7 + [[]], "one commit per count, then the rest"


def test_ping_pong(start_server):
    server = start_server(ping_pong.initial(rally=6))
    admin = server.admin()
    run(server, ping_pong.PROGRAMS)
    a, b = of_type(admin, ping_pong.TYPE)
    assert (a["received"], b["received"]) == (5, 6)  # the receiver stops at its sixth ball
    [c] = admin.channels()
    assert c["plus"]["h"] == [] and c["minus"]["h"] == []


def test_spawner_introduces_its_children_with_canonical_names(start_server):
    server = start_server(spawner.initial())
    admin = server.admin()
    run(server, spawner.PROGRAMS)
    [setup] = [r for r in records(admin) if r["actor"] == "gen:0" and r["steps"]]
    assert ops(setup) == ["comp", "spawn", "spawn", "dup", "xfer", "comp"]  # one commit
    greeters = {e: s for e, (t, s) in states(admin).items() if t == spawner.CHILD}
    [listener] = [e for e, s in greeters.items() if s["role"] == "listen"]
    [speaker] = [e for e, s in greeters.items() if s["role"] == "speak"]
    assert greeters[listener]["heard"] == ["hello"] and greeters[speaker]["said"]
    x, n, i = greeters[listener]["peer"]
    assert i == 4 and n == 0, "alloc(x, n, 4): the dup's position in the first commit of its right"
    [peer] = [c for c in admin.channels() if c["name"] == {"alloc": [x, n, i]}]
    assert (peer["plus"]["owner"], peer["minus"]["owner"]) == (speaker, listener)
    assert all(s["peer"] == [x, n, i] for s in greeters.values())


def test_router_connects_clients_to_the_service_directly(start_server):
    server = start_server(router.initial(clients=2))
    admin = server.admin()
    run(server, router.PROGRAMS)
    r, = of_type(admin, router.ROUTER)
    s, = of_type(admin, router.SERVICE)
    assert r["connected"] == 2 and s["served"] == 2
    assert [c["got"] for c in of_type(admin, router.CLIENT)] == [["pong"], ["pong"]]
    fresh = [c for c in admin.channels() if "alloc" in c["name"]]
    assert sorted(c["plus"]["owner"] for c in fresh) == ["gen:2", "gen:3"]  # one channel per client
    assert {c["minus"]["owner"] for c in fresh} == {"gen:1"}  # ... each to the service
    assert len({tuple(c["name"]["alloc"]) for c in fresh}) == 2
    # The router never touched the ping or pong: it only made and handed over the channels.
    for rec in records(admin):
        if rec["actor"] == "gen:0" and rec["steps"]:
            assert set(ops(rec)) <= {"read", "dup", "xfer", "comp"}


def test_dispatcher_spawns_typed_jobs(start_server):
    server = start_server(dispatcher.initial(orders=("a", "b", "c")))
    admin = server.admin()
    run(server, dispatcher.PROGRAMS)
    d, = of_type(admin, dispatcher.DISPATCHER)
    assert sorted(d["done"]) == ["a", "b", "c"] and d["queue"] == [] and d["running"] == []
    assert d["received"] == 3 and dispatcher.Dispatcher().invariant(d)
    jobs = of_type(admin, dispatcher.JOB)
    assert sorted(j["order"] for j in jobs) == ["a", "b", "c"] and all(j["done"] for j in jobs)
    # Every job was spawned with a typed initial state: its first data is {⟨ex.job, initial⟩}.
    spawns = [s for r in records(admin) for s in r["steps"] if s["op"] == "spawn"]
    assert len(spawns) == 3
    for s in spawns:
        t, st = codec.decode_typed(Payload.from_json(s["init"]))
        assert t == dispatcher.JOB and st["done"] is False


def test_orders_declared_with_the_program_api(start_server):
    server = start_server(orders.initial(orders=("a", "b", "c")))
    admin = server.admin()
    run(server, orders.PROGRAMS)
    d, = of_type(admin, orders.DISPATCHER)
    assert sorted(d["done"]) == ["a", "b", "c"] and d["queue"] == [] and d["running"] == []
    assert d["phase"] == "idle" and d["received"] == 3
    jobs = of_type(admin, orders.JOB)
    assert sorted(j["order"] for j in jobs) == ["a", "b", "c"] and all(j["reported"] for j in jobs)
    # each job was spawned in its initial state, naming its own end of the spawn channel
    spawns = [s for r in records(admin) for s in r["steps"] if s["op"] == "spawn"]
    assert len(spawns) == 3
    for s in spawns:
        t, st = codec.decode_typed(Payload.from_json(s["init"]))
        assert t == orders.JOB and st["reported"] is False and st["dispatcher"] is not None


def test_ender_returns_its_endpoint_then_terms(start_server):
    server = start_server(ender.initial())
    admin = server.admin()
    run(server, ender.PROGRAMS)
    assert list(states(admin)) == ["gen:1"], "the ender is gone"
    assert of_type(admin, ender.KEEPER) == [{"closed": 1}] and admin.channels() == []
    mine = [r for r in records(admin) if r["actor"] == "gen:0"]
    assert [ops(r) for r in mine] == [["xfer", "comp"], ["term"]]


def test_echo_through_the_external_api(start_server):
    server = start_server(echo.initial())
    admin, ext = server.admin(), server.external("echo")
    ids = [ext.submit("echo", body) for body in (b"one", b"two", b"three")]
    seen: list[tuple[str, object]] = []  # the Worker's commits and outputs, in the order answered

    def record(response) -> None:
        path, body = response.request.url.path, response.request.content
        if path == "/v1/engine/commit" and response.status_code == 200:
            seen.append(("commit", json.loads(body).get("inputs", [])))
        elif path == "/v1/engine/outputs":
            seen.append(("output", json.loads(body)["key"]))

    client = EngineClient(server.url, server.token("worker.token"), hooks=[*server.hooks, record])
    run(server, echo.PROGRAMS, lambda a: len(ext.outputs("echo")) == 3, client=client)
    client.close()
    for k, (what, key) in enumerate(seen):  # K4: an output only after the commit that took its input
        if what == "output":
            taken = int(key.removeprefix("echo-"))
            assert any(w == "commit" and taken in inputs for w, inputs in seen[:k]), seen
    assert of_type(admin, echo.ECHO) == [{"echoed": 3}]
    assert sorted(o["key"] for o in ext.outputs("echo")) == sorted(f"echo-{i}" for i in ids)
    assert {ext.status("echo", i)["status"] for i in ids} == {"committed"}


def worker_process(server, tmp_path: Path, name: str, body: str) -> subprocess.Popen:
    """A Worker process running ``body`` (after the imports); the recorder logs its requests."""
    script = tmp_path / f"{name}.py"
    script.write_text(textwrap.dedent(f"""\
        import sys
        from pathlib import Path
        sys.path.insert(0, {str(HERE)!r})
        sys.path.insert(0, {str(HERE.parents[1] / "sdk" / "python")!r})
        from entelia.client import EngineClient
        from entelia.worker import Worker
        client = EngineClient(sys.argv[1], sys.argv[2])
        """) + textwrap.dedent(body))
    return subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token")])


def test_recoverable_across_a_worker_kill_and_a_restore(start_server, tmp_path: Path):
    # The SDK's Standard Program event order takes occurrences in canonical order: by bytes, "1" < "10" < "2".
    order = [int(m) for m in sorted(str(k) for k in range(1, 21))]
    server = start_server(recoverable.initial(range(1, 21)))
    admin = server.admin()
    mark = tmp_path / "mark"
    child = worker_process(server, tmp_path, "slow", f"""
        import time
        import recoverable
        class Slow(recoverable.Tally):
            def handle(self, view, x, event):
                Path({str(mark)!r}).write_text(str(len(x["items"])))
                time.sleep(60 if len(x["items"]) >= 6 else 0.05)  # killed here: no request in flight
                return super().handle(view, x, event)
        Worker(sys.argv[1], [Slow, recoverable.Feeder], client=client, lease_ms=1000, wait_ms=500).run()
        """)
    try:
        until(lambda: mark.exists() and mark.read_text().isdigit() and int(mark.read_text()) >= 6, 30,
              "the slow Worker took in six numbers")
    finally:
        child.send_signal(signal.SIGKILL)
        child.wait()
    tally, = of_type(admin, recoverable.TALLY)
    assert 6 <= len(tally["items"]) < 20 and tally["items"] == order[:len(tally["items"])]
    run(server, recoverable.PROGRAMS)
    tally, = of_type(admin, recoverable.TALLY)
    assert tally["items"] == order and tally["total"] == 210, "each number once, in order"
    # Restore to the prefix that holds three numbers: they are the state, the rest unread again.
    third = [r for r in records(admin) if r["actor"] == "gen:0" and "read" in ops(r)][2]
    admin.restore(third["index"])
    tally, = of_type(admin, recoverable.TALLY)
    assert tally["items"] == order[:3]
    run(server, recoverable.PROGRAMS)
    tally, = of_type(admin, recoverable.TALLY)
    assert tally["items"] == order and tally["total"] == 210


def test_nonconforming_commits_are_refused_and_nothing_is_applied(start_server):
    server = start_server(nonconforming.initial())
    admin = server.admin()
    results = nonconforming.misbehave(server.engine())
    assert results["not owned"] == ("illegal_step", 1, "endpoint_not_owned")
    assert results["not arrived"] == ("illegal_step", 1, "payload_mismatch")
    assert results["term while owning"] == ("illegal_step", 1, "term_not_empty")
    assert results["legal"][0] == "applied"
    assert results["old n"] == ("stale_right",)
    assert results["released"] == ("stale_right",)
    assert [ops(r) for r in records(admin)] == [["comp"]], "only the legal commit"
    assert of_type(admin, nonconforming.TYPE)[0] == {"touched": 1}


def test_a_worker_crashing_mid_activation_loses_nothing_committed(start_server, tmp_path: Path):
    server = start_server(crasher.initial(limit=6, crash_at=3), {"lease.reaper_interval_ms": 200})
    admin = server.admin()
    marker = tmp_path / "crashed"
    child = worker_process(server, tmp_path, "crashing", f"""
        import crasher
        crasher.Crashy.marker = Path({str(marker)!r})
        # thread mode: the program runs in the Worker process, so its crash is the Worker's
        Worker(sys.argv[1], crasher.PROGRAMS, client=client, lease_ms=1000, wait_ms=500, isolation="thread").run()
        """)
    try:
        assert child.wait(30) == 17 and marker.exists()
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()
    assert of_type(admin, crasher.TYPE)[0]["steps"] == 3, "the crashed activation committed nothing"
    assert admin.rights(), "its right is still held, until the lease expires"
    run(server, crasher.PROGRAMS)
    assert of_type(admin, crasher.TYPE)[0]["steps"] == 6
    steps = [codec.decode_typed(Payload.from_json(r["steps"][0]["data"]))[1]["steps"]
             for r in records(admin) if r["steps"]]
    assert steps == [1, 2, 3, 4, 5, 6], "each step committed once"


def test_every_example_declares_its_failure_contract():
    """sdk.md §6.4: every production program declares a refusal transition or states its failure
    contract; the examples are written as production programs."""
    from entelia.lint import failure_contract_problems

    programs = [p for m in (counter, crasher, dispatcher, echo, ender, orders, ping_pong, recoverable, router, spawner)
                for p in m.PROGRAMS]
    assert len(programs) == 19
    assert failure_contract_problems(programs) == []
