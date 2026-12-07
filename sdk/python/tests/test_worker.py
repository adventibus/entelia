"""The Worker runtime (sdk.md §6, worker.md) against a real server: programs run to completion
with several Workers; leases are renewed; lost commit and acquire responses are settled without
duplicates; program failures release with hints; a killed Worker's executors continue elsewhere;
revokes, server restarts, capacity, exposed executors and graceful stop."""

from __future__ import annotations

import json
import signal
import subprocess
import sys
import threading
import time
from collections import Counter as Tally
from pathlib import Path

import httpx
import pytest

from entelia import codec
from entelia.worker import Backoff, Worker

from .programs import Counter, Echo, Faulty, PingPong, Sleeper, m0

FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2)}


def until(condition, timeout: float = 30.0, what: str = "") -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.05)


def states(admin) -> dict[str, object]:
    return {e["executor"]: codec.decode_typed(_payload(e["data"]))[1] for e in admin.executors()}


def _payload(data):
    from entelia.wire import Payload

    return Payload.from_json(data)


def commits_per_actor(admin) -> Tally:
    tally: Tally = Tally()
    start = 1
    while True:
        page = admin.journal(from_=start, limit=1000)
        for r in page["records"]:
            if r["steps"]:
                tally[r["actor"]] += 1
        if not page["records"]:
            return tally
        start = page["records"][-1]["index"] + 1


def worker(server, programs, **kw) -> Worker:
    transport = kw.pop("transport", None)
    hooks = kw.pop("hooks", [])
    client = server.engine(transport=transport)
    client.http._client.event_hooks["response"].extend(hooks)
    return Worker(server.url, programs, client=client, **{**FAST, **kw})


def quiet(admin) -> bool:
    """Nothing executable and no right held: every program has rested."""
    return not admin.executable() and not admin.rights()


def test_programs_run_to_completion_on_two_workers(start_server):
    server = start_server(m0(
        [("test.counter", {"count": 0})] * 3
        + [("test.pingpong", {"count": 0, "serve": True, "served": False}),
           ("test.pingpong", {"count": 0, "serve": False, "served": False})],
        channels=[(3, 4)],
    ))
    admin = server.admin()
    workers = [worker(server, [Counter(15), PingPong(10)], worker_id=f"w{i}") for i in range(2)]
    threads = [w.start() for w in workers]
    until(lambda: quiet(admin), what="all programs rest")
    for w in workers:
        w.stop()
    for t in threads:
        t.join(10)
    s = states(admin)
    assert [s[f"gen:{k}"]["count"] for k in range(3)] == [15, 15, 15]
    assert (s["gen:3"]["count"], s["gen:4"]["count"]) == (9, 10)
    tally = commits_per_actor(admin)
    assert [tally[f"gen:{k}"] for k in range(3)] == [15, 15, 15], "each increment committed once"


class Lossy(httpx.BaseTransport):
    """Loses requests on the way (``before``) or their responses (``after``), as ``rule`` says."""

    def __init__(self, rule) -> None:
        self.inner = httpx.HTTPTransport()
        self.rule = rule
        self.lost: Tally = Tally()
        self.sent: Tally = Tally()

    def handle_request(self, request: httpx.Request) -> httpx.Response:
        self.sent[request.url.path] += 1
        mode = self.rule(request)
        if mode == "before":
            self.lost["before " + request.url.path] += 1
            raise httpx.WriteError("lost on the way")
        response = self.inner.handle_request(request)
        if mode == "after":
            response.read()
            self.lost["after " + request.url.path] += 1
            raise httpx.ReadTimeout("response lost")
        return response


def every(n: int, path: str, mode: str):
    count = [0]

    def rule(request: httpx.Request):
        if request.url.path == path:
            count[0] += 1
            if count[0] % n == 0:
                return mode
        return None

    return rule


@pytest.mark.parametrize("mode", ["before", "after"])
def test_lost_commits_are_settled_without_duplicates(start_server, mode):
    server = start_server(m0([("test.counter", {"count": 0})] * 2))
    admin = server.admin()
    lossy = Lossy(every(3, "/v1/engine/commit", mode))
    w = worker(server, [Counter(12)], transport=lossy)
    t = w.start()
    until(lambda: quiet(admin), what="the counters rest")
    w.stop()
    t.join(10)
    lost = lossy.lost[f"{mode} /v1/engine/commit"]
    assert lost >= 4
    assert [states(admin)[f"gen:{k}"]["count"] for k in range(2)] == [12, 12]
    assert commits_per_actor(admin) == Tally({"gen:0": 12, "gen:1": 12})
    # Each lost commit was settled by one outcome query (worker.md §4.2): one that never arrived
    # was sent again (not applied, still possible); one whose answer was lost was not.
    outcomes = sum(c for path, c in lossy.sent.items() if path.startswith("/v1/engine/commits/"))
    assert outcomes == lost
    records = admin.journal(limit=1000)["journal_length"]
    assert lossy.sent["/v1/engine/commit"] == records + (lost if mode == "before" else 0)


def test_a_lost_acquire_response_releases_the_unknown_right(start_server):
    server = start_server(m0([("test.counter", {"count": 0})]))
    admin = server.admin()
    lossy = Lossy(every(1, "/v1/engine/acquire", "after"))  # every acquire's answer is lost
    w = worker(server, [Counter(3)], transport=lossy, max_activations=1)
    t = w.start()
    until(lambda: lossy.lost["after /v1/engine/acquire"] >= 3, what="lost acquires")
    w.stop()
    t.join(10)
    # Each unknown right was released: none is held, and nothing was committed under one.
    assert admin.rights() == []
    assert commits_per_actor(admin) == Tally()


def test_heartbeats_keep_a_long_activation(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})]))
    admin = server.admin()
    statuses: list[int] = []
    record = lambda r: r.request.url.path.endswith("/commit") and statuses.append(r.status_code)  # noqa: E731
    w = worker(server, [Sleeper(2.5)], lease_ms=1_000, hooks=[record])
    t = w.start()
    until(lambda: quiet(admin), what="the sleeper rests")
    w.stop()
    t.join(10)
    assert states(admin)["gen:0"] == {"count": 1}
    # The commit after 2.5 s under a 1 s lease was accepted: the lease was renewed meanwhile.
    assert statuses and set(statuses) == {200}, statuses


def test_a_revoked_activation_ends_and_the_executor_continues(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})]))
    admin = server.admin()
    sent: list[str] = []
    record = lambda r: sent.append(r.request.url.path)
    w = worker(server, [Sleeper(2.0)], lease_ms=1_500, hooks=[record])
    t = w.start()
    until(lambda: admin.rights(), what="an activation")
    first = admin.rights()[0]["right"]
    admin.revoke("gen:0")
    until(lambda: quiet(admin), what="a second activation completes")
    w.stop()
    t.join(10)
    assert states(admin)["gen:0"] == {"count": 1}
    journal = admin.journal()["records"]
    assert all(r["steps"] == [] or r["actor"] == "gen:0" for r in journal)
    # The first activation's commit was never applied: the count was made by a later right.
    assert server.engine().outcome(first, 0).status == "not_applied"


def test_program_failures_release_with_doubling_hints(start_server):
    server = start_server(m0([("test.faulty", {"mode": "raise"}), ("test.faulty", {"mode": "illegal"}),
                              ("test.unknown", {})]), {"scheduler.max_retry_delay_ms": 100})
    bodies: list[dict] = []

    def record(response: httpx.Response) -> None:
        if response.request.url.path in ("/v1/engine/release", "/v1/engine/commit"):
            bodies.append({"path": response.request.url.path, **json.loads(response.request.content)})

    w = worker(server, [Faulty()], hooks=[record], error_retry_ms=50, max_error_retry_ms=200,
               unknown_type_retry_ms=777, max_activations=1)
    t = w.start()
    until(lambda: sum(b["executor"] == "gen:0" for b in bodies) >= 4, what="repeated failures")
    w.stop()
    t.join(10)
    hints = {e: [b.get("retry_after_ms") for b in bodies if b["executor"] == e and b["path"].endswith("release")]
             for e in ("gen:0", "gen:1", "gen:2")}
    assert hints["gen:0"][:4] == [50, 100, 200, 200], hints
    assert hints["gen:1"][:2] == [50, 100], hints
    assert set(hints["gen:2"]) == {777}, hints
    # The illegal step was refused locally: no commit reached the Engine.
    assert not [b for b in bodies if b["path"].endswith("commit")]


def test_without_local_checks_the_engine_refuses(start_server):
    server = start_server(m0([("test.faulty", {"mode": "illegal"})]))
    statuses: list[int] = []
    w = worker(server, [Faulty()], checks=False, max_activations=1,
               hooks=[lambda r: r.request.url.path.endswith("commit") and statuses.append(r.status_code)])
    t = w.start()
    until(lambda: statuses, what="a commit")
    w.stop()
    t.join(10)
    assert set(statuses) == {422}


def test_capacity_bounds_concurrent_activations(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})] * 6))
    admin = server.admin()
    w = worker(server, [Sleeper(0.3)], max_activations=2)
    t = w.start()
    until(lambda: quiet(admin), what="all sleepers rest")
    w.stop()
    t.join(10)
    assert w.peak == 2
    assert all(s == {"count": 1} for s in states(admin).values())


def test_a_server_restart_is_survived(start_server):
    server = start_server(m0([("test.counter", {"count": 0})] * 2))
    admin = server.admin()
    w = worker(server, [Counter(30, pause=0.02)])
    t = w.start()
    until(lambda: sum(commits_per_actor(admin).values()) >= 10, what="progress")
    server.stop(signal.SIGKILL)
    time.sleep(0.5)
    server.start()
    until(lambda: quiet(admin), timeout=60, what="the counters rest after the restart")
    w.stop()
    t.join(10)
    assert commits_per_actor(admin) == Tally({"gen:0": 30, "gen:1": 30})


def test_a_killed_worker_is_replaced(start_server, tmp_path: Path):
    server = start_server(m0([("test.counter", {"count": 0})] * 3))
    admin = server.admin()
    script = tmp_path / "run_worker.py"
    script.write_text(
        "import sys\n"
        f"sys.path.insert(0, {str(Path(__file__).parent.parent)!r})\n"
        "from entelia.worker import Worker\n"
        "from tests.programs import Counter\n"
        "Worker(sys.argv[1], [Counter(40, pause=0.05)], token=sys.argv[2], lease_ms=1000, wait_ms=500,\n"
        "       worker_id='doomed').run()\n"
    )
    child = subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token")])
    until(lambda: commits_per_actor(admin).total() >= 10, what="the doomed Worker made progress")
    child.send_signal(signal.SIGKILL)
    child.wait()
    held = [r for r in admin.rights() if r["worker"] == "doomed"]
    w = worker(server, [Counter(40, pause=0.0)], worker_id="heir")
    t = w.start()
    until(lambda: quiet(admin), timeout=60, what="the heir finishes")
    w.stop()
    t.join(10)
    assert held, "the killed Worker held rights"
    assert commits_per_actor(admin) == Tally({"gen:0": 40, "gen:1": 40, "gen:2": 40})


def test_an_exposed_executor_takes_inputs_and_posts_outputs(start_server):
    server = start_server(m0([("test.echo", {"seen": []})], exposure={"echo": 0}))
    admin, ext = server.admin(), server.external("echo")
    w = worker(server, [Echo()])
    t = w.start()
    ids = [ext.submit("echo", f"m{k}".encode()) for k in range(5)]
    until(lambda: len(ext.outputs("echo")) == 5, what="five outputs")
    w.stop()
    t.join(10)
    outputs = {o["key"]: o["output"] for o in ext.outputs("echo")}
    assert outputs == {f"echo-{i}": f"echo:m{k}".encode() for k, i in enumerate(ids)}
    assert states(admin)["gen:0"]["seen"] == [f"m{k}" for k in range(5)]
    assert all(ext.status("echo", i)["status"] == "committed" for i in ids)


def test_stop_finishes_running_activations(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})] * 2))
    admin = server.admin()
    w = worker(server, [Sleeper(1.0)])
    t = w.start()
    until(lambda: len(admin.rights()) == 2, what="two activations")
    w.stop()
    t.join(15)
    assert not t.is_alive()
    assert admin.rights() == [], "nothing left held"
    assert all(s == {"count": 1} for s in states(admin).values()), "the running activations finished"
    assert threading.active_count() < 50


def test_a_right_acquired_while_stopping_is_released_untouched(start_server):
    # The Worker stops during a long-poll; an input then makes the exposed executor offerable, and
    # the acquire returns a right the stopping Worker must not run.
    server = start_server(m0([("test.echo", {"seen": []})], exposure={"echo": 0}))
    admin, ext = server.admin(), server.external("echo")
    acquired: list[int] = []
    record = lambda r: r.request.url.path.endswith("acquire") and r.status_code == 200 and acquired.append(1)  # noqa: E731
    w = worker(server, [Echo()], wait_ms=5_000, max_activations=1, hooks=[record])
    t = w.start()
    until(lambda: acquired and not admin.rights(), what="the first, idle activation released")
    time.sleep(0.2)
    w.stop()
    id = ext.submit("echo", b"late")
    t.join(15)
    assert len(acquired) == 2, "the long-poll returned a right after stop()"
    assert admin.rights() == [], "released"
    assert ext.status("echo", id) == {"status": "pending"}, "not run"
