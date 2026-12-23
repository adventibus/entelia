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
from entelia.testing import compares_views
from entelia.worker import Activation, Backoff, Worker

from .programs import TEST_ISOLATION, Counter, Echo, Faulty, Flood, OnTheWorker, PingPong, Sleeper, m0

FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2), "isolation": TEST_ISOLATION}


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
    client = compares_views(server.engine(transport=transport))
    client.http._client.event_hooks["response"].extend(hooks)
    return Worker(server.url, programs, client=client, **{**FAST, **kw})


def joined(t: threading.Thread) -> None:
    """``run`` returned after ``stop`` (no hang)."""
    t.join(15)
    assert not t.is_alive(), "the Worker did not stop"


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
        joined(t)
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
    joined(t)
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
    joined(t)
    # Each unknown right was released: none is held, and nothing was committed under one.
    assert admin.rights() == []
    assert commits_per_actor(admin) == Tally()


def test_heartbeats_keep_a_long_activation(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})]))
    admin = server.admin()
    statuses: list[int] = []
    record = lambda r: r.request.url.path.endswith("/commit") and statuses.append(r.status_code)
    w = worker(server, [Sleeper(2.5)], lease_ms=1_000, hooks=[record])
    t = w.start()
    until(lambda: quiet(admin), what="the sleeper rests")
    w.stop()
    joined(t)
    assert states(admin)["gen:0"] == {"count": 1}
    # The commit after 2.5 s under a 1 s lease was accepted: the lease was renewed meanwhile.
    assert statuses and set(statuses) == {200}, statuses


def test_a_revoked_activation_ends_and_the_executor_continues(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})]))
    admin = server.admin()
    sent: list[str] = []
    record = lambda r: sent.append(r.request.url.path)
    statuses: list[tuple[str, int]] = []
    w = worker(server, [Sleeper(2.0)], lease_ms=1_500,
               hooks=[record, lambda r: statuses.append((r.request.url.path, r.status_code))])
    t = w.start()
    until(lambda: admin.rights(), what="an activation")
    first = admin.rights()[0]["right"]
    admin.revoke("gen:0")
    until(lambda: quiet(admin), what="a second activation completes")
    w.stop()
    joined(t)
    assert states(admin)["gen:0"] == {"count": 1}
    journal = admin.journal()["records"]
    assert all(r["steps"] == [] or r["actor"] == "gen:0" for r in journal)
    # The first activation's commit was never applied: the count was made by a later right.
    assert server.engine().outcome(first, 0).status == "not_applied"
    # The heartbeat saw the revoke: the first activation's commit was not even sent.
    assert ("/v1/engine/commit", 409) not in statuses, statuses


def test_program_failures_release_with_doubling_hints(start_server):
    server = start_server(m0([("test.faulty", {"mode": "raise"}), ("test.faulty", {"mode": "illegal"}),
                              ("test.unknown", {})]), {"scheduler.max_retry_delay_ms": 100})
    bodies: list[dict] = []

    def record(response: httpx.Response) -> None:
        if response.request.url.path in ("/v1/engine/release", "/v1/engine/commit"):
            bodies.append({"path": response.request.url.path, **json.loads(response.request.content)})

    # offer_types=False: offered every type, so the unknown one too (with types it never is)
    w = worker(server, [Faulty()], hooks=[record], error_retry_ms=50, max_error_retry_ms=200,
               unknown_type_retry_ms=777, max_activations=1, offer_types=False)
    t = w.start()
    counts = lambda: [sum(b["executor"] == e for b in list(bodies)) for e in ("gen:0", "gen:1", "gen:2")]
    until(lambda: (lambda c: c[0] >= 4 and c[1] >= 2 and c[2] >= 1)(counts()), what="repeated failures")
    # Releases before the stop only: a right acquired while stopping is released untouched, with
    # hint 0 (sdk.md §6, graceful stop).
    before = list(bodies)
    w.stop()
    joined(t)
    hints = {e: [b.get("retry_after_ms") for b in before if b["executor"] == e and b["path"].endswith("release")]
             for e in ("gen:0", "gen:1", "gen:2")}
    # A defect (sdk.md §6.4): the doubling hint, then at the third attempt on the
    # same view: the longest hint, and it is stuck.
    assert hints["gen:0"][:4] == [50, 100, 200, 200], hints
    # A step refused locally depends only on the view and the state: stuck at once.
    assert hints["gen:1"][:2] == [200, 200], hints
    assert set(hints["gen:2"]) == {777}, hints
    assert {s["executor"]: s["code"] for s in w.health()["stuck"]} == {"gen:0": "RuntimeError",
                                                                      "gen:1": "program_error"}
    # The illegal step was refused locally: no commit reached the Engine.
    assert not [b for b in bodies if b["path"].endswith("commit")]


def test_a_representation_limit_is_not_a_program_failure(start_server, caplog):
    """A legal commit beyond the count range (``limit_exceeded``, engine.md §4) is retried later
    with the longest hint (sdk.md §6.4: it can clear when other executors move), never counted,
    never refused, and logged as a limit of the implementation, not as a failed program."""
    server = start_server(m0([("test.flood", {}), ("test.unknown", {})], [(0, 1)]))
    releases: list[dict] = []

    def record(response: httpx.Response) -> None:
        if response.request.url.path == "/v1/engine/release":
            releases.append(json.loads(response.request.content))

    w = worker(server, [Flood()], hooks=[record], error_retry_ms=50, max_error_retry_ms=200, max_activations=1)
    caplog.set_level("WARNING", logger="entelia.worker")
    t = w.start()
    until(lambda: len([r for r in list(releases) if r["executor"] == "gen:0"]) >= 3, what="two refused floods")
    before = list(releases)  # a right acquired while stopping is released with hint 0
    w.stop()
    joined(t)
    hints = [r.get("retry_after_ms") for r in before if r["executor"] == "gen:0"]
    assert hints[:3] == [0, 200, 200], hints  # the first flood is applied, the next ones refused
    assert w.health()["stuck"] == [] and w.health()["counters"]["defects"] == 0
    messages = [r.getMessage() for r in caplog.records]
    assert any("a limit of the implementation" in m and "step 2: the count limit" in m for m in messages), messages
    assert not any("failed" in m for m in messages), messages
    assert server.engine().outcome(0, 0).status == "applied"  # the first flood


def test_capacity_bounds_concurrent_activations(start_server):
    server = start_server(m0([("test.sleeper", {"count": 0})] * 6))
    admin = server.admin()
    w = worker(server, [Sleeper(0.3)], max_activations=2)
    t = w.start()
    until(lambda: quiet(admin), what="all sleepers rest")
    w.stop()
    joined(t)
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
    joined(t)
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
    joined(t)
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
    joined(t)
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
    # the acquire returns a right the stopping Worker must not run. The executor is a standard program,
    # which says that it has nothing to do until an input comes (a raw program's return says nothing).
    from .standard_programs import Relay
    from .standard_programs import m0 as typed_m0

    server = start_server(typed_m0([("sp.relay", {"got": [], "sent": 0, "exposed": True})], exposure={"echo": 0}))
    admin, ext = server.admin(), server.external("echo")
    acquired: list[int] = []
    record = lambda r: r.request.url.path.endswith("acquire") and r.status_code == 200 and acquired.append(1)
    w = worker(server, [Relay], wait_ms=5_000, max_activations=1, hooks=[record])
    t = w.start()
    until(lambda: acquired and not admin.rights(), what="the first, idle activation released")
    time.sleep(0.2)
    w.stop()
    id = ext.submit("echo", b"v:late")
    t.join(15)
    assert len(acquired) == 2, "the long-poll returned a right after stop()"
    assert admin.rights() == [], "released"
    assert ext.status("echo", id) == {"status": "pending"}, "not run"


def first(n: int, path: str, mode: str):
    """Loses the first ``n`` requests to ``path`` (``mode`` as ``Lossy``)."""
    count = [0]

    def rule(request: httpx.Request):
        if request.url.path == path:
            count[0] += 1
            if count[0] <= n:
                return mode
        return None

    return rule


def test_concurrent_lost_acquires_are_settled_without_a_deadlock(start_server):
    """worker.md §4.2a with several slots: the answers of six acquires, most of them in flight at
    once, are lost; every unknown right is released, the programs complete, ``stop`` returns."""
    server = start_server(m0([("test.counter", {"count": 0})] * 3))
    admin = server.admin()
    lossy = Lossy(first(6, "/v1/engine/acquire", "after"))
    w = worker(server, [Counter(5)], transport=lossy, max_activations=4)
    t = w.start()
    until(lambda: lossy.lost["after /v1/engine/acquire"] == 6 and quiet(admin), what="settled and done")
    w.stop()
    joined(t)
    assert commits_per_actor(admin) == Tally({"gen:0": 5, "gen:1": 5, "gen:2": 5})
    assert admin.rights() == []


@pytest.mark.parametrize("cut", ["lost answer", "stopped before the output"])
def test_an_activation_that_ends_after_taking_inputs_keeps_its_outputs(start_server, monkeypatch, cut):
    """The commit that took the inputs is applied and the activation ends (worker.md §4.2: its answer was
    lost, or the program stopped): the next activation posts the outputs, from the committed state. It starts at
    once, not after the idle interval (a minute here): the Worker did not say that there was nothing to do."""
    server = start_server(m0([("test.echo", {"seen": []})], exposure={"echo": 0}))
    ext = server.external("echo")
    ids = [ext.submit("echo", f"m{k}".encode()) for k in range(3)]
    path = "/v1/engine/commit" if cut == "lost answer" else "/v1/engine/outputs"
    lossy = Lossy(first(1, path, "after")) if cut == "lost answer" else None
    if not lossy:
        post, stops = Activation.output, [1]

        def output(self, *args):
            if stops:
                stops.pop()
                raise RuntimeError("stopped")
            return post(self, *args)
        monkeypatch.setattr(Activation, "output", output)
    w = worker(server, [Echo()], transport=lossy)
    t = w.start()
    until(lambda: len(ext.outputs("echo")) == 3, what="three outputs")
    w.stop()
    joined(t)
    assert lossy.lost[f"after {path}"] == 1 if lossy else not stops
    assert {o["key"] for o in ext.outputs("echo")} == {f"echo-{i}" for i in ids}


class SlowFirstCommit(httpx.BaseTransport):
    """The first commit is applied but its answer lost, and the outcome query then answers (as
    if before the commit was applied) ``not_applied, possible``: the resend meets ``409``."""

    def __init__(self) -> None:
        self.inner = httpx.HTTPTransport()
        self.commits = 0
        self.faked = 0
        self.statuses: list[int] = []

    def handle_request(self, request: httpx.Request) -> httpx.Response:
        path = request.url.path
        if path.startswith("/v1/engine/commits/") and self.faked == 0:
            self.faked += 1
            return httpx.Response(200, json={"status": "not_applied", "possible": True}, request=request)
        response = self.inner.handle_request(request)
        if path == "/v1/engine/commit":
            self.commits += 1
            response.read()
            self.statuses.append(response.status_code)
            if self.commits == 1:
                raise httpx.ReadTimeout("response lost")
        return response


def test_a_409_after_a_lost_answer_is_settled(start_server):
    """worker.md §4.1: a ``409`` after an attempt whose answer was lost goes through §4.2; the
    commit was applied, so the activation continues and nothing waits for a lease."""
    server = start_server(m0([("test.counter", {"count": 0})]))
    admin = server.admin()
    transport = SlowFirstCommit()
    w = worker(server, [Counter(4)], transport=transport)  # the default 30 s lease
    t = w.start()
    until(lambda: quiet(admin), timeout=10, what="done without waiting for a lease")
    w.stop()
    joined(t)
    assert transport.statuses[:2] == [200, 409]
    assert commits_per_actor(admin) == Tally({"gen:0": 4})


def test_settling_never_releases_a_right_in_use(start_server):
    """A settler and a slot that just received a right: the right is known in the same step,
    so the settler does not release it (the activation's commits are all accepted)."""
    server = start_server(m0([("test.counter", {"count": 0})] * 4))
    admin = server.admin()
    statuses: list[int] = []
    record = lambda r: r.request.url.path == "/v1/engine/commit" and statuses.append(r.status_code)
    lossy = Lossy(every(2, "/v1/engine/acquire", "after"))
    w = worker(server, [Counter(6, pause=0.02)], transport=lossy, max_activations=4, hooks=[record])
    t = w.start()
    until(lambda: quiet(admin), timeout=60, what="done")
    w.stop()
    joined(t)
    assert set(statuses) == {200}, statuses
    assert commits_per_actor(admin) == Tally({f"gen:{k}": 6 for k in range(4)})


class NeverPossible(httpx.BaseTransport):
    """The first commit is lost on the way, and the right is revoked before the outcome query,
    which then says ``not_applied, possible: false``: the Worker must not resend it."""

    def __init__(self, admin) -> None:
        self.inner = httpx.HTTPTransport()
        self.admin = admin
        self.commits: list[int] = []
        self.revoked = False

    def handle_request(self, request: httpx.Request) -> httpx.Response:
        path = request.url.path
        if path == "/v1/engine/commit" and not self.commits:
            self.commits.append(0)
            raise httpx.WriteError("lost on the way")
        if path.startswith("/v1/engine/commits/") and not self.revoked:
            self.revoked = True
            self.admin.revoke("gen:0")
        response = self.inner.handle_request(request)
        if path == "/v1/engine/commit":
            response.read()
            self.commits.append(response.status_code)
        return response


def test_not_possible_is_never_resent(start_server):
    server = start_server(m0([("test.counter", {"count": 0})]))
    admin = server.admin()
    transport = NeverPossible(server.admin())
    w = worker(server, [Counter(3)], transport=transport)
    t = w.start()
    until(lambda: quiet(admin), what="done")
    w.stop()
    joined(t)
    assert commits_per_actor(admin) == Tally({"gen:0": 3})
    # The lost one, never resent (no 409), then three applied and the rest.
    assert transport.commits == [0, 200, 200, 200, 200]


def test_backoff_grows_while_the_engine_is_unreachable():
    """worker.md §4.5: exponential backoff (here 20 ms doubling to 200 ms), not a fixed delay."""
    attempts = [0]

    def refuse(request: httpx.Request) -> httpx.Response:
        attempts[0] += 1
        raise httpx.ConnectError("refused")

    from entelia.client import EngineClient

    client = EngineClient("http://engine", "t", transport=httpx.MockTransport(refuse))
    w = Worker("http://engine", [Counter(1)], client=client, max_activations=1, **FAST)
    t = w.start()
    time.sleep(1.5)
    w.stop()
    joined(t)
    # Growing: ~10 attempts in 1.5 s; a fixed 10–20 ms delay would make ~100.
    assert 4 <= attempts[0] <= 20, attempts[0]


class Answers(httpx.BaseTransport):
    """Answers requests to ``path`` with ``answer(request, k)`` (``None``: the server's own)."""

    def __init__(self, path: str, answer) -> None:
        self.inner = httpx.HTTPTransport()
        self.path = path
        self.answer = answer
        self.count = 0

    def handle_request(self, request: httpx.Request) -> httpx.Response:
        if request.url.path == self.path:
            self.count += 1
            fake = self.answer(request, self.count)
            if fake is not None:
                return fake
        return self.inner.handle_request(request)


def test_a_commit_the_engine_cannot_realize_is_not_resent_forever(start_server):
    """``500 realization_failed`` on every commit: settled once (not applied), then released as an
    Engine fault with the error hint; a bounded number of attempts, and ``stop`` returns."""
    server = start_server(m0([("test.counter", {"count": 0})]))
    admin = server.admin()
    failing = Answers("/v1/engine/commit", lambda r, k: httpx.Response(
        500, json={"error": "realization_failed", "message": "injected"}, request=r))
    w = worker(server, [Counter(3)], transport=failing)
    t = w.start()
    time.sleep(2.0)
    w.stop()
    joined(t)
    assert 1 <= failing.count <= 12, failing.count  # a few, with doubling hints; not thousands
    assert admin.rights() == []
    assert commits_per_actor(admin) == Tally()


def test_a_garbled_acquire_answer_does_not_stall_settling(start_server):
    """A 200 that is not JSON (a proxy's page) on one acquire, a lost answer on the next: the
    slot survives, the uncertain acquire is settled, the program completes."""
    from entelia.client import EngineClient

    server = start_server(m0([("test.counter", {"count": 0})] * 2))
    admin = server.admin()

    def garble(request, k):
        if k == 1:
            return httpx.Response(200, text="<html>proxy</html>", request=request)
        return None

    count = [0]

    def lose_second(request):
        if request.url.path == "/v1/engine/acquire":
            count[0] += 1
            return "after" if count[0] == 2 else None
        return None

    lossy = Lossy(lose_second)
    garbler = Answers("/v1/engine/acquire", garble)
    lossy.inner = garbler
    client = EngineClient(server.url, server.token("worker.token"), transport=lossy)  # no API check: garbled on purpose
    w = Worker(server.url, [Counter(4)], client=client, max_activations=2, **FAST)
    t = w.start()
    until(lambda: quiet(admin) and commits_per_actor(admin).total() == 8, what="done")
    w.stop()
    joined(t)
    assert admin.rights() == []
    assert garbler.count >= 2 and lossy.lost["after /v1/engine/acquire"] == 1


# ---- the right lifecycle (worker.md §3, §4.6; audit B1, B6, B′3–B′6) ----------------------------


def test_a_hung_program_is_given_up_and_the_executor_continues(start_server):
    """B′3: a program that commits nothing for ``stall_ms`` loses its right, though
    heartbeats would renew it; another Worker continues; the hung program sends nothing later."""
    server = start_server(m0([("test.sleeper", {"count": 0})]))
    admin = server.admin()
    sent: list[str] = []
    hung = worker(server, [Sleeper(5.0)], lease_ms=60_000, heartbeat_ms=200, stall_ms=1_000,
                  max_activations=1, hooks=[lambda r: sent.append(r.request.url.path)])
    t = hung.start()
    until(lambda: admin.rights(), what="the hung activation")
    started = time.monotonic()
    until(lambda: not admin.rights(), timeout=5, what="the hung activation's right released")
    assert time.monotonic() - started < 3, "released at the limit, not at the 60 s lease"
    hung.stop()
    other = worker(server, [Sleeper(0.0)], worker_id="other")
    t2 = other.start()
    until(lambda: states(admin)["gen:0"] == {"count": 1}, what="another Worker counts")
    joined(t)  # the hung program woke; its commit was refused locally
    other.stop()
    joined(t2)
    assert "/v1/engine/commit" not in sent, "nothing sent under the given-up right"


def test_a_worker_cut_off_from_the_engine_assumes_its_rights_lost(start_server):
    """B′5, B′4: heartbeats fail for a whole lease, so the activation is lost (``ended``): its
    commit is not sent, though the program finishes after the lease."""
    server = start_server(m0([("test.sleeper", {"count": 0})]), {"lease.reaper_interval_ms": 50})
    admin = server.admin()
    seen: list[bool] = []

    class Watch(Sleeper):
        def run(self, act):
            try:
                super().run(act)
            finally:
                seen.append(act.ended)

    lossy = Lossy(every(1, "/v1/engine/heartbeat", "before"))
    w = worker(server, [Watch(2.5)], lease_ms=1_000, max_activations=1, transport=lossy)
    t = w.start()
    until(lambda: seen, timeout=10, what="the activation returns")
    w.stop()
    joined(t)
    assert seen[0] is True, "ended reflects the lost right"
    assert lossy.sent["/v1/engine/commit"] == 0, "no commit sent after the lease could have run out"
    assert admin.rights() == [] and states(admin)["gen:0"] == {"count": 0}


def test_stopping_with_a_commit_outcome_unknown_releases_the_right(start_server):
    """B6: the Worker stops before it learns a commit's outcome; it releases the right rather than
    leaving it held until its lease (here a minute) runs out."""
    server = start_server(m0([("test.counter", {"count": 0})]))
    admin = server.admin()

    def rule(request):
        path = request.url.path
        return "after" if path == "/v1/engine/commit" else "before" if path.startswith("/v1/engine/commits/") else None

    lossy = Lossy(rule)
    w = worker(server, [Counter(1)], lease_ms=60_000, max_activations=1, transport=lossy)
    t = w.start()
    until(lambda: lossy.sent["/v1/engine/commit"] and any(k.startswith("before /v1/engine/commits/") for k in lossy.lost),
          what="the outcome query failing")
    w.stop()
    joined(t)
    assert admin.rights() == [], "released at stop"


class DelayedAcquire(httpx.BaseTransport):
    """The first acquire answers nothing and is applied only after the Worker's listing of its
    rights (a delayed apply, audit B1); the right it issues is recorded."""

    def __init__(self) -> None:
        self.inner = httpx.HTTPTransport()
        self.held: httpx.Request | None = None
        self.issued: list[int] = []
        self.renewed: list[int] = []
        self.done = False

    def handle_request(self, request: httpx.Request) -> httpx.Response:
        path = request.url.path
        if path == "/v1/engine/acquire" and not self.done and self.held is None:
            request.read()
            self.held = request
            raise httpx.ReadTimeout("response lost")
        if path == "/v1/engine/heartbeat":
            request.read()
            self.renewed += [r["right"] for r in json.loads(request.content)["rights"]]
        response = self.inner.handle_request(request)
        if path == "/v1/engine/rights" and self.held is not None and not self.done:
            response.read()
            late = self.inner.handle_request(self.held)
            late.read()
            self.issued.append(json.loads(late.content)["right"])
            self.done = True
        return response


def test_a_delayed_acquire_after_settling_ends_by_its_lease(start_server):
    """B1 under finite leases (Q5 revised): a right issued after the Worker's listing is never
    known to the Worker, so never renewed; it ends by expiry and its executor runs later."""
    server = start_server(m0([("test.counter", {"count": 0})] * 2), {"lease.reaper_interval_ms": 50})
    admin = server.admin()
    delayed = DelayedAcquire()
    w = worker(server, [Counter(3)], lease_ms=1_000, max_activations=1, transport=delayed)
    t = w.start()
    until(lambda: delayed.done and quiet(admin), what="both executors counted")
    w.stop()
    joined(t)
    [x] = delayed.issued
    assert x not in delayed.renewed, "the unknown right was never renewed"
    outcome = server.engine().outcome(x, 0)
    assert (outcome.status, outcome.possible) == ("not_applied", False), "it ended unused"
    assert states(admin) == {"gen:0": {"count": 3}, "gen:1": {"count": 3}}


def test_workers_keep_running_through_a_restore(start_server):
    """B′6: a restore while Workers run ends every right; the same Workers acquire again and
    finish; each increment is in the kept history once."""
    server = start_server(m0([("test.counter", {"count": 0})] * 3), {"lease.reaper_interval_ms": 50})
    admin = server.admin()
    workers = [worker(server, [Counter(60, pause=0.005)], worker_id=f"w{i}", lease_ms=1_000) for i in range(2)]
    threads = [w.start() for w in workers]
    until(lambda: admin.journal(limit=1)["journal_length"] >= 60, what="work in progress")
    _, length = admin.restore(30)
    assert length == 30
    until(lambda: quiet(admin), timeout=60, what="all counters done after the restore")
    for w in workers:
        w.stop()
    for t in threads:
        joined(t)
    assert [states(admin)[f"gen:{k}"]["count"] for k in range(3)] == [60, 60, 60]
    assert [commits_per_actor(admin)[f"gen:{k}"] for k in range(3)] == [60, 60, 60], "each increment once"


def test_a_long_polled_right_is_not_assumed_lost(start_server):
    """worker.md §3: the lease is counted from the acquire's sending, but a right is judged lost
    only after a renewal including it fails: a right granted late in a long poll, on a healthy
    Engine, keeps its activation (review of B′5)."""
    server = start_server(m0([("test.sleeper", {"count": 0})]))
    admin, engine = server.admin(), server.engine()
    first = engine.acquire("a", lease_ms=10_000, wait_ms=0)
    engine.release(first, retry_after_ms=1_300)  # offered again late in the next long poll
    seen: list[bool] = []

    class Watch(Sleeper):
        def run(self, act):
            try:
                super().run(act)
            finally:
                seen.append(act.ended)

    w = worker(server, [Watch(1.0)], lease_ms=1_500, wait_ms=1_450, max_activations=1)
    t = w.start()
    until(lambda: seen, timeout=10, what="the activation returns")
    w.stop()
    joined(t)
    assert seen[0] is False and states(admin)["gen:0"] == {"count": 1}


def test_lifecycle_settings_are_checked():
    for kw in [{"lease_ms": 0}, {"lease_ms": True}, {"lease_ms": 1_000, "heartbeat_ms": 1_000},
               {"stall_ms": 0}, {"heartbeat_ms": -1}]:
        with pytest.raises(ValueError):
            Worker("http://127.0.0.1:1", [Counter()], **kw)


class Returns(OnTheWorker):
    """An exposed program that returns once without committing, then commits: returning gives the right back,
    and says nothing about whether there is more to do."""

    type = "test.returns"

    def __init__(self) -> None:
        self.activations: list[float] = []

    def run(self, act: Activation) -> None:
        self.activations.append(time.monotonic())
        if len(self.activations) == 1:
            return
        ex = act.execution()
        ex.compute(codec.typed(self.type, {"done": True}))
        act.commit(ex)


def test_a_program_that_returns_without_committing_is_offered_again_not_left_idle(start_server):
    """The Worker does not read a raw program's return as "nothing to do": the executor is not left for the
    Engine's idle interval (a minute here), it is offered again as the scheduler's policy says."""
    server = start_server(m0([("test.returns", {"done": False})], exposure={"returns": 0}))
    admin = server.admin()
    program = Returns()
    w = worker(server, [program])
    t = w.start()
    until(lambda: states(admin)["gen:0"] == {"done": True}, what="the second activation committed", timeout=20)
    w.stop()
    joined(t)
    assert program.activations[1] - program.activations[0] < 10


def test_a_worker_whose_credential_is_disabled_gives_up(start_server):
    """A disabled credential is never enabled again (E10-04): its Worker stops instead of asking forever. This is
    how a package host fences off the Workers of a host that died (worker.md §4.4, worker-package.md §11)."""
    import hashlib

    from entelia.client import EngineClient
    from entelia.worker import WorkerFatal

    server = start_server(m0([("test.counter", {"count": 0})]))
    admin = server.admin()
    admin.add_worker_credential("w", hashlib.sha256(b"w-token").hexdigest(), classes=None)
    client = EngineClient(server.url, "w-token", hooks=server.hooks)
    server.clients.append(client)
    w = Worker(server.url, [Counter(10**9, pause=0.01)], client=client, worker_id="w/1", **FAST)
    t = w.start()
    until(lambda: states(admin)["gen:0"]["count"] > 3, what="the Worker counts")
    admin.disable_worker_credential("w")
    t.join(30)
    assert not t.is_alive(), "the Worker went on asking under a disabled credential"
    assert isinstance(w.fatal, WorkerFatal) and "disabled" in str(w.fatal)
    count = states(admin)["gen:0"]["count"]
    time.sleep(1)
    assert states(admin)["gen:0"]["count"] == count      # nothing commits under the disabled credential
