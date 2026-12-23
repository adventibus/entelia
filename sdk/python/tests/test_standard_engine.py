"""``StandardExecutor`` on the real Engine, its history checked by the oracle (``start_server``)."""

from __future__ import annotations

import enum
import json
import os
import signal
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

import httpx
import pytest

from entelia import raw
from entelia.budget import Budget
from entelia.errors import Transient
from entelia.standard import Message, StandardExecutor, State, handle, on_input, on_refusal, state
from entelia.wire import Init, plus

from .standard_programs import m0
from .test_budgets import Traffic
from .test_worker import Lossy, every, joined, quiet, states, until, worker


class Ask(Message, tag="ask"):
    key: int


class Answer(Message, tag="answer"):
    key: int


class ClientState(State):
    to: raw.Endpoint
    asked: int = 0
    open: set[int] = set()
    answered: list[int] = []


class Asker(StandardExecutor[ClientState]):
    type = "asker"

    @handle(Answer)
    def answer(self, ctx, m):
        if m.key in ctx.state.open:
            ctx.state.open.remove(m.key)
            ctx.state.answered.append(m.key)

    @state
    def ask(self, ctx):
        while ctx.state.asked < 12:
            ctx.state.asked += 1
            ctx.state.open.add(ctx.state.asked)
            ctx.send(ctx.state.to, Ask(ctx.state.asked))
            ctx.commit()


class ServerState(State):
    served: int = 0


class Slow(StandardExecutor[ServerState]):
    type = "slow"

    @state
    def serve(self, ctx):
        pass

    @handle(Ask)
    def asked(self, ctx, m):
        ctx.state.served += 1


class Relay(State):
    keys: list[int] = []
    via: raw.Endpoint | None = None


class Answerer(StandardExecutor[Relay]):
    type = "answerer"

    @handle(Ask)
    def asked(self, ctx, m):
        ctx.state.via = ctx.via
        ctx.state.keys.append(m.key)

    @state
    def serve(self, ctx):
        for key in ctx.state.keys:
            time.sleep(0.01)  # a plain call to the outside
            ctx.send(ctx.state.via, Answer(key))
        ctx.state.keys = []


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_two_executors_on_the_engine(start_server, isolation):
    server = start_server(m0([("asker", ClientState(to=plus(Init(0))).to_value()), ("answerer", Relay().to_value())],
                             channels=[(0, 1)]))
    admin = server.admin()
    w = worker(server, [Asker(), Answerer()], isolation=isolation)
    t = w.start()
    until(lambda: quiet(admin), what="everything is done")
    s = states(admin)["gen:0"]
    assert sorted(s["answered"]) == list(range(1, 13)) and s["open"] == []
    w.stop()
    joined(t)


# ---- how long an activation lasts, and what a lost answer does (T-07, T-08, T-09) ---------------------------


class Steps(State):
    n: int = 0
    log: str = ""  # a file: one line for each computation, to count them


class Slowly(StandardExecutor[Steps]):
    """Six steps, each computed for 0.15 s, then committed."""
    type = "slowly"

    @state
    def step(self, ctx):
        while ctx.state.n < 6:
            time.sleep(0.15)
            ctx.state.n += 1
            ctx.commit()


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_t07_a_used_up_budget_does_not_end_the_activation_after_its_first_commit(start_server, isolation):
    """The budget is used up within the first commit. The work already begun is still committed, so a
    function of two steps (an intent, then its result) gets to its second under the same right."""
    server = start_server(m0([("slowly", Steps().to_value())]))
    admin, traffic = server.admin(), Traffic()
    w = worker(server, [Slowly()], isolation=isolation, hooks=[traffic], budgets={"slowly": Budget(quantum_ms=50)})
    t = w.start()
    until(lambda: quiet(admin), what="six steps")
    w.stop()
    joined(t)
    assert states(admin)["gen:0"]["n"] == 6
    assert list(traffic.per_right("gen:0").values()) == [2, 2, 2], "it yields, but never after one commit"


class Stuck(StandardExecutor[Steps]):
    """Commits for ever, or (from ``n = 1`` on, in its first run) computes for ever."""
    type = "stuck"

    @state
    def go_on(self, ctx):
        while True:
            ctx.state.n += 1
            ctx.commit()
            if ctx.state.log and not os.path.exists(ctx.state.log):
                open(ctx.state.log, "w").close()
                time.sleep(60)
            time.sleep(0.05)


@pytest.mark.parametrize("isolation", ["thread", "process"])
@pytest.mark.parametrize("hangs", [False, True])
def test_t08_the_hard_deadline_always_ends_an_activation(start_server, isolation, hangs, tmp_path):
    """Whether it goes on committing or hangs, after its first commit or later; and the executor goes on
    under another right, from what was committed."""
    server = start_server(m0([("stuck", Steps(log=str(tmp_path / "hung") if hangs else "").to_value())]))
    admin, traffic = server.admin(), Traffic()
    w = worker(server, [Stuck()], isolation=isolation, hooks=[traffic], max_zombies=8, error_retry_ms=50, lease_ms=3_000, heartbeat_ms=100,
               budgets={"stuck": Budget(deadline_ms=600, quantum_ms=600_000, commits=10_000, kill_grace_ms=100)})
    t = w.start()
    until(lambda: w.health()["counters"]["reclaims"] >= 1 and len(traffic.per_right("gen:0")) >= 2, what="a second activation")
    w.stop()
    joined(t)
    done = traffic.applied("gen:0")
    rights = list(traffic.per_right("gen:0").values())
    assert rights[0] == 1 if hangs else 1 < rights[0] <= 13
    assert states(admin)["gen:0"]["n"] == len(done), "every applied commit counts, and nothing else does"


class Once(StandardExecutor[Steps]):
    """Each step is computed differently every time, so a commit computed again would not be the same."""
    type = "once"

    @state
    def step(self, ctx):
        while ctx.state.n < 12:
            with open(ctx.state.log, "ab") as f:
                f.write(b"%d %s\n" % (ctx.state.n, os.urandom(4).hex().encode()))
            ctx.state.n += 1
            ctx.commit()


@pytest.mark.parametrize("isolation", ["thread", "process"])
@pytest.mark.parametrize("mode", ["before", "after"])
def test_t09_a_lost_commit_answer(start_server, isolation, mode, tmp_path):
    """Applied once; the function goes on in the same activation; a commit that has to be sent again is
    the same request, byte for byte, and the program was not run again for it."""
    log, sent = tmp_path / "log", defaultdict(list)
    rule = every(3, "/v1/engine/commit", mode)

    def keep(request: httpx.Request):
        if request.url.path == "/v1/engine/commit":
            b = json.loads(request.content)
            sent[b["right"], b["n"]].append(request.content)
        return rule(request)

    server = start_server(m0([("once", Steps(log=str(log)).to_value())]))
    admin, lossy = server.admin(), Lossy(keep)
    w = worker(server, [Once()], isolation=isolation, transport=lossy)
    t = w.start()
    until(lambda: quiet(admin), what="twelve steps")
    w.stop()
    joined(t)
    assert lossy.lost[f"{mode} /v1/engine/commit"] >= 4 and states(admin)["gen:0"]["n"] == 12
    assert len({x for (x, _), v in sent.items() if json.loads(v[0])["steps"]}) == 1, "one activation"
    assert [int(line.split()[0]) for line in log.read_text().splitlines()] == list(range(12)), "each step computed once"
    again = [v for v in sent.values() if len(v) > 1]
    assert (len(again) >= 4 if mode == "before" else not again) and all(len(set(v)) == 1 for v in again)


# ---- external inputs (worker.md §6) ---------------------------------------------------------------------------


class In(Message, tag="in"):
    n: int


class Taken(State):
    got: list[int] = []


class Taker(StandardExecutor[Taken]):
    type = "taker"

    @on_input(In)
    def given(self, ctx, m):
        ctx.state.got.append(m.n)


def body(n: int) -> bytes:
    return next(iter(dict(In(n).payload().items())))


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_no_input_is_ignored_when_answers_are_lost(start_server, isolation):
    server = start_server(m0([("taker", Taken().to_value())], exposure={"t": 0}))
    admin, ext = server.admin(), server.external("t")
    w = worker(server, [Taker()], isolation=isolation, transport=Lossy(every(2, "/v1/engine/commit", "after")))
    t = w.start()
    for k in range(12):
        ext.submit("t", body(k))
        if k % 4 == 3:
            until(lambda k=k: len(states(admin)["gen:0"]["got"]) == k + 1, what="taken so far")
    w.stop()
    joined(t)
    assert sorted(states(admin)["gen:0"]["got"]) == list(range(12)) and w.health()["counters"]["inputs_ignored"] == 0


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_a_lost_answer_about_inputs_ends_the_activation(start_server, isolation):
    """Only the answer says which inputs the Engine took. Without it nothing is assumed: the activation ends, and the
    next one starts from what is committed."""
    server = start_server(m0([("taker", Taken().to_value())], exposure={"t": 0}))
    admin, ext, traffic = server.admin(), server.external("t"), Traffic()
    traffic.sent, lose = [], every(1, "/v1/engine/commit", "after")

    def rule(request: httpx.Request):
        if request.url.path == "/v1/engine/commit":
            traffic.sent.append(json.loads(request.content))
        return lose(request)
    w = worker(server, [Taker()], isolation=isolation, hooks=[traffic], transport=Lossy(rule))
    t = w.start()
    for k in range(3):
        ext.submit("t", body(k))
        until(lambda k=k: states(admin)["gen:0"]["got"] == list(range(k + 1)), what="taken once")
    w.stop()
    joined(t)
    taken = [c["right"] for c in traffic.sent if c["inputs"]]
    assert len(taken) == len(set(taken)) == 3 and set(taken) <= {r["right"] for r in traffic.releases}, "one right each, given back"


class Refusing(StandardExecutor[Steps]):
    """One commit; what the refusal of it would leave is told apart."""
    type = "refusing"

    @state
    def work(self, ctx):
        if ctx.state.n == 0:
            ctx.state.n = 1

    @on_refusal
    def refused(self, ctx, error):
        ctx.state.n = -1


@pytest.mark.parametrize("unknown_before", [False, True])
def test_a_refusal_after_a_lost_answer_is_not_final(start_server, unknown_before):
    """The first attempt's answer is lost, and the second is refused (both injected; nothing is applied). The
    first may still be applied, so nothing else is committed under that right and count: the activation ends. A refusal
    with no attempt before it is final, and goes to ``@on_refusal``."""
    server = start_server(m0([("refusing", Steps().to_value())]))
    left = ["lost", "refused"] if unknown_before else ["refused"]
    passes = httpx.HTTPTransport()

    class Says(httpx.BaseTransport):
        def handle_request(self, request):
            if request.url.path == "/v1/engine/commit" and left:
                if left.pop(0) == "lost":
                    raise httpx.ReadTimeout("no answer")
                return httpx.Response(413, json={"error": "too_large", "message": "injected"}, request=request)
            return passes.handle_request(request)
    w = worker(server, [Refusing()], isolation="thread", transport=Says())
    t = w.start()
    until(lambda: quiet(server.admin()), what="done")
    w.stop()
    joined(t)
    assert states(server.admin())["gen:0"]["n"] == (1 if unknown_before else -1)


class Stage(enum.Enum):
    WAITING = "waiting"
    WORKING = "working"
    CHECKING = "checking"


class Stages(State):
    stage: Stage = Stage.WAITING
    left: int = 0
    done: list[int] = []


class Staged(StandardExecutor[Stages]):
    """Takes an input, then works in two more control states: nothing from outside comes for them."""
    type = "staged"
    control_field = "stage"
    hangs: str | None = None  # a file: made after the second unit, and then nothing goes on
    fails: list[int] = []     # units that fail once, before anything is committed

    @on_input(In)
    def given(self, ctx, m):
        ctx.state.left = m.n
        ctx.enter(Stage.WORKING)

    @state(Stage.WORKING)
    def work(self, ctx):
        while ctx.state.left:
            if ctx.state.left in self.fails:
                self.fails.remove(ctx.state.left)
                raise Transient("not now", after_ms=300)
            ctx.state.done.append(ctx.state.left)
            ctx.state.left -= 1
            ctx.commit()
            if self.hangs and len(ctx.state.done) == 2:
                Path(self.hangs).touch()
                time.sleep(60)
        ctx.enter(Stage.CHECKING)

    @state(Stage.CHECKING)
    def check_it(self, ctx):
        ctx.enter(Stage.WAITING)


def staged(start_server):
    """The idle interval is a minute, longer than these tests wait: whatever waits for it fails them."""
    server = start_server(m0([("staged", Stages().to_value())], exposure={"s": 0}))
    server.external("s").submit("s", body(4))
    return server


def finished(server) -> bool:
    s = states(server.admin())["gen:0"]
    return s["stage"] == "waiting" and s["done"] == [4, 3, 2, 1]


def test_an_exposed_executor_goes_on_from_control_state_to_control_state(start_server):
    server, traffic = staged(start_server), Traffic()
    w = worker(server, [Staged()], hooks=[traffic])
    t = w.start()
    until(lambda: finished(server) and traffic.hints("gen:0")[-1:] == [None], 10, "all its stages")
    time.sleep(1.5)
    hints = traffic.hints("gen:0")
    w.stop()
    joined(t)
    assert hints == [0, 0, 0, None], "at once while there is more; then not before the interval"


def test_an_exposed_executor_that_failed_is_tried_again_when_its_worker_said(start_server, monkeypatch):
    server = staged(start_server)
    monkeypatch.setattr(Staged, "fails", [4, 2])  # the first with nothing committed by that activation
    w = worker(server, [Staged()])
    t = w.start()
    until(lambda: finished(server), 10, "the failures are over")
    w.stop()
    joined(t)
    assert Staged.fails == []


def test_unfinished_work_goes_on_when_the_lease_of_a_killed_worker_ends(start_server, tmp_path):
    """Killed between two commits of one activation: the next one starts from the last commit."""
    server, mark = staged(start_server), tmp_path / "mark"
    script = tmp_path / "doomed.py"
    script.write_text(f"import sys\nsys.path.insert(0, {str(Path(__file__).parent.parent)!r})\n"
                      "from entelia.worker import Worker\nfrom tests.test_standard_engine import Staged\n"
                      "Staged.hangs = sys.argv[3]\n"
                      "Worker(sys.argv[1], [Staged()], token=sys.argv[2], lease_ms=1000, wait_ms=500).run()\n")
    child = subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token"), str(mark)])
    try:
        until(mark.exists, 30, "two units are committed")
    finally:
        child.send_signal(signal.SIGKILL)
        child.wait()
    assert states(server.admin())["gen:0"]["done"] == [4, 3]
    w = worker(server, [Staged()])
    t = w.start()
    until(lambda: finished(server), 10, "the rest, soon after the lease ended")
    w.stop()
    joined(t)


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_unfinished_work_goes_on_when_a_stopping_worker_cuts_it_off(start_server, tmp_path, monkeypatch, isolation):
    """Not killed: the Worker stops, and gives the right back itself, long before its lease ends."""
    server, mark = staged(start_server), tmp_path / "mark"
    monkeypatch.setattr(Staged, "hangs", str(mark))
    w = worker(server, [Staged()], isolation=isolation, budget=Budget(stop_grace_ms=300), lease_ms=60_000, heartbeat_ms=200)
    t = w.start()
    until(mark.exists, 30, "two units are committed")
    w.stop()
    joined(t)
    monkeypatch.setattr(Staged, "hangs", None)
    assert states(server.admin())["gen:0"]["done"] == [4, 3]
    w = worker(server, [Staged()])
    t = w.start()
    until(lambda: finished(server), 10, "the rest, at once")
    w.stop()
    joined(t)


def test_an_executor_that_is_not_exposed_and_waits_for_an_input_does_not_spin(start_server):
    server, traffic = start_server(m0([("staged", Stages().to_value())])), Traffic()
    w = worker(server, [Staged()], hooks=[traffic], idle_retry_ms=400)
    t = w.start()
    time.sleep(2)
    hints = traffic.hints("gen:0")
    w.stop()
    joined(t)
    assert hints[:3] == [None, 400, 400] and len(hints) <= 7, hints


class SaysIgnored(httpx.BaseTransport):
    """An Engine that says, once, that it did not take the inputs of an applied commit."""

    def __init__(self) -> None:
        self.inner, self.done = httpx.HTTPTransport(), False

    def handle_request(self, request: httpx.Request) -> httpx.Response:
        response = self.inner.handle_request(request)
        if request.url.path == "/v1/engine/commit" and not self.done and (ids := json.loads(request.content).get("inputs")):
            response.read()
            self.done = True
            return httpx.Response(200, json={**response.json(), "inputs_ignored": ids}, request=request)
        return response


@pytest.mark.parametrize("isolation", ["thread", "process"])
def test_an_ignored_input_is_a_broken_protocol_in_an_applied_commit(start_server, isolation, caplog):
    """The commit stays, it is not repeated nor counted as refused, and the executor goes on from it."""
    server = start_server(m0([("taker", Taken().to_value())], exposure={"t": 0}))
    admin, ext = server.admin(), server.external("t")
    w = worker(server, [Taker()], isolation=isolation, transport=SaysIgnored())
    t = w.start()
    ext.submit("t", body(1))
    until(lambda: w.health()["counters"]["inputs_ignored"] == 1, what="reported")
    ext.submit("t", body(2))
    until(lambda: len(states(admin)["gen:0"]["got"]) == 2, what="it goes on")
    w.stop()
    joined(t)
    h = w.health()
    assert states(admin)["gen:0"]["got"] == [1, 2] and not h["stuck"]
    assert any("is applied, but its external inputs" in r.getMessage() for r in caplog.records)


class Careless(raw.Executor):
    """Lists inputs it must not list, and notes what ``commit`` says."""
    type = "careless"
    said: Counter = Counter()

    def execute(self, activation):
        if not (ids := [i.id for i in activation.inputs]):
            return

        def one():
            ex = raw.Execution(activation)
            ex.compute(activation.view.data)
            return ex

        def tries(what, ex, inputs):
            try:
                activation.commit(ex, inputs)
                self.said["sent: " + what] += 1
            except raw.errors.ProgramError:
                self.said[what] += 1

        tries("unknown", one(), [ids[0] + 1000])
        tries("twice in one", one(), [ids[0], ids[0]])
        tries("empty", raw.Execution(activation), ids)
        activation.commit(one(), ids[:1])
        tries("again", one(), ids[:1])


def test_raw_lists_only_inputs_it_was_given_once(start_server):
    server = start_server(m0([("careless", {})], exposure={"c": 0}))
    ext = server.external("c")
    Careless.said.clear()
    w = worker(server, [Careless()])
    t = w.start()
    i = ext.submit("c", b"x")
    until(lambda: ext.status("c", i)["status"] == "committed" and Careless.said["again"], what="taken")
    w.stop()
    joined(t)
    assert Careless.said == {"unknown": 1, "twice in one": 1, "empty": 1, "again": 1}


def test_an_input_is_rolled_back_with_the_commit_that_took_it(start_server):
    """A restore to before that commit takes the mark back too: the input is not offered again, and is sent again
    by who sent it."""
    server = start_server(m0([("taker", Taken().to_value())], exposure={"t": 0}))
    admin, ext = server.admin(), server.external("t")

    def served():
        w = worker(server, [Taker()])
        t = w.start()
        until(lambda: states(admin)["gen:0"]["got"] == [5], what="taken")
        w.stop()
        joined(t)

    first = ext.submit("t", body(5))
    served()
    record = ext.status("t", first)["record"]
    admin.restore(record - 1)
    assert states(admin)["gen:0"]["got"] == []
    again = ext.submit("t", body(5))
    served()
    assert ext.status("t", again)["status"] == "committed"
    assert (ext.status("t", first)["status"], ext.status("t", first)["record"]) == ("rolled_back", record)


def test_a_worker_is_offered_only_the_types_it_hosts(start_server, caplog):
    server = start_server(m0([("slowly", Steps(n=5).to_value()), ("taker", Taken().to_value())]))
    engine, admin = server.engine(), server.admin()
    assert engine.acquire("probe", lease_ms=5000, types=["nothing"]) is None
    r = engine.acquire("probe", lease_ms=5000, types=["taker"])
    assert r is not None and r.executor == "gen:1"
    engine.release(r)
    w = worker(server, [Slowly()])
    assert w.offer_types == ["slowly"]
    caplog.set_level("INFO", logger="entelia.worker")
    t = w.start()
    until(lambda: states(admin)["gen:0"]["n"] == 6, what="its own")
    time.sleep(0.5)  # time enough for further acquires
    w.stop()
    joined(t)
    assert not any("no program for" in r.getMessage() for r in caplog.records)
