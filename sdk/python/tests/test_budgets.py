"""SDK-02, per-activation budgets (sdk.md §6.3), against a real server: a commit over a per-commit
bound is never sent; an activation that has used up an activation bound yields between commits
(hint 0, nothing counted); intake and the committed state are bounded before the commit is
built; declarations are checked; a built commit is never dropped for an activation budget."""

from __future__ import annotations

import json
from collections import defaultdict

import httpx
import pytest

from entelia import DEFAULT_BUDGET, Budget, Program, transition
from entelia.budget import effective
from entelia.worker import Worker

from .p0_programs import BACKENDS, Backend, Chatty, Count, Fan, Fat, Forever, Looker, Reader, Slow
from .standard_programs import m0
from .test_worker import joined, until, worker


class Traffic:
    """Every commit and release request the Worker sent, parsed."""

    def __init__(self) -> None:
        self.commits: list[dict] = []
        self.releases: list[dict] = []
        self.statuses: list[int] = []

    def __call__(self, response: httpx.Response) -> None:
        path = response.request.url.path
        if path == "/v1/engine/commit":
            self.commits.append({**json.loads(response.request.content), "status": response.status_code})
            self.statuses.append(response.status_code)
        elif path == "/v1/engine/release":
            self.releases.append(json.loads(response.request.content))

    def applied(self, executor: str) -> list[dict]:
        """The applied commits with steps (not the rests)."""
        return [c for c in list(self.commits) if c["executor"] == executor and c["status"] == 200 and c["steps"]]

    def per_right(self, executor: str) -> dict[int, int]:
        out: dict[int, int] = defaultdict(int)
        for c in self.applied(executor):
            out[c["right"]] += 1
        return dict(out)

    def hints(self, executor: str) -> list:
        return [r.get("retry_after_ms") for r in list(self.releases) if r["executor"] == executor]


def state(admin, executor: str):
    from entelia import codec
    from entelia.wire import Payload

    e = next(e for e in admin.executors() if e["executor"] == executor)
    return codec.decode_typed(Payload.from_json(e["data"]))[1]


def fan_state(**kw):
    s = {"phase": "ok", "n": 0, "out": None, "size": 1, "reason": ""}
    s.update(kw)
    return s


OUT = {"chan": {"init": 0}, "sign": "+"}  # Endpoint(Init(0), "+") as data-model value
SINK = ("p0.sink", {})  # the other end of channel 0: a type no Worker here hosts, never offered


# ---- yields -----------------------------------------------------------------------------------------


def test_a_guard_that_never_turns_false_yields_and_shares_the_slot(start_server):
    """Scenario A of the proposal: with ``commits=5`` each activation commits at most five times
    and releases with hint 0; two such executors on one slot both make progress, interleaved, and
    nothing is counted as a failure."""
    server = start_server(m0([("p0.forever", {"n": 0, "reason": ""})] * 2))
    traffic = Traffic()
    w = worker(server, [Forever], max_activations=1, hooks=[traffic], budgets={"p0.forever": Budget(commits=5)})
    t = w.start()
    until(lambda: all(len(traffic.per_right(e)) >= 3 for e in ("gen:0", "gen:1")), what="both progress")
    w.stop()
    joined(t)
    for e in ("gen:0", "gen:1"):
        assert all(k <= 5 for k in traffic.per_right(e).values()), traffic.per_right(e)
        assert set(h for h in traffic.hints(e)[:-1]) == {0}, traffic.hints(e)
    rights = [c["executor"] for c in traffic.commits]
    switches = sum(a != b for a, b in zip(rights, rights[1:]))
    assert switches >= 4, "the executors took turns on the one slot"
    h = w.health()
    assert h["counters"]["yields"] >= 4 and h["counters"]["defects"] == 0 and h["stuck"] == []


def test_the_activation_message_budget_yields_before_a_commit_could_exceed_it(start_server):
    """``messages=2, activation_messages=6``: two messages per commit, so an activation yields after
    three commits (6 − 6 < 2), never after building a commit."""
    server = start_server(m0([("p0.chatty", fan_state(out=OUT)), SINK], channels=[(0, 1)]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Chatty], hooks=[traffic], budgets={"p0.chatty": Budget(messages=2, activation_messages=6)})
    t = w.start()
    until(lambda: state(admin, "gen:0")["size"] == 10, what="nine commits")
    w.stop()
    joined(t)
    assert sorted(traffic.per_right("gen:0").values()) == [3, 3, 3]


def test_the_activation_byte_budget_yields(start_server):
    server = start_server(m0([("p0.chatty", fan_state(out=OUT)), SINK], channels=[(0, 1)]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Chatty], hooks=[traffic], budgets={"p0.chatty": Budget(bytes=2_000, activation_bytes=4_000)})
    t = w.start()
    until(lambda: state(admin, "gen:0")["size"] == 10, what="nine commits")
    w.stop()
    joined(t)
    by_right: dict[int, int] = defaultdict(int)
    for c in traffic.applied("gen:0"):
        by_right[c["right"]] += len(json.dumps(c, separators=(",", ":")))  # about the body's size
    assert len(by_right) >= 2, "it yielded"
    assert all(v <= 4_000 + 600 for v in by_right.values()), by_right


def test_the_time_quantum_yields_between_commits_only(start_server):
    """0.3 s per commit, ``quantum_ms=1000``: at most four commits per activation (the fourth was
    started before the quantum passed, and is sent), and every one of the twelve is committed."""
    server = start_server(m0([("p0.slow", {"n": 0, "reason": ""})]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Slow], hooks=[traffic], budgets={"p0.slow": Budget(quantum_ms=1_000)})
    t = w.start()
    until(lambda: state(admin, "gen:0")["n"] == 12, what="twelve commits")
    w.stop()
    joined(t)
    per = traffic.per_right("gen:0")
    assert len(per) >= 3 and max(per.values()) <= 4, per
    assert sum(per.values()) == 12


def test_a_built_commit_is_never_dropped_for_an_activation_budget(start_server):
    """Each commit makes one external call: with a tight quantum and commit count, every call has
    its commit in the journal (the effect gate refuses a call once the budget is spent, so no call
    is made for a commit that would not be sent)."""
    BACKENDS["looker"] = backend = Backend()

    class Again(Looker):
        type = "p0.again"

        @transition(when=lambda g: g.state.pad < 8)
        def look(self, tx):
            tx.state.result = tx.effect(BACKENDS["looker"])
            tx.state.pad += 1

    server = start_server(m0([("p0.again", {"phase": "idle", "pending": {}, "result": "", "outcome": "", "pad": 0})]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Again], hooks=[traffic], isolation="thread",
               budgets={"p0.again": Budget(commits=3, quantum_ms=50)})
    t = w.start()
    until(lambda: state(admin, "gen:0")["pad"] == 8, what="eight calls")
    w.stop()
    joined(t)
    assert backend.calls == 8 == len(traffic.applied("gen:0"))
    assert w.health()["counters"]["effects_discarded"] == 0


# ---- per-commit bounds -----------------------------------------------------------------------------


@pytest.mark.parametrize("bound, budget, n, size", [
    ("steps", Budget(steps=5), 3, 1),
    ("messages", Budget(messages=3), 4, 1),
    ("bytes", Budget(bytes=3_000), 3, 1_000),
])
def test_a_commit_over_a_per_commit_bound_is_never_sent_and_takes_the_refusal(start_server, bound, budget, n, size):
    server = start_server(m0([("p0.fan", fan_state(out=OUT, n=n, size=size)), SINK], channels=[(0, 1)]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Fan], hooks=[traffic], budgets={"p0.fan": budget})
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "failed", what="the refusal transition")
    w.stop()
    joined(t)
    assert state(admin, "gen:0")["reason"] == "budget_exceeded"
    [refusal] = traffic.applied("gen:0")  # the fan-out was never sent; the refusal was
    assert not any(s["op"] == "write" for s in refusal["steps"])
    assert w.health()["counters"]["refusals"] == 1


def test_the_default_byte_bound_refuses_locally_what_the_server_would_refuse(start_server):
    """A commit near the server's 16 MiB bound is refused by the default 8 MiB budget before it is
    built: no ``413``, nothing sent but the refusal transition."""
    server = start_server(m0([("p0.fan", fan_state(out=OUT, n=1, size=9 * 1024 * 1024)), SINK], channels=[(0, 1)]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Fan], hooks=[traffic])
    t = w.start()
    until(lambda: state(admin, "gen:0")["phase"] == "failed", timeout=60, what="refused")
    w.stop()
    joined(t)
    assert 413 not in traffic.statuses and len(traffic.applied("gen:0")) == 1
    assert w.budgets["p0.fan"].bytes == DEFAULT_BUDGET.bytes == 8 * 1024 * 1024


def test_intake_is_bounded_and_the_rest_stays_for_the_next_commit(start_server):
    """``messages=4``: intake takes at most half (two reads) per commit; the twenty arrived
    messages are all read, over ten commits."""
    server = start_server(m0([("p0.reader", {"n": 0, "reason": ""}), SINK],
                             channels=[(1, 0, [], [f"m{k}" for k in range(20)])]))
    admin = server.admin()
    traffic = Traffic()
    w = worker(server, [Reader], hooks=[traffic], budgets={"p0.reader": Budget(messages=4)})
    t = w.start()
    until(lambda: state(admin, "gen:0")["n"] == 20, what="all read")
    w.stop()
    joined(t)
    reads = [sum(s["op"] == "read" for s in c["steps"]) for c in traffic.applied("gen:0") if c["steps"]]
    assert reads and max(reads) <= 2 and sum(reads) == 20, reads


def test_a_committed_state_over_the_byte_bound_is_refused_before_decoding(start_server):
    server = start_server(m0([("p0.fat", fan_state(reason="x" * 4_000))]))
    traffic = Traffic()
    w = worker(server, [Fat], hooks=[traffic], max_error_retry_ms=150, budgets={"p0.fat": Budget(bytes=2_000)})
    t = w.start()
    until(lambda: w.health()["stuck"], what="stuck")
    w.stop()
    joined(t)
    [s] = w.health()["stuck"]
    assert (s["executor"], s["code"]) == ("gen:0", "budget_exceeded")
    assert traffic.applied("gen:0") == []


# ---- declarations ------------------------------------------------------------------------------------


def test_budget_declarations_are_checked():
    with pytest.raises(ValueError, match="above activation_messages"):
        class Bad(Program[Count]):
            type = "p0.bad"
            budget = Budget(messages=10, activation_messages=5)
    with pytest.raises(ValueError, match="server's bound"):
        Budget(bytes=16 * 1024 * 1024).check()
    with pytest.raises(ValueError, match="positive integer"):
        Budget(commits=0).check()
    with pytest.raises(ValueError, match="positive integer"):
        Worker("http://127.0.0.1:1", [Forever], budget=Budget(steps=-1))

    class Modest(Program[Count]):
        type = "p0.modest"
        failure_contract = "never fails"
        budget = Budget(commits=10, quantum_ms=5_000)

    # the program's declaration over the defaults; the Worker's ceiling lowers it; an operator's
    # per-type override wins over both
    w = Worker("http://127.0.0.1:1", [Modest, Forever], isolation="thread", budget=Budget(commits=4, stall_ms=9_000),
               budgets={"p0.forever": Budget(commits=100)})
    assert (w.budgets["p0.modest"].commits, w.budgets["p0.modest"].quantum_ms) == (4, 5_000)
    assert w.budgets["p0.modest"].stall_ms == 9_000
    assert w.budgets["p0.forever"].commits == 100
    assert effective(None, None, None) == DEFAULT_BUDGET
    assert (DEFAULT_BUDGET.steps, DEFAULT_BUDGET.messages, DEFAULT_BUDGET.bytes, DEFAULT_BUDGET.commits,
            DEFAULT_BUDGET.activation_messages, DEFAULT_BUDGET.activation_bytes, DEFAULT_BUDGET.quantum_ms,
            DEFAULT_BUDGET.stall_ms, DEFAULT_BUDGET.stop_grace_ms, DEFAULT_BUDGET.kill_grace_ms) == (
        10_000, 1_000, 8 << 20, 64, 10_000, 64 << 20, 60_000, 600_000, 30_000, 5_000)


def test_stall_ms_and_its_deprecated_alias():
    w = Worker("http://127.0.0.1:1", [Forever], isolation="thread", stall_ms=700)
    assert w.budgets["p0.forever"].stall_ms == 700 == w.stall_ms
    with pytest.warns(DeprecationWarning, match="activation_limit_ms"):
        w = Worker("http://127.0.0.1:1", [Forever], isolation="thread", activation_limit_ms=800)
    assert w.budgets["p0.forever"].stall_ms == 800 == w.activation_limit_ms
    with pytest.warns(DeprecationWarning):
        w = Worker("http://127.0.0.1:1", [Forever], isolation="thread", activation_limit_ms=None)
    assert w.budgets["p0.forever"].stall_ms is None, "None: no stall bound, as before"
    with pytest.raises(ValueError, match="not also"):
        Worker("http://127.0.0.1:1", [Forever], stall_ms=1, activation_limit_ms=1)
