"""Scenario 12 of core-realization.md §5: system-wide recovery. A Worker killed, then the server
killed, at each of four points (a registration, a provisioning commit after acquire and before
commit, between handover and delivery, between delivery and acceptance); restores to the prefix
before a reconfiguration, before a child's creation, between delivery and acceptance, and before a
lookup answer (Run B); a late commit of a pre-restore right. Then the same failures at arbitrary
points: Workers and the server killed at moments a seeded schedule picks, requests in flight
included, and a restore while Workers run.

P: nothing of a commit that was not sent (or not yet sent) is visible: no partial registration,
spawn or grant (that a commit is applied whole even when the server is killed inside it is the
Store's SQ-1); after a failure or a restore the Engine's state is exactly the replay of its
retained journal (the program states and every endpoint's owner); a commit held across a server
restart is applied under the right issued before it; the late commit is refused (``stale_right``)
and nothing of it applied. The restores before a reconfiguration and before a lookup answer
(Run B) are realized at Root, the registry the lookups and registrations go to."""

from __future__ import annotations

import random
import signal
import time
from collections import Counter

import pytest

from entelia import errors
from entelia.wire import Comp, Endpoint, Payload

import witnesses as w
from core_checks import (acceptance_clause, child_typed, decoded, deliveries, delivered_to, lookup_connects,
                         persistent_access, provisioning, registry_invariants)
from harness import ROOT, bootstrap, kind, until
from tests.interop_worker import InteropWorker
from tests.test_interop import observer

LEAF_KIND = kind(w.LEAF, w.Leaf.initial(), "E3")
REQUESTER = [["ask", "env", ["lookup", "prov"], "p"], ["ask", "p", ["prov", "leaf"], "g"],
             ["deliver", "g", "inherit", "env"], ["call", "g", "hi"]]
ROOT_KINDS = {
    "provider": kind(w.PROVIDER, w.Provider.initial(kinds={"leaf": LEAF_KIND}), "E1"),
    "leaf": kind(w.LEAF, w.Leaf.initial(), "E1"),
    "requester": kind(w.REQUESTER, w.Requester.initial(plan=REQUESTER), "E1"),
}


# ---- observing ----------------------------------------------------------------------------------


def replayed(s):
    """P: the Engine's state is exactly the replay of its retained journal — every endpoint's
    owner and every executor's state (nothing partial, nothing lost)."""
    h = s.history(at_quiet=False)
    assert h.owners == s.owners(), "the owners are not the journal's replay"
    assert s.states() == {x: st for x, st in h.states.items() if st is not None}, "the states are not the replay"
    return h


def incoming(s, ep: Endpoint) -> list:
    """The messages waiting for the owner of ``ep``: ``h(ē)``, written through the other end."""
    for c in s.admin.channels():
        if Endpoint.from_json({"chan": c["name"], "sign": "+"}).chan == ep.chan:
            return decoded(Payload.from_json(c["minus" if ep.sign == "+" else "plus"]["h"]))
    return []


def ops(body: dict) -> list[str]:
    return [st["op"] for st in body["steps"]]


def late_commit(s, body: dict) -> None:
    """The commit a dead Worker computed, sent under its right once the right has ended: refused
    with ``stale_right``, nothing applied."""
    until(lambda: not s.admin.rights(worker=body["worker"]), 20, "the dead Worker's right ends")
    before = len(s.records())
    raw = InteropWorker(s.server.url, s.server.token("worker.token"), "late", observe=observer(s.server))
    status, answer = raw.call("POST", "/v1/engine/commit", body)
    assert (status, answer["error"]) == (409, "stale_right"), (status, answer)
    assert len(s.records()) == before


def applied(s, body: dict) -> None:
    """The held commit ``(right, n)`` is applied: under the right issued before the restart."""
    raw = InteropWorker(s.server.url, s.server.token("worker.token"), "check", observe=observer(s.server))
    path = f"/v1/engine/commits/{body['right']}/{body['n']}"
    until(lambda: raw.call("GET", path)[1]["status"] == "applied", 30, "the held commit applied")


def entry_owner(s, name: str) -> str:
    return s.owner(w.ep(dict(s.states()[ROOT][1]["D"])[name]).dual)


# ---- failures at the four points -----------------------------------------------------------------


def fail(s, x: str, how: str) -> dict:
    """The failure at ``x``'s next commit, whose body is returned: ``worker`` — its Worker dies
    before sending it; ``server`` — its Worker waits before sending it, and the server is killed
    and started again meanwhile (then the Worker goes on)."""
    if how == "worker":
        return s.triggered(x)
    body = s.triggered(x, "pause")
    s.expected_warnings.append("no connection:")  # any Worker's request during the outage
    s.server.stop(signal.SIGKILL)
    s.server.start()
    replayed(s)
    return body


def resume(s, x: str, how: str, body: dict) -> None:
    if how == "worker":
        late_commit(s, body)
        s.start_worker()
    else:
        s.go(x)
        applied(s, body)


@pytest.mark.parametrize("how", ["worker", "server"])
def test_12_failures_at_registration_provisioning_handover_delivery(system, how):
    s = system(bootstrap(ROOT_KINDS), workers=0)
    if how == "worker":
        s.start_worker()
    else:  # the held right outlives the outage; the paused Worker sends nothing meanwhile
        s.start_worker(lease_ms=30_000)

    # 1. A registration with a spawn (Root's Create).
    s.arm(ROOT, "die" if how == "worker" else "pause")
    s.submit(["send", ["create", "prov", "provider"]])
    body = fail(s, ROOT, how)
    assert "spawn" in ops(body)
    replayed(s)
    assert "prov" not in dict(s.states()[ROOT][1]["D"]) and not s.of_type(w.PROVIDER), "no partial registration"
    resume(s, ROOT, how, body)
    assert s.await_answers(["create", "prov", "provider"])[0][0] == "ok"
    # One request after the other: messages pending on a channel are a multiset, and a commit that
    # reads both may take the lookup first (the canonical order), before svc exists.
    s.submit(["send", ["create", "svc", "leaf"]])
    s.await_answers(["create", "svc", "leaf"])
    s.submit(["send", ["lookup", "svc"]])
    (a,) = s.await_answers(["lookup", "svc"])
    until(s.quiet, 30, "quiet")
    (P,) = s.of_type(w.PROVIDER)

    # 2. A registration by the register path (regVia): u's commit has handed f to Root; Root dies.
    s.arm(ROOT, "die" if how == "worker" else "pause")
    s.submit(["regVia", "alias", a[2][0]])
    body = fail(s, ROOT, how)
    replayed(s)
    assert "alias" not in dict(s.states()[ROOT][1]["D"]), "no partial registration"
    register = [v for v in incoming(s, w.E0_MINUS) if v[:2] == ["register", "alias"]]
    assert register, "the register request is still unread"
    resume(s, ROOT, how, body)
    until(lambda: s.answer_to(register[0]) is not None, 60, "alias registered")
    until(s.quiet, 30, "quiet")
    assert entry_owner(s, "alias") == entry_owner(s, "svc")

    # 3. A provisioning commit (after acquire, before commit); then 4. between handover and
    # delivery (the requester's commit reading g and delivering); then 5. between delivery and
    # acceptance (the child's first commit). Each failure is armed before the work reaches it.
    mode = "die" if how == "worker" else "pause"
    s.arm(P, mode)
    s.submit(["send", ["create", "req", "requester"]])
    body = fail(s, P, how)
    assert "spawn" in ops(body)
    replayed(s)
    assert not s.of_type(w.LEAF).keys() - {entry_owner(s, "svc")}, "no child, no partial spawn"
    (R,) = s.of_type(w.REQUESTER)
    assert s.states()[R][1]["wait"][0] == ["prov", "leaf"]
    s.arm(R, mode)
    resume(s, P, how, body)
    body = fail(s, R, how)
    assert {"read", "dup", "xfer", "write"} <= set(ops(body))
    replayed(s)
    (child,) = s.of_type(w.LEAF).keys() - {entry_owner(s, "svc")}
    st = s.states()[child][1]
    assert st["env"][0] == "pending", "between handover and delivery: pending, without d"
    hh = w.ep(st["env"][1])
    assert s.owner(hh.dual) == R and incoming(s, hh) == [], "g handed over; nothing delivered"
    s.arm(child, mode)
    resume(s, R, how, body)
    body = fail(s, child, how)
    replayed(s)
    st = s.states()[child][1]
    assert st["env"][0] == "pending", "between delivery and acceptance: pending, with d"
    (env_msg,) = [v for v in incoming(s, hh) if v[0] == "env"]
    assert s.owner(env_msg[1]) == child, "d delivered: the child owns it"
    resume(s, child, how, body)
    until(lambda: s.plan_done(R) and s.quiet(), 60, "the requester's plan")

    # After recovery: each step happened once, and the Core checks hold on the whole history.
    h = s.history()
    registry_invariants(h, ROOT)
    assert sorted(dict(s.states()[ROOT][1]["D"])) == ["alias", "prov", "req", "svc"]
    ((c, i),) = [(c, i) for c in h.of(P) for i in c.spawned]
    (rho,) = [via for via, v in c.writes() if v[0] == "ok"]
    provisioning(h, c, child, i, rho, [])
    (dl,) = deliveries(h, R)
    delivered_to(h, dl, ROOT)
    persistent_access(h, child, ROOT, dl.commit.index)
    child_typed(h, child, LEAF_KIND)
    acceptance_clause(h, child)
    assert [v for v in s.states()[R][1]["log"] if v[0] == "re"] == [["re", "hi", 1]]


# ---- restores ------------------------------------------------------------------------------------


def restore(s, prefix: int):
    """Restores with no Worker running, so that the prefix's state is checked before anything is
    executed again; then checks P on it. (``test_12_kills_and_a_restore_at_arbitrary_points``
    restores while Workers run.)"""
    s.stop_workers()
    s.disturb()
    s.admin.restore(prefix)
    assert len(s.records()) == prefix
    return replayed(s)


def test_12_restores_and_a_late_commit(system):
    s = system(bootstrap(ROOT_KINDS), workers=2)
    creates = [["create", "prov", "provider"], ["create", "svc", "leaf"]]
    s.submit(*[["send", r] for r in creates])
    s.await_answers(*creates)
    s.submit(["send", ["create", "req", "requester"]])
    s.await_answers(["create", "req", "requester"])
    (R,) = s.of_type(w.REQUESTER)
    until(lambda: s.plan_done(R) and s.quiet(), 60, "the requester's plan")
    h = s.history()
    (P,) = s.of_type(w.PROVIDER)
    (dl,) = deliveries(h, R)
    child = h.owners[dl.d]

    # Between delivery and acceptance, with a late commit of a right issued before the restore.
    s.stop_workers()
    engine = s.server.engine()
    right = engine.acquire("late", executor="gen:0", lease_ms=30_000)
    h = restore(s, dl.commit.index)
    with pytest.raises(errors.StaleRight):
        engine.commit(right, [Comp(right.view.data)])
    assert len(s.records()) == dl.commit.index, "nothing of the late commit applied"
    st = s.states()[child][1]
    assert st["env"][0] == "pending" and h.owners[dl.d] == child, "the child pending, with d"
    assert ["env", w.ref(dl.d)] in incoming(s, w.ep(st["env"][1]))
    # persistent access holds exactly when its conditions hold in the prefix: env is not yet
    # Endpoint(d), so it is not claimed; after re-execution, it holds
    for _ in range(2):
        s.start_worker()
    until(lambda: s.quiet() and s.states()[child][1]["env"][0] == "endpoint", 60, "accepted again")
    h = s.history()
    persistent_access(h, child, ROOT, dl.commit.index)

    # Before the child's creation: no child and no channel to it.
    (c,) = [c for c in h.of(P) if c.spawned]
    h = restore(s, c.index - 1)
    assert child not in s.states() and child not in set(s.owners().values()), "no child, no channel to it"
    assert s.states()[R][1]["wait"][0] == ["prov", "leaf"]
    assert ["prov", "leaf"] in incoming(s, w.ep(s.states()[R][1]["wait"][1]).dual), "the request unread again"
    for _ in range(2):
        s.start_worker()
    until(lambda: s.plan_done(R) and s.quiet(), 60, "the requester's plan again")
    h = s.history()
    (new_child,) = [x for c in h.of(P) for x in c.spawned.values()]
    assert new_child != child
    (dl,) = deliveries(h, R)
    delivered_to(h, dl, ROOT)
    persistent_access(h, new_child, ROOT, dl.commit.index)

    # Before a reconfiguration: Root's table as the prefix has it, the request unread again.
    s.submit(["send", ["lookup", "svc"]])
    (a,) = s.await_answers(["lookup", "svc"])
    s.submit(["regVia", "alias", a[2][0]])
    until(lambda: "alias" in dict(s.states()[ROOT][1]["D"]) and s.quiet(), 60, "alias registered")
    h = s.history()
    (reg,) = [c for c in h.of(ROOT) if any(v[0] == "ok" and v[1][:2] == ["register", "alias"] for _, v in c.writes())]
    h = restore(s, reg.index - 1)
    assert "alias" not in dict(s.states()[ROOT][1]["D"]), "the old configuration"
    assert any(v[:2] == ["register", "alias"] for v in incoming(s, w.E0_MINUS))
    persistent_access(h, new_child, ROOT, dl.commit.index)  # the earlier delivery is in the prefix
    s.start_worker()
    until(lambda: "alias" in dict(s.states()[ROOT][1]["D"]) and s.quiet(), 60, "alias registered again")
    registry_invariants(s.history(), ROOT)

    # Run B: restore before a lookup answer; re-executed by another Worker under a new right.
    s.submit(["send", ["lookup", "svc"]])
    until(lambda: len([v for v in s.answers() if v[:2] == ["ok", ["lookup", "svc"]]]) == 2 and s.quiet(), 60, "lookup")
    h = s.history()
    answer = [c for c in h.of(ROOT) for _, v in c.writes() if v[:2] == ["ok", ["lookup", "svc"]]][-1]
    h1 = w.ep([v for _, v in answer.writes() if v[0] == "ok"][0][2][0])
    h = restore(s, answer.index - 1)
    assert ["lookup", "svc"] in incoming(s, w.E0_MINUS), "the lookup unread again"
    assert h1 not in s.owners() and h1.dual not in s.owners(), "the answer's channel h₁ absent"
    persistent_access(h, new_child, ROOT, dl.commit.index)
    s.start_worker()  # a Worker started after the restore: "another Worker", under a new right
    until(lambda: len([v for v in s.answers() if v[:2] == ["ok", ["lookup", "svc"]]]) == 2 and s.quiet(), 60, "again")
    h = s.history()
    again = [c for c in h.of(ROOT) for _, v in c.writes() if v[:2] == ["ok", ["lookup", "svc"]]][-1]
    h2 = w.ep([v for _, v in again.writes() if v[0] == "ok"][0][2][0])
    assert h2.sign == "+"
    assert h2.chan != h1.chan and again.generation > answer.generation
    assert s.owner(h2) == "gen:0" and s.owner(h2.dual) == entry_owner(s, "svc"), "R-5 after re-execution"
    lookup_connects(h, ROOT, again, w.ref(h2), dict(s.states()[ROOT][1]["D"])["svc"])


# ---- failures at arbitrary points ----------------------------------------------------------------

SEED = 20261208


def now_ms() -> float:
    return time.time() * 1000  # the recorder's clock


def in_flight(s, signal_at: float, reaped_at: float, worker: str | None = None) -> list[str]:
    """The requests a kill struck: forwarded by the recorder before the signal, and answered by the
    server only after the victim was gone, or never (``lost``); of one Worker (by the ``worker`` of
    its requests) or of any client. A request still on the wire, not yet logged, is not counted."""
    out = []
    for e in s.server.recorder.entries():
        end, body = e.get("end"), e["send"]["body"] or {}
        if worker is not None and (not isinstance(body, dict) or body.get("worker") != worker):
            continue
        if end is not None and end.get("error") == "not_sent":
            continue
        if e["t"] < signal_at and (end is None or end.get("error") == "lost" or end.get("t", 0) > reaped_at):
            out.append(e["send"]["path"])
    return out


def done_once(s, rounds: int) -> None:
    """Each request created its executor once and each requester's plan ran once: one provider,
    a leaf for ``svc`` and one child per requester, one delivery each."""
    h = s.history()
    registry_invariants(h, ROOT)
    names = sorted(dict(s.states()[ROOT][1]["D"]))
    assert names == sorted(["prov", "svc"] + [f"req{k}" for k in range(rounds)]), names
    assert len(s.of_type(w.PROVIDER)) == 1
    assert len(s.of_type(w.REQUESTER)) == rounds, "one requester per create"
    assert len(s.of_type(w.LEAF)) == rounds + 1, "svc and one child per requester"
    for R in s.of_type(w.REQUESTER):
        assert [v for v in s.states()[R][1]["log"] if v[0] == "re"] == [["re", "hi", 1]]
        (dl,) = deliveries(h, R)
        delivered_to(h, dl, ROOT)


def test_12_kills_and_a_restore_at_arbitrary_points(system):
    """P under failures at no chosen point.

    - Workers killed (``SIGKILL``) and the server killed and started again at moments a seeded
      schedule picks, and a Worker killed 0–3 ms into sending Root's commit (``midway``), until
      every kind of kill has struck with requests in flight and a Worker kill with a commit in
      flight (counted from the recorder's log). A server kill nearly always strikes a Worker's
      long-poll acquire; one striking a commit is counted when it happens, not required: a server
      killed inside a commit is the Store's SQ-1 (verification.md §7).
    - A restore while a request is being worked on: to the record where ``u`` took it, once later
      work has been committed and while the Workers go on.

    Each request's work is done exactly once in the retained history, after each round the
    Engine's state is the replay of its journal, and the recorded history conforms (the fixture's
    check, verification.md §8b)."""
    rng = random.Random(SEED)
    s = system(bootstrap(ROOT_KINDS), workers=3)
    s.submit(["send", ["create", "prov", "provider"]], ["send", ["create", "svc", "leaf"]])
    s.await_answers(["create", "prov", "provider"], ["create", "svc", "leaf"])
    struck: Counter = Counter()  # kills by kind, and those that struck requests in flight
    rounds = 0
    wanted = ("worker in flight", "server in flight", "worker commit in flight")
    while rounds < 2 or not all(struck[k] for k in wanted):
        assert rounds < 20, f"not every kind of kill struck with requests in flight: {struck}"
        name = f"req{rounds}"
        before = set(s.of_type(w.REQUESTER))
        s.arm(ROOT, "midway")  # Root's commit that handles this create
        s.submit(["send", ["create", name, "requester"]])
        body = s.triggered(ROOT, "midway")
        kills = [("worker", body["worker"], body["killed_at"], body["killed_at"])]  # it dies at once
        s.start_worker()
        for _ in range(3):
            time.sleep(rng.uniform(0.05, 0.6))
            signal_at = now_ms()
            if rng.random() < 0.7:
                victim = rng.choice(sorted(s.workers))
                s.kill_worker(victim)
                kills.append(("worker", victim, signal_at, now_ms()))
                s.start_worker()
            else:
                s.disturb()
                s.expected_warnings.append("no connection:")  # a Worker's request during the outage
                s.server.stop(signal.SIGKILL)
                kills.append(("server", None, signal_at, now_ms()))  # reaped by stop
                s.server.start()
        s.await_answers(["create", name, "requester"], timeout=120)
        until(lambda: len(set(s.of_type(w.REQUESTER)) - before) == 1, 60, "the requester created")
        (R,) = set(s.of_type(w.REQUESTER)) - before
        until(lambda: s.plan_done(R) and s.quiet(), 120, f"{name}'s plan")
        replayed(s)
        for kind_, victim, signal_at, reaped_at in kills:
            struck[kind_] += 1
            paths = in_flight(s, signal_at, reaped_at, victim)
            if paths:
                struck[f"{kind_} in flight"] += 1
            if "/v1/engine/commit" in paths:
                struck[f"{kind_} commit in flight"] += 1
        rounds += 1
    print(f"kills: {dict(struck)} over {rounds} rounds")
    done_once(s, rounds)

    # A restore while a request is being worked on, to the record where u took it: the work after
    # it is dropped (rights ended, records gone) and done again, once.
    name = f"req{rounds}"
    id = s.submit(["send", ["create", name, "requester"]])
    until(lambda: s.user.status("user", id)["status"] == "committed", 60, "u took the request")
    taken = s.user.status("user", id)["record"]
    until(lambda: len(s.records()) >= taken + 3, 60, "work on the request committed after it")
    s.disturb()
    generation, length = s.admin.restore(taken)
    assert length == taken, "the journal is the prefix"
    kept = s.user.status("user", id)
    assert (kept["status"], kept["record"]) == ("committed", taken), "u's taking of the request is kept"
    s.await_answers(["create", name, "requester"], timeout=120)
    until(lambda: s.quiet() and all(s.plan_done(R) for R in s.of_type(w.REQUESTER)), 120, "the work again")
    replayed(s)
    assert all(r["generation"] == generation for r in s.records()[taken:]), "the work again, after the restore"
    done_once(s, rounds + 1)
