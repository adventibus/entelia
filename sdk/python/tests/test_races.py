"""Races on one executor (verification.md §6), through the real server: simultaneous acquires,
and a commit racing a revoke, a lease expiry and a restore. Each race is run many times; every
outcome is checked against the journal and the commit's outcome, and the whole history against the
oracle (verification.md §8b), which also judges the order the server chose."""

from __future__ import annotations

import threading
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from entelia import errors
from entelia.wire import Comp

from .conftest import ring
from .test_worker import until

ROUNDS = 25


def rounds(seen: Counter, outcomes: set[str]):
    """At least ``ROUNDS`` rounds, and more until each of the race's ``outcomes`` has been seen;
    no other outcome may occur."""
    k = 0
    while k < ROUNDS or set(seen) != outcomes:
        assert set(seen) <= outcomes, f"an outcome this race cannot have: {dict(seen)}"
        assert k < 8 * ROUNDS, f"not every outcome of the race was seen: {dict(seen)}"
        yield k
        k += 1


def together(*calls):
    """Runs the calls at once (released by one barrier); each result or the exception it raised."""
    barrier = threading.Barrier(len(calls))

    def run(call):
        barrier.wait()
        try:
            return call()
        except errors.EnteliaError as e:
            return e

    with ThreadPoolExecutor(len(calls)) as pool:
        return list(pool.map(run, calls))


def test_simultaneous_named_acquires_issue_one_right(start_server):
    server = start_server(ring(3))
    clients = [server.engine() for _ in range(8)]
    for _ in range(ROUNDS):
        got = together(*[lambda c=c, k=k: c.acquire(f"w{k}", executor="gen:0", lease_ms=60_000) for k, c in enumerate(clients)])
        rights = [g for g in got if not isinstance(g, Exception)]
        assert len(rights) == 1, got
        assert all(isinstance(g, errors.RightHeld) for g in got if g is not rights[0]), got
        clients[0].release(rights[0])


def test_simultaneous_offered_acquires_issue_one_right_per_executor(start_server):
    server = start_server(ring(3))
    clients = [server.engine() for _ in range(8)]
    for _ in range(ROUNDS):
        got = together(*[lambda c=c, k=k: c.acquire(f"w{k}", lease_ms=60_000) for k, c in enumerate(clients)])
        rights = [g for g in got if g is not None]
        assert not [g for g in rights if isinstance(g, Exception)], got
        assert sorted(r.executor for r in rights) == ["gen:0", "gen:1", "gen:2"], got
        for r in rights:
            clients[0].release(r)


def settled(engine, admin, right, result, before: int) -> str:
    """How a commit that raced something ended, as the journal and its outcome agree: ``applied``
    (one record), ``rolled_back`` (applied, then dropped by a restore) or ``refused`` (nothing)."""
    outcome = engine.outcome(right.x, right.n)
    length = admin.journal(limit=1)["journal_length"]
    if isinstance(result, errors.StaleRight):
        assert outcome.status == "not_applied" and outcome.possible is False, outcome
        assert length == before, "nothing of a refused commit is applied"
        return "refused"
    assert not isinstance(result, Exception), result
    assert (outcome.status, outcome.record) in (("applied", result.record), ("rolled_back", result.record)), outcome
    if outcome.status == "applied":
        assert length == result.record == before + 1
    return outcome.status


def test_a_commit_racing_a_revoke_is_applied_whole_or_refused(start_server):
    server = start_server(ring(3))
    engine, admin = server.engine(), server.admin()
    seen = Counter()
    for _ in rounds(seen, {"applied", "refused"}):
        right = engine.acquire("w", executor="gen:0", lease_ms=60_000)
        before = admin.journal(limit=1)["journal_length"]
        result, _ = together(lambda: engine.commit(right, [Comp(right.view.data)]), lambda: admin.revoke("gen:0"))
        seen[settled(engine, admin, right, result, before)] += 1
        assert admin.rights() == [], "the revoke ended the right either way"
    print(f"commit vs revoke: {dict(seen)}")


def test_a_commit_racing_its_lease_expiry_is_applied_whole_or_refused(start_server):
    server = start_server(ring(3), {"lease.reaper_interval_ms": 50})
    engine, admin = server.engine(), server.admin()
    seen = Counter()
    for k in rounds(seen, {"applied", "refused"}):
        sent = time.time()
        right = engine.acquire("w", executor="gen:0", lease_ms=1000)
        before = admin.journal(limit=1)["journal_length"]
        # around the lease's end: from 40 ms before to 40 ms after, over the rounds
        time.sleep(max(0.0, sent + 1.0 - 0.04 + 0.08 * (k % ROUNDS) / ROUNDS - time.time()))
        try:
            result = engine.commit(right, [Comp(right.view.data)])
        except errors.StaleRight as e:
            result = e
        seen[settled(engine, admin, right, result, before)] += 1
        if not isinstance(result, Exception):
            try:
                engine.release(result.right)
            except errors.StaleRight:
                pass  # its lease ended meanwhile: the right has ended either way
        until(lambda: admin.rights() == [], what="the right has ended")
    print(f"commit vs lease expiry: {dict(seen)}")


def test_a_commit_racing_a_restore_is_kept_whole_or_not_at_all(start_server):
    server = start_server(ring(3))
    engine, admin = server.engine(), server.admin()
    seen = Counter()
    generation = -1
    for _ in rounds(seen, {"rolled_back", "refused"}):
        right = engine.acquire("w", executor="gen:0", lease_ms=60_000)
        before = admin.journal(limit=1)["journal_length"]
        result, restored = together(lambda: engine.commit(right, [Comp(right.view.data)]),
                                    lambda: admin.restore(before))
        assert not isinstance(restored, Exception), restored
        assert restored[1] == before and restored[0] > generation, restored  # a new generation
        generation = restored[0]
        how = settled(engine, admin, right, result, before)
        assert how in ("rolled_back", "refused"), "a restore to the prefix keeps nothing after it"
        assert admin.journal(limit=1)["journal_length"] == before
        assert admin.rights() == [], "the restore ended every right"
        seen[how] += 1
    print(f"commit vs restore: {dict(seen)}")
