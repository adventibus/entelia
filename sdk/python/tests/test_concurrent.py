"""A concurrent workload through the real server (verification.md §6, audit A9). Workers and an
administrator run at once with no coordination, using every transition that creates, changes or
ends a right.

The Workers do:
- named and offered acquires, with and without leases;
- commits computed from the view: empty, computation only, or every incoming message read and a
  message written on every owned endpoint;
- deliberately stale commits;
- heartbeats;
- outliving short leases: the next commit must be refused (engine.md §3.2);
- releases, and abandoning short-leased rights.

The administrator revokes, restores to recent prefixes, and forgets below recent points (engine.md
§3.7), so retention moves while rights are held and commits run; a restore below the horizon is
answered ``beyond_retention``. The same workload also runs through three servers over one store
(engine.md §10): the recorder sends requests to them in turn, and the one history is checked. The programs' own steps (spawn, dup,
xfer, close, term) and the External API are not used: the ring's owners never change.

Each caller checks what it can know. The whole history is checked by the recorder's check
(verification.md §8b): some order of the operations must respect real time and be accepted by the
oracle, the final snapshot included."""

from __future__ import annotations

import dataclasses
import random
import threading
import time
from collections import Counter

import pytest

from entelia import errors
from entelia.wire import Comp, Payload, Read, Write

from .conftest import ring

EXECUTORS = 5
WORKERS = 4
ITERATIONS = 40
SHORT_LEASE_MS = 1000


def steps_for(right, rng: random.Random, tag: str):
    """Steps legal under the right's view: empty, a computation, or every incoming message read and
    a new message written on every owned endpoint. Empty commits are rarer: each takes its executor
    out of the executable set until a message reaches it or a restore (E12.3), and too many drain
    the pool."""
    kind = rng.choices([0, 1, 2], weights=[1, 2, 3])[0]
    if kind == 0:
        return []
    data = Payload.of(f"d {tag}")
    if kind == 1:
        return [Comp(data)]
    steps = [Read(p, Payload.zero, incoming) for p, incoming in right.view.endpoints.items() if incoming]
    steps.append(Comp(data))  # the read messages are dropped: the data stays small
    for k, p in enumerate(right.view.endpoints):
        message = Payload.of(f"m {tag} {k}")
        steps.append(Comp(data + message))
        steps.append(Write(p, data, message))
    return steps


def worker(server, name: str, seed: int, seen: Counter, lock: threading.Lock) -> None:
    rng = random.Random(seed)
    engine = server.engine()

    def count(what: str) -> None:
        with lock:
            seen[what] += 1

    # ITERATIONS rounds that got work or a refusal: a round offered nothing (the pool drained for a
    # moment, or the machine is loaded) does not count, so the volume does not depend on timing.
    # A fast run goes on until a restore has happened beside it. The deadline only bounds a run that
    # never gets work; the coverage check then reports it.
    i, deadline = 0, time.monotonic() + 120
    while (i < ITERATIONS or not seen["restore"]) and time.monotonic() < deadline:
        lease_ms = rng.choice([None, SHORT_LEASE_MS, 60_000])
        executor = f"gen:{rng.randrange(EXECUTORS)}" if rng.random() < 0.4 else None
        try:
            right = engine.acquire(name, executor=executor, lease_ms=lease_ms)
        except (errors.RightHeld, errors.NotExecutable) as e:
            count(type(e).__name__)
            i += 1
            continue
        if right is None:
            count("nothing offered")
            time.sleep(0.01)
            continue
        i += 1
        count("acquired")
        outlive = lease_ms == SHORT_LEASE_MS and rng.random() < 0.5
        if outlive:
            time.sleep(SHORT_LEASE_MS / 1000 + 0.1)  # past the lease, with no renewal
            count("outlived")
            try:
                engine.commit(right, [])
                raise AssertionError("a commit after the lease's end was applied")
            except errors.StaleRight:
                count("stale after the lease")
            continue
        for k in range(rng.randint(1, 3)):
            if rng.random() < 0.2:
                if engine.heartbeat(name, [right], lease_ms or 60_000):
                    count("heartbeat: ended")
                    right = None
                    break
            if rng.random() < 0.1:
                try:
                    engine.commit(dataclasses.replace(right, n=right.n + 1), [])
                    raise AssertionError("a commit at the wrong n was applied")
                except errors.StaleRight:
                    count("stale on purpose")
            try:
                right = engine.commit(right, steps_for(right, rng, f"{name} {i} {k}")).right
                count("committed")
            except errors.StaleRight:
                count("stale")
                right = None
                break
        if right is not None:
            if lease_ms != SHORT_LEASE_MS or rng.random() < 0.6:  # an abandoned right waits for its lease or a revoke
                try:
                    engine.release(right)
                    count("released")
                except errors.StaleRight:
                    count("stale release")
            else:
                count("abandoned")


def position(admin) -> tuple[int, int]:
    """``(generation, |J|)``, read from the first kept record: records below the horizon are not
    served."""
    try:
        page = admin.journal(limit=1)
    except errors.BeyondRetention as e:
        page = admin.journal(from_=e.horizon + 1, limit=1)
    return page["generation"], page["journal_length"]


def administrator(server, seed: int, done: threading.Event, seen: Counter, lock: threading.Lock) -> None:
    rng = random.Random(seed)
    admin = server.admin()
    actions = 0
    while not done.is_set():
        time.sleep(rng.uniform(0.1, 0.3))
        actions += 1
        if actions % 6 == 0 and actions <= 24:
            _, length = position(admin)
            try:
                admin.restore(rng.randint(max(0, length - 3), length))
                with lock:
                    seen["restore"] += 1
            except errors.BeyondRetention:
                with lock:
                    seen["restore beyond retention"] += 1
        elif actions % 4 == 0:
            generation, length = position(admin)  # only this thread restores
            admin.forget(max(0, length - rng.randint(2, 8)), generation)
            with lock:
                seen["forget"] += 1
        else:
            admin.revoke(f"gen:{rng.randrange(EXECUTORS)}")
            with lock:
                seen["revoke"] += 1


@pytest.mark.parametrize("seed,engines", [(1, 1), (2, 1), (3, 1), (4, 3), (5, 3)])
def test_a_concurrent_workload_has_an_admissible_linearization(start_server, seed, engines):
    server = start_server(ring(EXECUTORS), {"lease.reaper_interval_ms": 50, "lease.allow_unleased": True},
                          engines=engines)
    seen: Counter = Counter()
    lock = threading.Lock()
    done = threading.Event()
    failures: list[BaseException] = []

    def thread(target, *args) -> threading.Thread:
        def run() -> None:
            try:
                target(*args)
            except BaseException as e:  # reported by the test, not lost in the thread
                failures.append(e)
                done.set()
        return threading.Thread(target=run)

    admin = thread(administrator, server, seed, done, seen, lock)
    workers = [thread(worker, server, f"w{k}", seed * 100 + k, seen, lock) for k in range(WORKERS)]
    admin.start()
    for t in workers:
        t.start()
    for t in workers:
        t.join(timeout=300)
    done.set()
    admin.join(timeout=60)
    assert not any(t.is_alive() for t in [*workers, admin]), "a thread did not finish"
    print(f"seed {seed}, {engines} engines: {dict(sorted(seen.items()))}")
    assert not failures, failures
    # The history is checked when the server is torn down; here, that it exercised the races.
    # Coverage, with wide margins: the lowest counts seen under load were 88 commits, 3 restores
    # and 4 outlived leases.
    assert seen["committed"] >= 50 and seen["restore"] >= 1 and seen["revoke"] >= 5, seen
    assert seen["forget"] >= 1, seen
    assert seen["stale after the lease"] >= 1 and seen["RightHeld"] >= 1, seen
