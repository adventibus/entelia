"""A concurrent workload through the real server (verification.md §6, audit A9): Workers and an
administrator run at once, with no coordination, every transition the Engine has. The Workers do
named and offered acquires with and without leases, then commits computed from the view (empty,
computation only, or reading every incoming message and writing on every owned endpoint). Some
commits are deliberately stale. They also heartbeat, outlive leases, release, and abandon short-leased
rights.
The administrator revokes, and restores to recent prefixes.

Nothing is checked here beyond what each caller can know. The whole history is checked by the
recorder's check (verification.md §8b): an order of the operations that respects real time and
under which the oracle gives every recorded answer, the final snapshot included, must exist."""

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
    a new message written on every owned endpoint."""
    kind = rng.randrange(3)
    if kind == 0:
        return []
    data = Payload.of(f"d {tag}")
    if kind == 1:
        return [Comp(data)]
    steps = [Read(p, Payload.zero, incoming) for p, incoming in right.view.endpoints.items() if incoming]
    steps.append(Comp(data))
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

    for i in range(ITERATIONS):
        lease_ms = rng.choice([None, SHORT_LEASE_MS, 60_000])
        executor = f"gen:{rng.randrange(EXECUTORS)}" if rng.random() < 0.4 else None
        try:
            right = engine.acquire(name, executor=executor, lease_ms=lease_ms)
        except (errors.RightHeld, errors.NotExecutable) as e:
            count(type(e).__name__)
            continue
        if right is None:
            count("nothing offered")
            time.sleep(0.01)
            continue
        count("acquired")
        outlive = lease_ms == SHORT_LEASE_MS and rng.random() < 0.5
        for k in range(rng.randint(1, 3)):
            if outlive and k == 0:
                time.sleep(SHORT_LEASE_MS / 1000 + 0.1)  # past the lease: its expiry races the commit
                count("outlived")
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


def administrator(server, seed: int, done: threading.Event, seen: Counter, lock: threading.Lock) -> None:
    rng = random.Random(seed)
    admin = server.admin()
    actions = 0
    while not done.is_set():
        time.sleep(rng.uniform(0.1, 0.3))
        actions += 1
        if actions % 6 == 0 and actions <= 24:
            length = admin.journal(limit=1)["journal_length"]
            admin.restore(rng.randint(max(0, length - 3), length))
            with lock:
                seen["restore"] += 1
        else:
            admin.revoke(f"gen:{rng.randrange(EXECUTORS)}")
            with lock:
                seen["revoke"] += 1


@pytest.mark.parametrize("seed", [1, 2, 3])
def test_a_concurrent_workload_has_an_admissible_linearization(start_server, seed):
    server = start_server(ring(EXECUTORS), {"lease.reaper_interval_ms": 50, "lease.allow_unleased": True})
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
        t.join()
    done.set()
    admin.join()
    print(f"seed {seed}: {dict(sorted(seen.items()))}")
    assert not failures, failures
    # The history is checked when the server is torn down; here, that it exercised the races.
    assert seen["committed"] >= 50 and seen["restore"] >= 1 and seen["revoke"] >= 5, seen
    assert seen["outlived"] >= 1 and seen["stale"] >= 1 and seen["RightHeld"] >= 1, seen
