"""Scenario 11 of core-realization.md §5: Worker independence. The system of scenario 7 runs while
Workers are killed, restarted and added at random (a seeded schedule), Root's Worker among those
killed holding Root's right, rights revoked, and API-only Workers (``api_leaf.py``) running the
Leaf witness beside the SDK Workers, on the same leaf executors."""

from __future__ import annotations

import json
from collections import Counter
import random
import threading
import time

from entelia import codec
from entelia.wire import Comp, Payload, Spawn, Write

import witnesses as w
from api_leaf import ApiLeafWorker
from core_checks import decoded
from harness import ROOT, bootstrap, until
from test_sessions import ROOT_KINDS, build, check_7_8
from tests.interop_worker import InteropWorker
from tests.test_interop import observer

LEASE_MS = 2000


def committed_states(s, x: str) -> list:
    """Every state ``x`` has had in the retained history: its initial state, then each commit's."""
    h = s.history(at_quiet=False)
    if x in h.created:
        index, pos = h.created[x]
        initial = codec.decode_typed(h.at(index).steps[pos - 1].init)
    else:  # in M0
        (e,) = [e for e in s.server.m0["executors"] if f"gen:{e['id']}" == x]
        initial = codec.decode_typed(Payload.from_json(e["data"]))
    return [initial] + [c.state_after for c in h.of(x)]


class Chaos:
    """Kills, restarts and adds Workers, and revokes rights, until stopped. Each kill is followed
    by P (iv) for the executors the killed Worker held."""

    def __init__(self, s, seed: int) -> None:
        self.s, self.rng = s, random.Random(seed)
        self.apis: list[ApiLeafWorker] = []
        self.names: set[str] = set(s.workers)
        self.done = threading.Event()
        self.scripted = threading.Event()  # every scripted failure has happened
        self.switched = threading.Event()  # the API-only Workers have run leaves and were killed
        self.events: list[tuple] = []
        self.failures: list[str] = []
        self.thread = threading.Thread(target=self.run, daemon=True)

    def api(self, name: str, *, abandon: bool = False, on_abandon=None) -> ApiLeafWorker:
        a = ApiLeafWorker(self.s.server.url, self.s.server.token("worker.token"), name,
                          observe=observer(self.s.server), lease_ms=LEASE_MS)
        a.abandon, a.on_abandon, a.on_commit = abandon, on_abandon, self.committed
        self.apis.append(a)
        self.names.add(name)
        a.serve(self.leaves)
        return a

    def committed(self, worker: ApiLeafWorker, x: str) -> None:
        """After an API-only Worker's leaf commit, once the two set to die holding a right have
        died so: every API-only Worker is killed, and the leaves' later activations go to SDK
        Workers (each requester calls its leaf twice, the second call after the first answer)."""
        if not self.switched.is_set() and all(a.abandoned for a in self.apis if a.worker_id in ("api-0", "api-1")):
            self.switched.set()
            for a in self.apis:
                a.kill()
            self.events.append(("api-kill-all", worker.worker_id, x))

    def api_done(self) -> bool:
        return self.switched.is_set()

    def leaves(self) -> list[str]:
        """The executable leaves, for the API-only Workers."""
        leaves = self.s.of_type(w.LEAF)
        return [e["executor"] for e in self.s.admin.executable() if e["executor"] in leaves]

    def add(self) -> str:
        # until the API-only Workers have run leaves, the SDK Workers added host every type but the
        # Leaf (and release leaves at once); then every type
        name = self.s.start_worker(LEASE_MS, leaf=self.api_done())
        self.names.add(name)
        self.events.append(("add", name))
        return name

    def crash(self, name: str) -> None:
        self.s.crash_worker(name)
        held = [r["executor"] for r in self.s.admin.rights(worker=name)]
        self.events.append(("crash", name, held))
        # P (iv): after the kill, each executor it held shows a committed state of its program
        for x in held:
            state = self.s.states()[x]
            if state not in committed_states(self.s, x):
                self.failures.append(f"{x} after the kill of {name}: {state!r} is not a committed state")

    def crash_root_holder(self, timeout: float = 5.0) -> bool:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline and not self.done.is_set():
            holders = [r["worker"] for r in self.s.admin.rights() if r["executor"] == ROOT]
            if holders and holders[0] in self.s.workers:
                name = holders[0]
                self.crash(name)
                if ROOT in self.events[-1][2]:  # it died holding Root's right
                    self.events.append(("root", name))
                    return True
            time.sleep(0.005)
        return False

    def run(self) -> None:
        script = ["root", "add", "api", "solo", "crash", "api", "revoke", "leaf", "add"]
        try:
            while not self.done.is_set():
                if not script:
                    self.scripted.set()
                action = script.pop(0) if script else self.rng.choice(["crash", "add", "api", "revoke", "root"])
                if action == "root":
                    self.crash_root_holder()
                    self.add()
                elif action == "leaf":  # once the API-only Workers have run leaves: SDK Workers too
                    until(lambda: self.api_done() or self.done.is_set(), 60, "the API-only Workers on leaves")
                    for name in sorted(self.s.workers):
                        self.add()
                        self.crash(name)
                    self.events.append(("leaf",))
                elif action == "add" and len(self.s.workers) < 4:
                    self.add()
                elif action == "crash" and len(self.s.workers) > 1:
                    self.crash(self.rng.choice(sorted(self.s.workers)))
                elif action == "solo":  # no SDK Worker for a while
                    for name in sorted(self.s.workers):
                        self.crash(name)
                    self.events.append(("solo",))
                    self.done.wait(1.5)
                    self.add()
                    self.add()
                elif action == "api" and not self.switched.is_set():
                    live = [a for a in self.apis if not a.dead.is_set() and not a.abandon]
                    if live:
                        victim = self.rng.choice(live)
                        victim.kill()
                        self.events.append(("api-kill", victim.worker_id))
                    self.api(f"api-{len(self.apis)}")
                elif action == "revoke":  # an operator revokes a right an SDK Worker holds
                    deadline = time.monotonic() + 3
                    while time.monotonic() < deadline and not self.done.is_set():
                        held = [r for r in self.s.admin.rights() if r["worker"] in self.s.workers]
                        if held:
                            r = self.rng.choice(held)
                            self.s.admin.revoke(r["executor"])
                            self.events.append(("revoke", r["executor"], r["worker"]))
                            break
                        time.sleep(0.005)
                if not self.s.workers:
                    self.add()
                self.done.wait(self.rng.uniform(0.1, 0.5))
        except Exception as e:  # noqa: BLE001 — reported by the test
            self.failures.append(f"chaos: {e!r}")

    def stop(self) -> None:
        self.scripted.wait(60)
        self.done.set()
        self.thread.join(30)
        for a in self.apis:
            a.kill()


def test_11_worker_independence(system):
    s = system(bootstrap(ROOT_KINDS), workers=0)
    chaos = Chaos(s, seed=11)
    for _ in range(3):
        chaos.add()
    revoked = {}

    def revoke_now(worker: ApiLeafWorker, body: dict) -> None:
        # it died holding the right: an operator revokes it before its lease expires
        assert body["executor"] in [r["executor"] for r in s.admin.rights(worker=worker.worker_id)]
        s.admin.revoke(body["executor"])
        revoked["body"] = body

    expiring = chaos.api("api-0", abandon=True)
    revoking = chaos.api("api-1", abandon=True, on_abandon=revoke_now)
    chaos.thread.start()
    try:
        build(s, scale=3)
    finally:
        chaos.stop()
        print("failures:", chaos.events, chaos.failures, [(a.worker_id, a.error, len(a.commits)) for a in chaos.apis])
    assert not chaos.failures, chaos.failures
    assert not [a.error for a in chaos.apis if a.error], [a.error for a in chaos.apis]
    if not s.workers:
        chaos.add()
    until(lambda: s.quiet(), 60, "quiet after the failures")

    # The failures happened: Root's Worker killed holding Root's right and replaced, Workers
    # killed, added and left with no SDK Worker, API-only Workers killed and added, rights revoked.
    kinds = {"api-kill" if e[0] == "api-kill-all" else e[0] for e in chaos.events}
    assert {"root", "crash", "add", "solo", "api-kill", "revoke", "leaf"} <= kinds, chaos.events
    assert len(chaos.apis) > 2, "an API-only Worker added"

    # (iii) A killed Worker's execution leaves no record: the commit it had computed is refused
    # under the right it held, once revoked by the operator or expired; the Engine applies nothing
    # (409: no record), and the oracle replays every transition at the end of the test.
    assert expiring.abandoned and revoked.get("body") == revoking.abandoned
    raw = InteropWorker(s.server.url, s.server.token("worker.token"), "late", observe=observer(s.server))
    until(lambda: not s.admin.rights(worker="api-0"), 10, "the abandoned right expires")
    for body in (expiring.abandoned, revoking.abandoned):
        status, answer = raw.call("POST", "/v1/engine/commit", body)
        assert (status, answer["error"]) == (409, "stale_right"), (status, answer)

    h = s.history()
    # (i) every structural assertion of scenario 7 (and 8) holds after the failures
    check_7_8(s, h)

    # The API-only Workers ran leaves, alternating with SDK Workers on the same leaf executors.
    api_records = {(x, r) for a in chaos.apis for x, r in a.commits}
    leaves = set(s.of_type(w.LEAF))
    assert {x for x, _ in api_records} & leaves
    shared = [x for x in leaves if {c.index for c in h.of(x)} - {r for y, r in api_records if y == x}
              and any(y == x for y, _ in api_records)]
    assert shared, "a leaf committed both by an API-only and by an SDK Worker"

    # (ii) No Worker identity appears in logical or program state: not in the journal (records and
    # every value they carry), the program states, or the channels.
    names = chaos.names | {"late"}
    values = []
    for c in h.commits:
        for st in c.steps:
            if isinstance(st, (Comp, Write, Spawn)):
                values += decoded(st.data if isinstance(st, Comp) else st.value if isinstance(st, Write) else st.init)
    text = json.dumps([s.records(), s.admin.channels(), values, list(s.states().values())], default=str)
    assert not [n for n in names if n in text]

    # (iv) each executor's state is its last committed state; every external input submitted to u
    # is committed, taken by a commit of u (an input a killed Worker had read but not committed
    # stayed pending and a later commit took it in; no restore, so none is rolled back).
    assert s.states() == {x: st for x, st in h.states.items() if st is not None}
    # u's reports are among its committed reads (some may be lost with a right, K4: not repeated)
    answers, reports = Counter(map(codec.encode, s.answers())), Counter(map(codec.encode, s.reported()))
    assert not reports - answers
    for i in s.submitted:
        status = s.user.status("user", i)
        assert status["status"] == "committed" and h.at(status["record"]).actor == "gen:0", status
