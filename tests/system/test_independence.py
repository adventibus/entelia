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

import pytest

from entelia import codec
from entelia.wire import Comp, Payload, Spawn, View, Write

import witnesses as w
from functional import build as commit_of
from api_leaf import ApiLeafWorker
from core_checks import decoded
from harness import ROOT, bootstrap, until
from test_sessions import ROOT_KINDS, build, check_7_8
from tests.interop_worker import InteropWorker, cbor, payload, typed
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


CALLS = 3  # each requester calls its leaf three times, each call after the previous answer


@pytest.mark.parametrize("message", [["noise"], ["echo", "v"]])
def test_the_api_only_leaf_and_the_translation_make_the_same_commit(message):
    """C9.3: ``H₁ … H_k · T · F``, with ``F`` written whether or not a transition is taken. A Leaf
    that reads a message it does nothing with takes no transition: both still end with ``F``."""
    p = {"chan": {"alloc": [7, 0, 1]}, "sign": "+"}
    state = w.Leaf.initial()
    view = {"data": payload(typed(w.LEAF, state)), "endpoints": [{"ep": p, "incoming": payload({cbor(message): 1})}]}
    api = ApiLeafWorker._leaf(None, view, state)  # its own computation; no Engine needed
    assert api is not None
    commit = commit_of(w.Leaf(), View.from_json(view), 0, 0)
    assert [st.to_json() for st in commit.steps] == api[0]
    assert commit.steps[-1].to_json()["op"] == "comp"


class Chaos:
    """Kills, restarts and adds Workers, and revokes rights, until stopped; P (iv) after each
    kill. Alongside, the alternation on one leaf ``L``, phase by phase (``phase``):

    - ``api``: SDK Workers host every type but the Leaf (and release leaves at once); API-only
      Workers run the leaves. The first API-only leaf commit after the two set to die holding a
      right have died picks ``L`` (a leaf with calls left) and kills every API-only Worker, so
      ``L`` waits with no Worker hosting it;
    - ``sdk``: a Worker hosting only the Leaf takes ``L``'s next activation and exits once that
      commit is recorded (an ``after`` trigger), so ``L`` waits again;
    - ``api-again``: a new API-only Worker takes ``L``'s next activation, from the state the SDK
      Worker committed;
    - ``all``: Workers hosting every type are added (the scripted ``leaf`` action)."""

    def __init__(self, s, seed: int) -> None:
        self.s, self.rng = s, random.Random(seed)
        self.apis: list[ApiLeafWorker] = []
        self.names: set[str] = set(s.workers)
        self.done = threading.Event()
        self.scripted = threading.Event()  # every scripted failure has happened
        self.phase, self.L, self.leaf_worker = "api", None, None
        self.events: list[tuple] = []
        self.failures: list[str] = []
        self.thread = threading.Thread(target=self.run, daemon=True)

    # ---- the API-only Workers --

    def api(self, name: str, *, abandon: bool = False, on_abandon=None) -> ApiLeafWorker:
        a = ApiLeafWorker(self.s.server.url, self.s.server.token("worker.token"), name,
                          observe=observer(self.s.server), lease_ms=LEASE_MS)
        a.abandon, a.on_abandon, a.on_commit, a.on_steps = abandon, on_abandon, self.committed, self.compare
        self.apis.append(a)
        self.names.add(name)
        a.serve(self.leaves)
        return a

    def compare(self, view: dict, x: str, steps) -> None:
        """Each API-only computation equals the SDK's translation of the Leaf witness on the same
        view (C9.3): the same steps, the same rest, or nothing to commit."""
        # x and n name only allocated channels and spawns, which a Leaf without a plan never makes
        commit = commit_of(w.Leaf(), View.from_json(view), x, 0)
        expected = {"rest": [], "none": None}.get(commit.kind, [st.to_json() for st in commit.steps])
        if steps != expected:
            self.failures.append(f"the API-only Leaf on {x}: {steps!r} != {expected!r}")

    def committed(self, worker: ApiLeafWorker, x: str, steps: list) -> None:
        if not steps:  # a rest continues nothing (like every trigger, the phases wait for steps)
            return
        if self.phase == "api" and all(a.abandoned for a in self.apis if a.worker_id in ("api-0", "api-1")):
            if self.s.states()[x][1]["served"] <= CALLS - 2:  # L has a call for the SDK, one for API
                self.L, self.phase = x, "to-sdk"
                for a in self.apis:
                    a.kill()
                self.events.append(("api-kill-all", worker.worker_id, x))
        elif self.phase == "api-again" and x == self.L:
            self.phase = "all"
            self.events.append(("api-again", worker.worker_id, x))

    def leaves(self) -> list[str]:
        """The executable leaves, for the API-only Workers."""
        leaves = self.s.of_type(w.LEAF)
        return [e["executor"] for e in self.s.admin.executable() if e["executor"] in leaves]

    def alternate(self) -> None:
        if self.phase == "to-sdk":
            self.s.arm(self.L, "after")
            self.leaf_worker = self.s.start_worker(LEASE_MS, types="leaf")
            self.names.add(self.leaf_worker)
            self.phase = "sdk"
        elif self.phase == "sdk" and self.s.workers[self.leaf_worker].poll() is not None:
            self.s.triggered(self.L, "after")
            self.events.append(("sdk-leaf", self.leaf_worker, self.L))
            self.phase = "api-again"
            self.api(f"api-{len(self.apis)}")

    # ---- the SDK Workers --

    def chaotic(self) -> list[str]:
        return sorted(n for n in self.s.workers if n != self.leaf_worker)

    def add(self) -> str:
        name = self.s.start_worker(LEASE_MS, types="all" if self.phase == "all" else "no-leaf")
        self.names.add(name)
        self.events.append(("add", name))
        return name

    def crash(self, name: str) -> None:
        before = {r["executor"] for r in self.s.admin.rights(worker=name)}
        self.s.crash_worker(name)
        held = before | {r["executor"] for r in self.s.admin.rights(worker=name)}
        self.events.append(("crash", name, sorted(held)))
        self.held_committed(name, held)

    def held_committed(self, name: str, held) -> None:
        """P (iv): after the kill, each executor it held shows a committed state of its program."""
        for x in held:
            state = self.s.states().get(x)
            if state is not None and state not in committed_states(self.s, x):
                self.failures.append(f"{x} after the kill of {name}: {state!r} is not a committed state")

    def crash_root(self) -> None:
        """Root's Worker dies at Root's next commit, holding Root's right; then replaced."""
        self.s.arm(ROOT)
        by, deadline = self.s.server.dir / "die" / f"by@{ROOT}", time.monotonic() + 120
        while not by.exists():  # the alternation goes on meanwhile
            assert time.monotonic() < deadline, "Root committed nothing"
            self.alternate()
            time.sleep(0.02)
        body = self.s.triggered(ROOT)
        assert body["executor"] == ROOT, "it died at Root's commit, holding Root's right"
        held = {ROOT} | {r["executor"] for r in self.s.admin.rights(worker=body["worker"])}
        self.events.append(("root", body["worker"]))
        self.held_committed(body["worker"], held)

    def run(self) -> None:
        script = ["api", "api", "root", "add", "solo", "crash", "revoke", "leaf", "add"]
        try:
            while not self.done.is_set():
                self.alternate()
                if not script:
                    self.scripted.set()
                action = script.pop(0) if script else self.rng.choice(["crash", "add", "api", "revoke"])
                if action == "root":
                    self.crash_root()
                    self.add()
                elif action == "leaf":  # once L has alternated: Workers hosting every type
                    deadline = time.monotonic() + 120
                    while self.phase != "all" and not self.done.is_set():
                        assert time.monotonic() < deadline, f"the alternation on L stopped in {self.phase}"
                        self.alternate()
                        time.sleep(0.05)
                    for name in self.chaotic():
                        self.add()
                        self.crash(name)
                    self.events.append(("leaf",))
                elif action == "add" and len(self.chaotic()) < 4:
                    self.add()
                elif action == "crash" and len(self.chaotic()) > 1:
                    self.crash(self.rng.choice(self.chaotic()))
                elif action == "solo":  # no SDK Worker for a while
                    for name in self.chaotic():
                        self.crash(name)
                    self.events.append(("solo",))
                    self.done.wait(1.5)
                    self.add()
                    self.add()
                elif action == "api" and self.phase == "api":
                    live = [a for a in self.apis if not a.dead.is_set() and not a.abandon]
                    if live:
                        victim = self.rng.choice(live)
                        victim.kill()
                        self.events.append(("api-kill", victim.worker_id))
                    self.api(f"api-{len(self.apis)}")
                elif action == "revoke":  # an operator revokes a right an SDK Worker holds
                    deadline = time.monotonic() + 3
                    while time.monotonic() < deadline and not self.done.is_set():
                        held = [r for r in self.s.admin.rights() if r["worker"] in self.chaotic()]
                        if held:
                            r = self.rng.choice(held)
                            self.s.disturb()
                            self.s.admin.revoke(r["executor"])
                            self.events.append(("revoke", r["executor"], r["worker"]))
                            break
                        time.sleep(0.005)
                    else:  # no SDK Worker held a right meanwhile: the scripted revoke comes again
                        if not self.scripted.is_set():
                            script.append("revoke")
                if not self.chaotic():
                    self.add()
                self.done.wait(self.rng.uniform(0.1, 0.5))
        except Exception as e:  # noqa: BLE001 — reported by the test
            self.failures.append(f"chaos: {e!r}")

    def stop(self) -> None:
        self.scripted.wait(120)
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

    def died(worker: ApiLeafWorker, body: dict) -> None:  # P (iv) right after the kill
        chaos.held_committed(worker.worker_id, [body["executor"]])

    def revoke_now(worker: ApiLeafWorker, body: dict) -> None:
        died(worker, body)
        # it died holding the right: an operator revokes it before its lease expires
        assert body["executor"] in [r["executor"] for r in s.admin.rights(worker=worker.worker_id)]
        s.disturb()
        s.admin.revoke(body["executor"])
        revoked["body"] = body

    expiring = chaos.api("api-0", abandon=True, on_abandon=died)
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
    kinds = {e[0] for e in chaos.events}
    assert {"root", "crash", "add", "solo", "api-kill", "api-kill-all", "sdk-leaf", "api-again", "revoke",
            "leaf"} <= kinds, chaos.events

    # (iii) A killed Worker's execution leaves no record: the commit it had computed is refused
    # under the right it held, once revoked by the operator or expired; the Engine applies nothing
    # (409: no record), and the oracle checks the recorded history at the end of the test.
    assert expiring.abandoned and revoked.get("body") == revoking.abandoned
    raw = InteropWorker(s.server.url, s.server.token("worker.token"), "late", observe=observer(s.server))
    until(lambda: not s.admin.rights(worker="api-0"), 10, "the abandoned right expires")
    before = len(s.records())
    for body in (expiring.abandoned, revoking.abandoned):
        status, answer = raw.call("POST", "/v1/engine/commit", body)
        assert (status, answer["error"]) == (409, "stale_right"), (status, answer)
    assert len(s.records()) == before and not chaos.failures, chaos.failures

    h = s.history()
    # (i) every structural assertion of scenario 7 (and 8) holds after the failures
    check_7_8(s, h)

    # The API-only and SDK Workers alternated on L, each continuing from the state the other
    # committed: API-only, then SDK, then API-only, consecutively among L's commits that change
    # its state. A rest is recorded too (an empty commit records its view) but continues nothing:
    # the SDK Leaf rests when it is offered L before the requester's next call has arrived, and the
    # ``after`` trigger, like every trigger, waits for the commit with steps.
    api_records = {r for a in chaos.apis for _, r in a.commits}
    by = ["api" if c.index in api_records else "sdk" for c in h.of(chaos.L) if c.steps]
    assert "api,sdk,api" in ",".join(by), by
    assert s.states()[chaos.L][1]["served"] == CALLS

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
    # u's reports are among its committed reads (some may be lost with a right, K4: not repeated:
    # the User witness keeps no outbox in its state — a limit of the witness, not of the Engine)
    answers, reports = Counter(map(codec.encode, s.answers())), Counter(map(codec.encode, s.reported()))
    assert not reports - answers
    for i in s.submitted:
        status = s.user.status("user", i)
        assert status["status"] == "committed" and h.at(status["record"]).actor == "gen:0", status
