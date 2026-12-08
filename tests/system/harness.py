"""Driving and observing the system from outside (core-realization.md §2): External API inputs,
admin operations, Worker processes started and killed; program state decoded on the test side."""

from __future__ import annotations

import signal
import subprocess
import sys
import textwrap
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from entelia import codec
from entelia.wire import Endpoint, Payload, Read, Step, step_from_json

import witnesses as w

HERE = Path(__file__).resolve().parent
SDK = HERE.parents[1] / "sdk" / "python"
WORKER = textwrap.dedent(f"""\
    import logging, os, sys, threading, time
    from pathlib import Path
    sys.path[:0] = [{str(HERE)!r}, {str(SDK)!r}]
    import httpx
    from entelia.client import EngineClient
    from entelia.worker import Backoff, Worker
    from tests.conftest import Transcript
    import witnesses
    url, token, transcript, name, lease_ms, types = sys.argv[1:7]
    programs = [p for p in witnesses.PROGRAMS if types == "all" or p.type != witnesses.LEAF]
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s %(message)s")

    # The test's kill (System.crash_worker): the process exits at once, releasing nothing, but at a
    # request boundary, so that every commit the server applied is in the oracle's transcript.
    gate, busy, dying = threading.Condition(), [0], [False]

    def done(_response=None):
        with gate:
            busy[0] -= 1
            gate.notify_all()

    class Gate(httpx.HTTPTransport):
        def handle_request(self, request):
            with gate:
                while dying[0]:
                    gate.wait()
                busy[0] += 1
            try:
                return super().handle_request(request)
            except BaseException:
                done()
                raise

    def watch(path=Path(transcript).parent / "die" / name):
        while not path.exists():
            time.sleep(0.01)
        with gate:
            dying[0] = True
            while busy[0]:
                gate.wait()
            os._exit(137)

    threading.Thread(target=watch, daemon=True).start()
    client = EngineClient(url, token, hooks=[Transcript(Path(transcript)), done], transport=Gate())
    Worker(url, programs, client=client, worker_id=name, lease_ms=int(lease_ms), wait_ms=500,
           backoff=Backoff(0.02, 0.2), error_retry_ms=100, idle_retry_ms=200, unknown_type_retry_ms=200,
           max_activations=4).run()
    """)


def until(condition, timeout: float = 60.0, what: str = "") -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.05)


@dataclass
class System:
    server: Any
    dir: Path
    workers: dict[str, subprocess.Popen] = field(default_factory=dict)
    count: int = 0
    logs: list = field(default_factory=list)
    submitted: list = field(default_factory=list)  # the external inputs to u

    def __post_init__(self) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        (self.dir / "worker.py").write_text(WORKER)
        self.admin = self.server.admin()
        self.user = self.server.external("user")

    # ---- Workers ----------------------------------------------------------------------------------

    def start_worker(self, lease_ms: int = 2000, *, leaf: bool = True) -> str:
        """A Worker process running every witness, or every witness but the Leaf (``leaf=False``:
        it releases leaf executors at once)."""
        name = f"worker-{self.count}"
        self.count += 1
        log = open(self.dir / f"{name}.log", "ab")  # noqa: SIM115 — closed at shutdown
        self.logs.append(log)
        self.workers[name] = subprocess.Popen(
            [sys.executable, str(self.dir / "worker.py"), self.server.url, self.server.token("worker.token"),
             str(self.server.transcript.path), name, str(lease_ms), "all" if leaf else "no-leaf"],
            stdout=log, stderr=log)
        return name

    def kill_worker(self, name: str) -> None:
        p = self.workers.pop(name)
        p.send_signal(signal.SIGKILL)
        p.wait()

    def crash_worker(self, name: str) -> None:
        """Kills a Worker between two of its requests (it exits releasing nothing; its rights end by
        expiry): a SIGKILL during a request could lose an applied commit from the transcript."""
        die = self.server.transcript.path.parent / "die"
        die.mkdir(exist_ok=True)
        (die / name).touch()
        p = self.workers.pop(name)
        p.wait(20)
        assert p.returncode == 137, (name, p.returncode)

    def stop_workers(self) -> None:
        """Stops every Worker gracefully (SIGTERM) and waits for it."""
        for name, p in list(self.workers.items()):
            p.send_signal(signal.SIGTERM)
        for name, p in list(self.workers.items()):
            p.wait(20)
            del self.workers[name]

    def shutdown(self) -> list[str]:
        """Stops every Worker (SIGTERM: a graceful stop), and reports program failures they logged."""
        problems = []
        for name, p in list(self.workers.items()):
            p.send_signal(signal.SIGTERM)
        for name, p in list(self.workers.items()):
            try:
                p.wait(20)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
                problems.append(f"{name} did not stop")
        self.workers.clear()
        for f in self.logs:
            f.close()
        for log in sorted(self.dir.glob("worker-*.log")):
            for line in log.read_text(errors="replace").splitlines():
                if " WARNING " in line or " ERROR " in line:
                    problems.append(f"{log.stem}: {line}")
        return problems

    # ---- driving ----------------------------------------------------------------------------------

    def submit(self, *items: list) -> int:
        """External input to ``u``: a list of items ``["send", r]`` / ``["regVia", n, ref]``."""
        id = self.user.submit("user", codec.encode(list(items)))
        self.submitted.append(id)
        return id

    def answers(self) -> list[Any]:
        """What ``u`` read, in journal order: the messages of its committed reads (admin
        inspection). ``u`` also reports them as External API outputs (C11.1), but an output is
        posted after its commit and is lost when the right ends in between (K4): its reads leave
        its state unchanged, so no later activation can post it again."""
        from core_checks import decoded
        return [v for r in self.records() if r["actor"] == "gen:0"
                for st in self.steps(r) if isinstance(st, Read) for v in decoded(st.value)]

    def reported(self) -> list[Any]:
        """What ``u`` reported as External API outputs, in output order."""
        return [codec.decode(o["output"]) for o in self.user.outputs("user")]

    def answer_to(self, request: list) -> Any:
        found = [a for a in self.answers() if a[0] in ("ok", "refused") and a[1] == request]
        return found[-1] if found else None

    def await_answers(self, *requests: list, timeout: float = 60.0) -> list[Any]:
        until(lambda: all(self.answer_to(r) is not None for r in requests), timeout,
              f"answers to {requests}")
        return [self.answer_to(r) for r in requests]

    # ---- observing --------------------------------------------------------------------------------

    def states(self) -> dict[str, tuple[str, Any]]:
        return {e["executor"]: codec.decode_typed(Payload.from_json(e["data"])) for e in self.admin.executors()}

    def of_type(self, t: str) -> dict[str, Any]:
        return {x: s for x, (ty, s) in self.states().items() if ty == t}

    def owners(self) -> dict[Endpoint, str]:
        """Who owns each endpoint now (inspection)."""
        out = {}
        for c in self.admin.channels():
            chan = Endpoint.from_json({"chan": c["name"], "sign": "+"}).chan
            out[Endpoint(chan, "+")] = c["plus"]["owner"]
            out[Endpoint(chan, "-")] = c["minus"]["owner"]
        return out

    def owner(self, r: Any) -> str | None:
        return self.owners().get(w.ep(r) if not isinstance(r, Endpoint) else r)

    def owned_by(self, x: str) -> set[Endpoint]:
        return {e for e, o in self.owners().items() if o == x}

    def records(self) -> list[dict]:
        out, start = [], 1
        while True:
            page = self.admin.journal(from_=start, limit=1000)["records"]
            out += page
            if len(page) < 1000:
                return out
            start = page[-1]["index"] + 1

    @staticmethod
    def steps(record: dict) -> list[Step]:
        return [step_from_json(s) for s in record["steps"]]

    def quiet(self, exposed: tuple[str, ...] = ()) -> bool:
        """``_quiet`` twice in a row (its reads are not one snapshot)."""
        return self._quiet(exposed) and self._quiet(exposed)

    def _quiet(self, exposed: tuple[str, ...] = ()) -> bool:
        """Nothing executable but ``u`` (and the ``exposed`` executors, which an exposure keeps
        executable), no right held on the others, and ``u`` has no item left."""
        never = {x for x, (_, st) in self.states().items() if isinstance(st, dict) and st.get("rests") is False}
        users = {**self.of_type(w.USER), **{x: None for x in (*exposed, *never)}}
        held = [r for r in self.admin.rights() if r["executor"] not in users]  # rights before executable
        return (not held and all(not s["items"] for s in self.of_type(w.USER).values())
                and {e["executor"] for e in self.admin.executable()} <= set(users))

    def history(self, *, at_quiet: bool = True):
        """The retained history with its ownership replay; at a quiet point, the replay's owners
        must be exactly the Engine's (inspection), which anchors every check made on it."""
        from core_checks import History
        h = History(self.server.m0, self.records())
        if at_quiet:
            assert h.owners == self.owners(), "the ownership replay disagrees with the Engine"
        return h

    def plan_done(self, x: str) -> bool:
        s = self.states().get(x)
        return s is not None and not s[1]["plan"] and s[1]["wait"] is None


ROOT = "gen:1"


def bootstrap(root_kinds: dict) -> dict:
    """C7's ``M0 = {u, r}``: ``e₀ = init(0)``, ``o(e₀⁺) = u``, ``o(e₀⁻) = r``, empty payloads; the
    External API exposes ``u`` as ``user``. Root is ``Registry[Allow_r, Prov_r, {e₀⁻}]`` with
    ``Self``: create, register and unregister only through ``e₀⁻``."""
    from tests.standard_programs import m0

    root = w.Registry.initial(env=["self"], admin=[w.ref(w.E0_MINUS)], res=[w.ref(w.E0_MINUS)], kinds=root_kinds)
    return m0([(w.USER, w.User().initial()), (w.REGISTRY, root)], channels=[(0, 1)], exposure={"user": 0})


def kind(t: str, init: dict, env: str | None, **more) -> dict:
    return {"type": t, "init": init, "env": env, **more}
