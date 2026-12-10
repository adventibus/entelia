"""A standard deployment for the tests: server, Workers (processes), gateway (in process)."""

from __future__ import annotations

import base64
import json
import os
import shutil
import signal
import subprocess
import sys
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import httpx
import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PYTHONPATH = os.pathsep.join([str(REPO / "sdk" / "python" / "src"), str(REPO / "programs" / "python" / "src")])

from entelia_std import m0  # noqa: E402
from entelia_std.standard import bootstrap_m0, configure, state_of  # noqa: E402
from entelia_std.gateway import Gateway  # noqa: E402

SECRET = "mcp-secret-0f9e8d7c"
USERS = {"tok-alice": "alice", "tok-bob": "bob", "tok-carol": "carol"}
POLICY = {"allow": {
    "alice": ["createSession", "use:model", "use:workspace", "use:sandbox", "use:mcp", "use:auth", "use:ui",
              "credential:mcp"],
    "bob": ["createSession", "use:model", "use:workspace", "use:ui"],
}}
PLAN = "Plan: ship the standard library\n- protocol\n- sessions\n"


def until(f, timeout: float = 60.0, what: str = "") -> Any:
    deadline = time.monotonic() + timeout
    while True:
        v = f()
        if v:
            return v
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.1)


@dataclass
class Deployment:
    server: Any
    dir: Path
    cfg: Path
    gateway_url: str
    workers: dict[str, subprocess.Popen] = field(default_factory=dict)

    def start_worker(self, name: str) -> None:
        log = open(self.dir / f"{name}.log", "ab")
        self.workers[name] = subprocess.Popen(
            [sys.executable, "-m", "entelia_std", "worker", self.server.url, str(self.server.dir / "worker.token"),
             str(self.cfg), name], env={**os.environ, "PYTHONPATH": PYTHONPATH}, stdout=log, stderr=log)

    def prompted(self, token: str, sid: str) -> dict:
        return until(lambda: (r := self.call("GET", f"/v1/sessions/{sid}/prompts", token)[1])["prompts"] and r,
                     90, "a prompt")

    def kill_worker(self, name: str) -> None:
        p = self.workers.pop(name)
        p.send_signal(signal.SIGKILL)
        p.wait()

    def stop(self) -> list[str]:
        problems = []
        for name, p in list(self.workers.items()):
            p.terminate()
            try:
                p.wait(timeout=20)
            except subprocess.TimeoutExpired:
                p.kill()
        for log in self.dir.glob("w*.log"):
            text = log.read_text(errors="replace")
            if "Traceback" in text or "ProgramError" in text:
                problems.append(f"{log.name}:\n{text[-4000:]}")
        return problems

    def states(self) -> list[tuple[str, Any, Any, bool]]:
        """Every executor's decoded state, read by the test (operator's view, not recorded)."""
        from entelia_std.standard import state_of
        r = httpx.get(f"{self.server.direct_url}/v1/admin/executors", timeout=30,
                      headers={"Authorization": f"Bearer {self.server.token('admin.token')}"})
        out = []
        for e in r.json()["executors"]:
            s = state_of(e["data"])
            out.append((e["executor"], s[0] if s else None, s[1] if s else e["data"], e["executable"]))
        return out

    def history(self) -> list:
        """The states after every prefix of the retained journal (operator's view, not recorded)."""
        from entelia_std import checks
        headers = {"Authorization": f"Bearer {self.server.token('admin.token')}"}

        def get(i: int) -> dict:
            r = httpx.get(f"{self.server.direct_url}/v1/admin/snapshot", params={"prefix": i},
                          headers=headers, timeout=60)
            r.raise_for_status()
            return r.json()

        return checks.history(get, get(0)["journal_length"])

    def contract_violations(self) -> list[str]:
        from entelia_std import checks
        allowed = POLICY["allow"]
        return checks.all_checks(self.history(), lambda p, a: a in allowed.get(p, []))

    # ---- the user's side: the gateway -----------------------------------------------------------

    def call(self, method: str, path: str, token: str, body: dict | None = None) -> tuple[int, dict]:
        r = httpx.request(method, self.gateway_url + path, json=body or {}, timeout=60,
                          headers={"Authorization": f"Bearer {token}"})
        return r.status_code, r.json()

    def session(self, token: str) -> str:
        status, body = self.call("POST", "/v1/sessions", token)
        assert status == 202, body
        sid = body["session"]
        until(lambda: self.call("GET", f"/v1/sessions/{sid}", token)[0] == 200, what="session ready")
        return sid

    def request(self, token: str, sid: str, key: str) -> dict:
        return self.call("GET", f"/v1/sessions/{sid}/requests/{key}", token)[1]

    def done(self, token: str, sid: str, key: str, timeout: float = 90.0) -> dict:
        return until(lambda: (r := self.request(token, sid, key)).get("status") == "done" and r,
                     timeout, f"request {key} done")


@pytest.fixture
def deployment(request, start_server, tmp_path: Path):
    d = tmp_path / "deploy"
    (d / "ws" / "users" / "alice" / "notes").mkdir(parents=True)
    (d / "ws" / "users" / "bob").mkdir(parents=True)
    (d / "ws" / "users" / "alice" / "notes" / "plan.md").write_text(PLAN)
    (d / "assertion.key").write_text("assertion-key-" + os.urandom(8).hex())
    (d / "secrets.json").write_text(json.dumps({"mcp": SECRET}))
    (d / "users.json").write_text(json.dumps(USERS))
    spec = {"workspace_root": str(d / "ws"),
            "mcp_command": [sys.executable, str(HERE / "mcp_server.py"), str(d / "secrets.json")]}
    bootstrap = getattr(request, "param", "static") == "bootstrap"
    initial = bootstrap_m0() if bootstrap else m0(**spec)
    server = start_server(initial, {"server.exposure_token_file": "exposure.token", "lease.reaper_interval_ms": 200})
    cfg = d / "worker.json"
    cfg.write_text(json.dumps({
        "assertion_key_file": str(d / "assertion.key"), "policy": POLICY, "vault_dir": str(d / "vault"),
        "resource_secrets_file": str(d / "secrets.json"), "exposure_token_file": str(server.dir / "exposure.token"),
        "sandbox_log": str(d / "sandbox.log"), "sandbox_hold_file": str(d / "hold"), "lease_ms": 2000,
        "sandbox_runtime": "bwrap" if shutil.which("bwrap") else "local"}))
    gw = Gateway({"engine": server.url, "alias_dir": str(server.dir / "aliases"),
                  "exposure_token_file": str(server.dir / "exposure.token"),
                  "assertion_key_file": str(d / "assertion.key"), "users_file": str(d / "users.json")})
    gw.alias_token("sessions")  # the gateway grants itself the sessions alias
    http = gw.server()
    threading.Thread(target=http.serve_forever, daemon=True).start()
    dep = Deployment(server, d, cfg, f"http://127.0.0.1:{http.server_address[1]}")
    dep.start_worker("w1")
    dep.start_worker("w2")
    if bootstrap:  # the operator builds the standard configuration through Root
        admin = {"Authorization": f"Bearer {gw.alias_token('admin')}"}
        def results():
            return state_of(httpx.get(f"{server.url}/v1/external/admin/data", headers=admin).json()["data"])[1]["results"]

        for stage in configure(**spec):
            for c in stage:
                raw = base64.b64encode(json.dumps(c).encode()).decode()
                httpx.post(f"{server.url}/v1/external/admin/inputs", json={"input": raw},
                           headers=admin).raise_for_status()
            got = until(lambda: all(c["key"] in results() for c in stage) and results(), 60, "configured")
            assert all(got[c["key"]] == {"ok": {}} for c in stage), got
    yield dep
    (d / "states.json").write_text(json.dumps(dep.states(), indent=1, default=str))
    http.shutdown()
    problems = dep.stop()
    problems += [f"contract: {v}" for v in dep.contract_violations()]
    assert not problems, "\n".join(problems)
