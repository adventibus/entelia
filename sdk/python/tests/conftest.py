"""A real ``entelia-server`` per test (sdk.md §7), and every response checked against
``api/openapi.yaml`` (verification.md §8): its status documented for the operation, its body valid
under the documented schema."""

from __future__ import annotations

import json
import os
import re
import signal
import socket
import subprocess
import sys
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import httpx
import jsonschema
import pytest
import yaml

from entelia.client import AdminClient, EngineClient, ExternalClient
from entelia.errors import EnteliaError

REPO = Path(__file__).resolve().parents[3]
ORACLE_TIMEOUT_S = 300  # the history check at teardown (a release build): seconds at most for the longest tests


# ---- OpenAPI conformance ---------------------------------------------------------------------------


class OpenApi:
    def __init__(self) -> None:
        self.doc = yaml.safe_load((REPO / "api" / "openapi.yaml").read_text())
        self.routes = [
            (re.compile("^" + re.sub(r"\{[^}]+\}", "[^/]+", template) + "$"), template)
            for template in self.doc["paths"]
        ]
        self.validators: dict[str, jsonschema.Validator] = {}

    def resolve(self, value: Any) -> Any:
        while isinstance(value, dict) and "$ref" in value:
            node: Any = self.doc
            for part in value["$ref"].lstrip("#/").split("/"):
                node = node[part.replace("~1", "/").replace("~0", "~")]
            value = node
        return value

    def check(self, response: httpx.Response) -> None:
        request = response.request
        path = request.url.path
        templates = [t for pattern, t in self.routes if pattern.match(path)]
        assert templates, f"{path} is not in the API document"
        operation = self.doc["paths"][templates[0]].get(request.method.lower())
        assert operation, f"{request.method} {templates[0]} is not in the API document"
        documented = operation["responses"].get(str(response.status_code))
        if documented is None and response.status_code in (401, 413, 503):
            # The document's description: any request may be answered 401, 413 or 503 (an error).
            documented = {"$ref": "#/components/responses/Error"}
        assert documented, f"{request.method} {templates[0]}: status {response.status_code} is not documented ({response.text})"
        if response.is_success and request.content:
            # A request the server accepted is one the document allows.
            body = self.resolve(operation.get("requestBody", {})).get("content", {}).get("application/json", {}).get("schema")
            assert body, f"{request.method} {templates[0]}: a request body where none is documented"
            self.validate(f"{request.method} {templates[0]} request", body, json.loads(request.content))
        documented = self.resolve(documented)
        schema = documented.get("content", {}).get("application/json", {}).get("schema")
        if schema is None:
            assert not response.content, f"{request.method} {templates[0]}: a body where none is documented"
            return
        self.validate(f"{request.method} {templates[0]} {response.status_code}", schema, response.json())

    def validate(self, key: str, schema: Any, value: Any) -> None:
        if key not in self.validators:
            root = {"$schema": "https://json-schema.org/draft/2020-12/schema", "allOf": [schema],
                    "components": self.doc["components"]}
            self.validators[key] = jsonschema.Draft202012Validator(root)
        errors = [f"{e.message} at {list(e.absolute_path)}" for e in self.validators[key].iter_errors(value)]
        assert not errors, f"{key}: {value}\ndoes not match the API document: {errors}"


OPENAPI = OpenApi()
CHECKED: list[int] = [0]
ORACLE_CHECKS: list[dict[str, Any]] = []


NONCONFORMING: list[str] = []  # also failures a Worker thread caught: each test's teardown asserts none


def conforms(response: httpx.Response) -> None:
    try:
        OPENAPI.check(response)
    except AssertionError as e:
        NONCONFORMING.append(str(e))
        raise
    CHECKED[0] += 1


# ---- the recorded history -------------------------------------------------------------------------


class Recorded:
    """The history the recorder (``recorder.py``) logged for one server, read back. Tests use it
    to see what the Workers sent; ``oracle-check`` checks all of it at the end of the test."""

    def __init__(self, path: Path) -> None:
        self.path = path

    def entries(self) -> list[dict[str, Any]]:
        """Requests joined with their answers, in the order they were sent."""
        lines = [json.loads(line) for line in self.path.read_text().splitlines()] if self.path.exists() else []
        sent = {e["id"]: e for e in lines if "send" in e}
        for e in lines:
            if "id" in e and "send" not in e:
                sent[e["id"]]["end"] = e
        return [sent[k] for k in sorted(sent)]

    def events(self) -> list[dict[str, Any]]:
        """Every acquire, commit and restore the server answered with success, in the order they
        were sent: ``{"acquire": …}``, ``{"commit": …}``, ``{"restore": …}``."""
        out = []
        for e in self.entries():
            req, end = e["send"], e.get("end", {})
            if end.get("status") != 200:
                continue
            body, answer = req["body"] or {}, end.get("answer") or {}
            if req["path"] == "/v1/engine/acquire":
                out.append({"acquire": {"executor": answer["executor"], "worker": body["worker"],
                                        "right": answer["right"], "view": answer["view"],
                                        "observed_at": answer["observed_at"]}})
            elif req["path"] == "/v1/engine/commit":
                out.append({"commit": {**{k: body[k] for k in ("executor", "worker", "right", "n", "steps")},
                                       "inputs": body.get("inputs", []), "record": answer["record"],
                                       "generation": answer["generation"],
                                       "view": None if answer.get("ended") else answer["view"]}})
            elif req["path"] == "/v1/admin/restore":
                out.append({"restore": {"prefix": body["prefix"], "generation": answer["generation"]}})
        return out

    def commits(self) -> list[dict[str, Any]]:
        return [e["commit"] for e in self.events() if "commit" in e]

    def acquires(self) -> list[dict[str, Any]]:
        return [e["acquire"] for e in self.events() if "acquire" in e]

    def lost(self) -> list[dict[str, Any]]:
        """Requests sent whose answer was lost or a 5xx: their outcome is settled afterwards."""
        return [e for e in self.entries()
                if "end" not in e or "error" in e["end"] and e["end"]["error"] != "not_sent"
                or e["end"].get("status", 0) >= 500]


@pytest.fixture(scope="session")
def oracle_bin() -> Path:
    if "ENTELIA_ORACLE_BIN" in os.environ:
        return Path(os.environ["ENTELIA_ORACLE_BIN"])
    subprocess.run(["cargo", "build", "-q", "--release", "-p", "entelia-test-oracle", "--bin", "oracle-check"],
                   cwd=REPO, check=True)
    return REPO / "target" / "release" / "oracle-check"


# ---- the server binary --------------------------------------------------------------------------------


@pytest.fixture(scope="session")
def server_bin() -> Path:
    if "ENTELIA_SERVER_BIN" in os.environ:
        return Path(os.environ["ENTELIA_SERVER_BIN"])
    subprocess.run(["cargo", "build", "-q", "-p", "entelia-server"], cwd=REPO, check=True)
    return REPO / "target" / "debug" / "entelia-server"


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def ring(n: int, exposed: int = 0, data: list[bytes] | None = None) -> dict[str, Any]:
    """``M0`` (api.md §6): executors ``gen:0..n`` in a ring of channels; ``gen:k`` owns
    ``init(k)+`` and ``init(k−1)−``; the first ``exposed`` under aliases ``x0``, ``x1``, …"""
    import base64

    def p(m: bytes) -> list[dict[str, Any]]:
        return [{"msg": base64.b64encode(m).decode(), "count": 1}]

    return {
        "executors": [{"id": k, "data": p(data[k] if data else f"e{k}".encode())} for k in range(n)],
        "channels": [
            {"id": k, "plus": {"owner": k, "payload": []}, "minus": {"owner": (k + 1) % n, "payload": []}}
            for k in range(n)
        ],
        "exposure": {f"x{k}": k for k in range(exposed)},
    }


@dataclass
class Server:
    bin: Path
    dir: Path
    port: int
    process: subprocess.Popen[bytes] | None = None
    clients: list[Any] = field(default_factory=list)
    m0: dict[str, Any] = field(default_factory=dict)
    # With the oracle: every client goes through the recorder, which logs the whole history
    # (recorder.py), and ``oracle-check`` checks it when the test ends.
    recorder: Recorded | None = None
    recorder_port: int = 0
    recorder_control: int = 0
    recorder_process: subprocess.Popen[bytes] | None = None
    unleased_on_start: str = "revoke"

    @property
    def hooks(self) -> list[Any]:
        return [conforms]

    @property
    def url(self) -> str:
        """Where clients connect: the recorder when there is one."""
        return f"http://127.0.0.1:{self.recorder_port or self.port}"

    @property
    def direct_url(self) -> str:
        """The server itself: for readiness and for settling facts after the run, never recorded."""
        return f"http://127.0.0.1:{self.port}"

    def mark(self, what: str) -> None:
        """A server outage boundary for the recorder (``hold`` / ``down`` / ``up``, recorder.py)."""
        if self.recorder is not None and self.recorder_process is not None and self.recorder_process.poll() is None:
            httpx.post(f"http://127.0.0.1:{self.recorder_control}/", json={"mark": what},
                       timeout=30).raise_for_status()

    def start_recorder(self) -> None:
        self.recorder_port, self.recorder_control = free_port(), free_port()
        ready = Path(f"{self.recorder.path}.ready")
        with open(self.dir / "recorder.err", "ab") as err:
            self.recorder_process = subprocess.Popen(
                [sys.executable, str(Path(__file__).with_name("recorder.py")), str(self.recorder_port),
                 str(self.recorder_control), self.direct_url, str(self.recorder.path)], stderr=err, stdout=err)
        deadline = time.monotonic() + 20
        while not ready.exists():
            assert self.recorder_process.poll() is None, (self.dir / "recorder.err").read_text()
            assert time.monotonic() < deadline, "the recorder did not start"
            time.sleep(0.02)

    def stop_recorder(self) -> None:
        if self.recorder_process is not None and self.recorder_process.poll() is None:
            self.recorder_process.terminate()
            self.recorder_process.wait(timeout=20)

    def token(self, name: str) -> str:
        return (self.dir / name).read_text().strip()

    def start(self) -> None:
        with open(self.dir / "server.log", "ab") as log:
            self.process = subprocess.Popen(
                [str(self.bin), "serve", "--config", "server.toml"], cwd=self.dir, stderr=log, stdout=log
            )
        # Ready when this server answers with this store's admin token: a request another process
        # on the port would refuse.
        deadline = time.monotonic() + 20
        try:
            while True:
                try:
                    headers = {"Authorization": f"Bearer {self.token('admin.token')}"}
                    if httpx.get(f"{self.direct_url}/v1/admin/snapshot", headers=headers, timeout=1).status_code == 200:
                        self.mark("up")
                        return
                except (httpx.TransportError, FileNotFoundError):
                    pass
                assert self.process.poll() is None, (self.dir / "server.log").read_text()
                assert time.monotonic() < deadline, "the server did not start"
                time.sleep(0.02)
        except BaseException:
            self.stop(signal.SIGKILL)
            raise

    def stop(self, sig: int = signal.SIGTERM) -> None:
        if self.process is not None and self.process.poll() is None:
            self.mark("hold")
            self.process.send_signal(sig)
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
                raise AssertionError("the server did not stop within 20 s") from None
            self.mark("down")
        self.process = None

    def restart(self) -> None:
        self.stop()
        self.start()

    def engine(self, **kw: Any) -> EngineClient:
        c = EngineClient(self.url, self.token("worker.token"), hooks=self.hooks, **kw)
        self.clients.append(c)
        return c

    def admin(self) -> AdminClient:
        c = AdminClient(self.url, self.token("admin.token"), hooks=self.hooks)
        self.clients.append(c)
        return c

    def external(self, alias: str) -> ExternalClient:
        """A client for ``alias``, whose token file is written here."""
        (self.dir / "aliases" / alias).write_text(f"{alias}-token")
        c = ExternalClient(self.url, f"{alias}-token", hooks=self.hooks)
        self.clients.append(c)
        return c


@pytest.fixture
def start_server(server_bin: Path, oracle_bin: Path, tmp_path: Path):
    """``start_server(m0, config, oracle=True)``: a new store from ``m0`` and a server over it.
    Config keys are ``"section.key"`` strings, e.g. ``{"scheduler.idle_offer_interval_ms": 500}``.
    With ``oracle`` (the default), the server runs behind the recorder and its history is checked
    when the test ends (verification.md §8b)."""
    servers: list[Server] = []
    NONCONFORMING.clear()

    def start(m0: dict[str, Any], config: dict[str, Any] | None = None, *, oracle: bool = True) -> Server:
        d = tmp_path / f"server{len(servers)}"
        (d / "aliases").mkdir(parents=True)
        port = free_port()
        sections: dict[str, dict[str, Any]] = {
            "store": {"path": "state.db"},
            "server": {"listen": f"127.0.0.1:{port}"},
            "log": {"level": "info", "format": "text"},
        }
        for key, value in (config or {}).items():
            section, name = key.split(".")
            sections.setdefault(section, {})[name] = value
        lines = []
        for section, values in sections.items():
            lines.append(f"[{section}]")
            lines += [f"{k} = {json.dumps(v)}" for k, v in values.items()]
        (d / "server.toml").write_text("\n".join(lines) + "\n")
        (d / "m0.json").write_text(json.dumps(m0))
        subprocess.run([str(server_bin), "init", "--initial", "m0.json", "--config", "server.toml"],
                       cwd=d, check=True, capture_output=True)
        server = Server(server_bin, d, port, m0=m0, recorder=Recorded(d / "recorded.jsonl") if oracle else None,
                        unleased_on_start=str(sections.get("lease", {}).get("unleased_on_start", "revoke")))
        servers.append(server)
        if oracle:
            server.start_recorder()
        server.start()
        return server

    yield start
    failures = []
    for server in servers:
        if server.recorder is not None:
            failures += check_history(server, oracle_bin)
        for c in server.clients:
            c.close()
        try:
            server.stop()
        except AssertionError as e:
            failures.append(f"{server.dir.name}: {e}")
            continue
        finally:
            server.stop_recorder()
        # Every server this test started still verifies.
        out = subprocess.run([str(server_bin), "verify", "--config", "server.toml"], cwd=server.dir,
                             capture_output=True, text=True, check=False)
        if out.returncode != 0:
            failures.append(f"{server.dir.name}: verify: {out.stderr}")
    failures += [f"not as the API document says: {e}" for e in NONCONFORMING]
    assert not failures, failures


def check_history(server: Server, oracle_bin: Path) -> list[str]:
    """``oracle-check`` on the recorded history (verification.md §8). The final snapshot is taken
    through the recorder, so it is part of the history. Commits whose answer was lost are settled
    by their outcome, asked of the server directly. A failure and an inconclusive check both fail
    the test."""
    name = server.dir.name
    if server.process is None:
        return [f"{name}: oracle: the server is not running at the end of the test, so there is no final state"]
    try:
        server.admin().snapshot()
        headers = {"Authorization": f"Bearer {server.token('worker.token')}"}
        outcomes = {}
        for e in server.recorder.lost():
            body = e["send"]["body"] or {}
            if e["send"]["path"] == "/v1/engine/commit" and "right" in body and "n" in body:
                key = f"{body['right']}/{body['n']}"
                answer = httpx.get(f"{server.direct_url}/v1/engine/commits/{key}", headers=headers, timeout=10)
                answer.raise_for_status()
                outcomes[key] = answer.json()
    except (EnteliaError, httpx.HTTPError) as e:
        return [f"{name}: oracle: the final state could not be read: {e}"]
    server.stop_recorder()  # the log is complete: nothing is in flight or written any more
    (server.dir / "facts.json").write_text(json.dumps({"outcomes": outcomes, "unleased_on_start": server.unleased_on_start}))
    (server.dir / "m0.check.json").write_text(json.dumps(server.m0))
    try:
        out = subprocess.run([str(oracle_bin), str(server.dir / "m0.check.json"), str(server.recorder.path),
                              str(server.dir / "facts.json")], capture_output=True, text=True, check=False,
                             timeout=ORACLE_TIMEOUT_S)
    except subprocess.TimeoutExpired:
        return [f"{name}: oracle: inconclusive, no verdict within {ORACLE_TIMEOUT_S} s"]
    try:
        report = json.loads(out.stdout)
    except ValueError:
        return [f"{name}: oracle: no report: {out.stderr[-4000:]}"]
    if report["verdict"] != "pass":
        return [f"{name}: oracle: {report['verdict']}: {report['detail'][-4000:]}"]
    ORACLE_CHECKS.append(report)
    return []


def pytest_terminal_summary(terminalreporter) -> None:
    if ORACLE_CHECKS:
        ops = sum(sum(r["operations"].values()) for r in ORACLE_CHECKS)
        inferred = sum(len(r["inferred"]) for r in ORACLE_CHECKS)
        terminalreporter.write_line(f"oracle: {len(ORACLE_CHECKS)} histories conform ({ops} operations, "
                                    f"{inferred} inferred: lease expiries and lost answers)")
