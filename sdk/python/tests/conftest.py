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
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import httpx
import jsonschema
import pytest
import yaml

from entelia.client import AdminClient, EngineClient, ExternalClient

REPO = Path(__file__).resolve().parents[3]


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


NONCONFORMING: list[str] = []  # also failures a Worker thread caught: each test's teardown asserts none


def conforms(response: httpx.Response) -> None:
    try:
        OPENAPI.check(response)
    except AssertionError as e:
        NONCONFORMING.append(str(e))
        raise
    CHECKED[0] += 1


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

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.port}"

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
                    if httpx.get(f"{self.url}/v1/admin/snapshot", headers=headers, timeout=1).status_code == 200:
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
            self.process.send_signal(sig)
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
                raise AssertionError("the server did not stop within 20 s") from None
        self.process = None

    def restart(self) -> None:
        self.stop()
        self.start()

    def engine(self, **kw: Any) -> EngineClient:
        c = EngineClient(self.url, self.token("worker.token"), hooks=[conforms], **kw)
        self.clients.append(c)
        return c

    def admin(self) -> AdminClient:
        c = AdminClient(self.url, self.token("admin.token"), hooks=[conforms])
        self.clients.append(c)
        return c

    def external(self, alias: str) -> ExternalClient:
        """A client for ``alias``, whose token file is written here."""
        (self.dir / "aliases" / alias).write_text(f"{alias}-token")
        c = ExternalClient(self.url, f"{alias}-token", hooks=[conforms])
        self.clients.append(c)
        return c


@pytest.fixture
def start_server(server_bin: Path, tmp_path: Path):
    """``start_server(m0, **config)``: a new store from ``m0`` and a server over it. Config keys are
    ``"section.key"`` strings, e.g. ``{"scheduler.idle_offer_interval_ms": 500}``."""
    servers: list[Server] = []
    NONCONFORMING.clear()

    def start(m0: dict[str, Any], config: dict[str, Any] | None = None) -> Server:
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
        server = Server(server_bin, d, port)
        servers.append(server)
        server.start()
        return server

    yield start
    failures = []
    for server in servers:
        for c in server.clients:
            c.close()
        try:
            server.stop()
        except AssertionError as e:
            failures.append(f"{server.dir.name}: {e}")
            continue
        # Every server this test started still verifies.
        out = subprocess.run([str(server_bin), "verify", "--config", "server.toml"], cwd=server.dir,
                             capture_output=True, text=True, check=False)
        if out.returncode != 0:
            failures.append(f"{server.dir.name}: verify: {out.stderr}")
    failures += [f"not as the API document says: {e}" for e in NONCONFORMING]
    assert not failures, failures
