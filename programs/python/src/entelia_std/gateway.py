"""The user-facing gateway (docs/spec/user-api.md §3): outside the model, it never commits, never
holds a right, never uses the Admin API. It authenticates users with its identity provider, mints
short-lived ingress assertions, submits inputs to the ``sessions`` alias and to each session's
User executor, and answers from ``U``'s committed data (K4 egress) only what is visible to the
authenticated user (SEL21.4).

Configuration (JSON): ``engine`` (server URL), ``alias_dir`` (the server's external token
directory), ``exposure_token_file`` (G2), ``assertion_key_file``, ``users_file``
(``{bearer token: principal}``: the local identity provider).
"""

from __future__ import annotations

import base64
import json
import re
import secrets
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

import httpx

from . import adapters as A
from .standard import state_of

KEY = re.compile(r"^[A-Za-z0-9._:-]{1,128}$")


class Gateway:
    def __init__(self, cfg: dict[str, Any]) -> None:
        self.cfg = cfg
        self.http = httpx.Client(base_url=cfg["engine"], timeout=30)
        self.alias_dir = Path(cfg["alias_dir"])
        self.key = Path(cfg["assertion_key_file"]).read_bytes().strip()
        self.exposure = {"Authorization": f"Bearer {Path(cfg['exposure_token_file']).read_text().strip()}"}
        self.tokens: dict[str, str] = {}
        self.lock = threading.Lock()

    # ---- identity ------------------------------------------------------------------------------

    def principal(self, bearer: str | None) -> str | None:
        users = json.loads(Path(self.cfg["users_file"]).read_text())
        return users.get(bearer) if bearer else None

    # ---- External API --------------------------------------------------------------------------

    def alias_token(self, alias: str) -> str:
        with self.lock:
            if alias not in self.tokens:
                token = secrets.token_hex(16)
                part = self.alias_dir / f".{alias}.part"
                part.write_text(token)
                part.replace(self.alias_dir / alias)
                self.tokens[alias] = token
            return self.tokens[alias]

    def submit(self, alias: str, body: dict) -> int:
        raw = base64.b64encode(json.dumps(body).encode()).decode()
        r = self.http.post(f"/v1/external/{alias}/inputs", json={"input": raw},
                           headers={"Authorization": f"Bearer {self.alias_token(alias)}"})
        return r.status_code

    def bound(self, alias: str) -> bool:
        r = self.http.get("/v1/admin/exposure", headers=self.exposure)
        r.raise_for_status()
        return any(e["alias"] == alias for e in r.json()["exposure"])

    def data(self, alias: str) -> tuple[dict, Any] | None:
        r = self.http.get(f"/v1/external/{alias}/data",
                          headers={"Authorization": f"Bearer {self.alias_token(alias)}"})
        if r.status_code != 200:
            return None
        body = r.json()
        decoded = state_of(body["data"])
        return ({"generation": body["generation"], "journal_length": body["journal_length"]},
                decoded[1] if decoded else None)

    def session_state(self, sid: str, principal: str) -> tuple[dict, dict] | None:
        """``U``'s state if the session is the principal's (Visible), else ``None``."""
        alias = f"session.{sid}"
        if not re.fullmatch(r"[a-z0-9]{8,32}", sid) or not self.bound(alias):
            return None
        got = self.data(alias)
        if got is None or not isinstance(got[1], dict) or got[1].get("principal") != principal:
            return None
        return got

    # ---- operations (user-api.md §3) ---------------------------------------------------------------

    def create_session(self, principal: str) -> tuple[int, dict]:
        sid = secrets.token_hex(8)
        assertion = A.mint_assertion(self.key, principal, "sessions", session=sid)
        status = self.submit("sessions", {"op": "createSession", "session": sid, "assertion": assertion})
        return (202, {"session": sid}) if status in (200, 201, 202) else (502, {"error": "submit_failed"})

    def get_session(self, principal: str, sid: str) -> tuple[int, dict]:
        got = self.session_state(sid, principal)
        if got is None:
            return 404, {"error": "unknown_session"}
        return 200, {"ready": True, **got[0]}

    def post_request(self, principal: str, sid: str, body: dict) -> tuple[int, dict]:
        if self.session_state(sid, principal) is None:
            return 404, {"error": "unknown_session"}
        key = body.get("key")
        if not isinstance(key, str) or not KEY.match(key):
            return 400, {"error": "bad_key"}
        alias = f"session.{sid}"
        assertion = A.mint_assertion(self.key, principal, alias)
        status = self.submit(alias, {**{k: v for k, v in body.items() if k != "assertion"}, "assertion": assertion})
        return (202, {"key": key}) if status in (200, 201, 202) else (502, {"error": "submit_failed"})

    def get_request(self, principal: str, sid: str, key: str) -> tuple[int, dict]:
        got = self.session_state(sid, principal)
        if got is None:
            return 404, {"error": "unknown_session"}
        meta, x = got
        if key in x["conflicts"]:
            status = {"status": "conflict"}
        elif key in x["requests"]:
            r = x["requests"][key]
            status = {"status": r["status"], **({"result": r["out"]} if r["status"] == "done" else {})}
        else:
            status = {"status": "unknown"}
        return 200, {**status, **meta}

    def get_prompts(self, principal: str, sid: str) -> tuple[int, dict]:
        got = self.session_state(sid, principal)
        if got is None:
            return 404, {"error": "unknown_session"}
        meta, x = got
        prompts = [{"prompt": i, "question": p["question"], "answered": p["answer"] is not None}
                   for i, p in enumerate(x["prompts"])]
        return 200, {"prompts": prompts, **meta}

    # ---- HTTP ------------------------------------------------------------------------------------

    def route(self, method: str, path: str, bearer: str | None, body: dict) -> tuple[int, dict]:
        principal = self.principal(bearer)
        if principal is None:
            return 401, {"error": "unauthorized"}
        parts = [p for p in path.split("/") if p]
        if parts[:2] != ["v1", "sessions"]:
            return 404, {"error": "not_found"}
        rest = parts[2:]
        if method == "POST" and rest == []:
            return self.create_session(principal)
        if method == "GET" and len(rest) == 1:
            return self.get_session(principal, rest[0])
        if method == "POST" and len(rest) == 2 and rest[1] == "requests":
            return self.post_request(principal, rest[0], {**body, "op": body.get("op", "task")})
        if method == "GET" and len(rest) == 3 and rest[1] == "requests":
            return self.get_request(principal, rest[0], rest[2])
        if method == "GET" and len(rest) == 2 and rest[1] == "prompts":
            return self.get_prompts(principal, rest[0])
        if method == "POST" and len(rest) == 3 and rest[1] == "prompts" and rest[2].isdigit():
            return self.post_request(principal, rest[0], {"op": "respond", "key": body.get("key"),
                                                          "prompt": int(rest[2]), "answer": body.get("answer")})
        return 404, {"error": "not_found"}

    def server(self, host: str = "127.0.0.1", port: int = 0) -> ThreadingHTTPServer:
        gateway = self

        class Handler(BaseHTTPRequestHandler):
            def _do(self, method: str) -> None:
                n = int(self.headers.get("Content-Length") or 0)
                try:
                    body = json.loads(self.rfile.read(n) or b"{}")
                except ValueError:
                    body = None
                auth = self.headers.get("Authorization", "")
                bearer = auth[7:] if auth.startswith("Bearer ") else None
                if not isinstance(body, dict):
                    status, out = 400, {"error": "bad_body"}
                else:
                    try:
                        status, out = gateway.route(method, self.path, bearer, body)
                    except httpx.HTTPError as e:
                        status, out = 502, {"error": str(e)}
                raw = json.dumps(out).encode()
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)

            def do_GET(self) -> None:  # noqa: N802
                self._do("GET")

            def do_POST(self) -> None:  # noqa: N802
                self._do("POST")

            def log_message(self, *args: Any) -> None:
                pass

        return ThreadingHTTPServer((host, port), Handler)
