"""The standard configuration (docs/spec/programs.md §14): the programs a Worker hosts and the
initial configuration ``M0`` of a system offering Sessions.

``M0``: the Session Provider (exposed as ``sessions``) holds one end toward each standard service —
Model, Workspace, Sandbox, MCP, Auth — whose initial states record that end as the Workspace's root
scope and the Auth Service's admin end. Everything else (sessions, their registries, User
executors, User Interaction services, Agents) is created at run time.
"""

from __future__ import annotations

import base64
import posixpath
import re
from typing import Any

from entelia import codec

from . import adapters as A
from .admin import AdminUser
from .agent import Agent
from .provider import ConfiguredProvider
from .registry import Registry
from .services import Auth, Mcp, Model, Sandbox, UserInteraction, Workspace
from .session import SessionProvider, UserSession

PROGRAMS = [AdminUser(), ConfiguredProvider(), SessionProvider(), UserSession(), Registry(), Agent(), Model(), Workspace(), Sandbox(), Mcp(),
            Auth(), UserInteraction()]

SERVICES = ["model", "workspace", "sandbox", "mcp", "auth"]


def init_ref(k: int, sign: str) -> dict:
    return {"chan": {"init": k}, "sign": sign}


def m0(*, workspace_root: str, mcp_command: list[str], model_script: str = "summarize") -> dict[str, Any]:
    states: list[tuple[Any, dict]] = [
        (SessionProvider(), {"grants": {n: init_ref(k + 1, "+") for k, n in enumerate(SERVICES)}}),
        (Model(), {"script": model_script}),
        (Workspace(), {"root": workspace_root, "scopes": [[init_ref(2, "-"), "/", "rw"]]}),
        (Sandbox(), {}),
        (Mcp(), {"command": mcp_command}),
        (Auth(), {"admins": [init_ref(5, "-")]}),
    ]
    executors = []
    for k, (program, params) in enumerate(states):
        b = program.initial_state(program.initial(**params))[1]
        executors.append({"id": k, "data": [{"msg": base64.b64encode(m).decode(), "count": c} for m, c in b.items()]})
    channels = [{"id": k, "plus": {"owner": 0, "payload": []}, "minus": {"owner": k, "payload": []}}
                for k in range(1, len(SERVICES) + 1)]
    return {"executors": executors, "channels": channels, "exposure": {"sessions": 0}}


def bootstrap_m0() -> dict[str, Any]:
    """``M0 = {u, Root}`` (programs.md §4): the administrator's User executor (exposed as ``admin``)
    holding Root's only admin end; everything else is created by ``configure``'s calls."""
    u, root = AdminUser(), Registry()
    states = [(u, {"ends": {"root": init_ref(1, "+")}}), (root, {"admins": [init_ref(1, "-")]})]
    executors = []
    for k, (program, params) in enumerate(states):
        b = program.initial_state(program.initial(**params))[1]
        executors.append({"id": k, "data": [{"msg": base64.b64encode(m).decode(), "count": c} for m, c in b.items()]})
    return {"executors": executors,
            "channels": [{"id": 1, "plus": {"owner": 0, "payload": []}, "minus": {"owner": 1, "payload": []}}],
            "exposure": {"admin": 0}}


def configure(*, workspace_root: str, mcp_command: list[str], model_script: str = "summarize") -> list[list[dict]]:
    """The administrator's calls that build the standard configuration under Root (C11.1 Create), in
    two stages — each stage's answers awaited before the next, since a channel's messages are a
    multiset with no order: the services, then the Session Provider with a new end to each service
    and the Workspace's root scope and the Auth admin end moved to it (Root keeps neither)."""
    def create(name: str, type_: str, init: dict, move: list[str] | None = None) -> dict:
        return {"op": "call", "key": f"create-{name}", "to": "root",
                "req": {"op": "create", "name": name, "type": type_, "init": init, "move": move or []}}

    return [[
        create("model", "std.model", {"script": model_script}),
        create("workspace", "std.workspace", {"root": workspace_root, "scopes": [["$self", "/", "rw"]]}),
        create("sandbox", "std.sandbox", {}),
        create("mcp", "std.mcp", {"command": mcp_command}),
        create("auth", "std.auth", {"admins": ["$self"]}),
    ], [
        create("sessions", "std.sessions", {"grants": {n: f"$grant:{n}" for n in SERVICES}},
               move=["workspace", "auth"]),
    ]]


def state_of(data_json: list[dict]) -> tuple[str, Any] | None:
    """``(type, state)`` of executor data as the External API returns it (``[{msg, count}]``)."""
    from entelia.wire import Payload
    return codec.decode_typed(Payload.from_json(data_json))


# ---- the demonstration model script ---------------------------------------------------------------


def _last(transcript: list[dict], tool: str, op: str) -> dict | None:
    for t in reversed(transcript):
        if t.get("role") == "tool" and t.get("tool") == tool and t.get("op") == op:
            return t
    return None


@A.script("summarize")
def summarize(transcript: list[dict]) -> dict:
    """Summarize a file named in the task: read it, count its lines in a sandbox over the attached
    directory, ask the MCP tool for word statistics with a credential reference, ask the user a
    question, answer. A step whose result is ``uncertain`` is asked again (a new key); a refused
    step is reported."""
    m = re.search(r"(/\S+)", transcript[0]["text"])
    if m is None:
        return {"action": "final", "text": "no file named"}
    path = m.group(1)
    read = _last(transcript, "workspace", "read")
    if read is None:
        return {"action": "tool", "tool": "workspace", "op": "read", "input": {"path": path}}
    if "ok" not in read["out"]:
        return {"action": "final", "text": f"cannot read {path}: {read['out']}"}
    text = read["out"]["ok"]["text"]
    run = _last(transcript, "sandbox", "run")
    if run is None or "uncertain" in run["out"]:
        return {"action": "tool", "tool": "sandbox", "op": "run",
                "input": {"argv": ["wc", "-l", posixpath.basename(path)]},
                "attach": {"prefix": posixpath.dirname(path), "mode": "r"}}
    lines = run["out"].get("ok", {}).get("stdout", "").split()[:1]
    cred = _last(transcript, "auth", "acquireCredential")
    if cred is None:
        return {"action": "tool", "tool": "auth", "op": "acquireCredential", "input": {"resource": "mcp"}}
    words = ["?"]
    if "ok" in cred["out"]:
        stats = _last(transcript, "mcp", "invoke")
        if stats is None:
            return {"action": "tool", "tool": "mcp", "op": "invoke",
                    "input": {"operation": "word_stats", "input": {"text": text}, "cred": cred["out"]["ok"]["cred"]}}
        words = stats["out"].get("ok", {}).get("content", ["?"])
    ask = _last(transcript, "ui", "ask")
    if ask is None:
        return {"action": "tool", "tool": "ui", "op": "ask", "input": {"question": f"Summarize {path} as bullets?"}}
    style = ask["out"].get("ok", {}).get("answer")
    first = text.splitlines()[0] if text else ""
    return {"action": "final",
            "text": f"{first} | lines: {lines[0] if lines else '?'} | {words[0]} | style: {style}"}
