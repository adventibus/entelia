"""The standard Agent (SEL13, SEL14; docs/spec/programs.md §13): a pure, step-local program.

Its only interaction is through Engine steps: keyed calls to services it looks up in its
environment registry (A1–A3), each answer appended to its transcript. The harness loop: ask the
Model for the next action on the transcript; an action names a Tool, an operation and its input
(optionally a Workspace scope to attach, narrowed first and transferred with the call); a final
action answers the task. Everything outside the Engine — the model, the files, the commands, the MCP
server, the user — is reached only through services (H_pure, H_svc).
"""

from __future__ import annotations

from typing import Any

from entelia import Endpoint, transition

from . import protocol as P
from .base import Std, StdState, free


class AgentState(StdState):
    task: dict | None = None  # the job being worked on
    transcript: list = []
    tools: dict[str, Endpoint] = {}  # ends the registry gave, by name
    action: dict | None = None  # the Model's next action, until done
    waiting: str | None = None  # the tag of the outstanding call
    attached: Endpoint | None = None  # a narrowed Workspace end, to go with the next tool call
    result: Any = None


def next_move(a: Any) -> tuple | None:
    """What the Agent does next, from its state and the ends it owns (``a``: a guard or a
    transaction), or ``None`` while it waits (a call outstanding, or an end it needs not owned)."""
    s = a.state
    if s.task is None or s.waiting is not None:
        return None
    if "model" not in s.tools:
        return lookup(a, "model")
    act = s.action
    if act is None:
        return ("infer",)
    if act.get("action") == "final":
        return ("final", act.get("text"))
    tool = act.get("tool")
    if not isinstance(tool, str):
        return ("give up", "the model gave no tool")
    if tool not in s.tools:
        return lookup(a, tool)
    attach = act.get("attach")
    if attach is not None and s.attached is None:
        if "workspace" not in s.tools:
            return lookup(a, "workspace")
        return ("attach", attach)
    req = {"op": act.get("op"), **(act.get("input") or {})}
    if not isinstance(req["op"], str):
        return ("give up", "the model gave no operation")
    if not a.owns(s.tools[tool]):
        return None
    return ("tool", tool, req)


def lookup(a: Any, name: str) -> tuple | None:
    return ("lookup", name) if a.owns(P.ep(P.env_ref(a.state.env))) else None


class Agent(Std):
    type = "std.agent"
    State = AgentState

    def accept(self, c: Any, req: dict) -> str | None:
        if req["op"] != "task" or not isinstance(req.get("text"), str):
            return "unknown_op"
        return None if c.state.task is None and c.state.result is None else "busy"

    def serve(self, tx: Any, job: dict) -> None:
        tx.state.task = job
        tx.state.transcript = [{"role": "user", "text": job["req"]["text"]}]

    @transition(when=lambda g: free(g) and next_move(g) is not None)
    def act(self, tx: Any) -> None:
        s = tx.state
        move, *arg = next_move(tx)
        if move == "lookup":
            s.waiting = "lookup"
            self.send_call(tx, P.env_ref(s.env), {"op": "lookup", "name": arg[0]}, tag="lookup", name=arg[0])
        elif move == "infer":
            s.waiting = "infer"
            self.send_call(tx, s.tools["model"], {"op": "infer", "transcript": s.transcript}, tag="infer")
        elif move == "final":
            job, s.task, s.result = s.task, None, arg[0]
            self.answer(tx, job, P.ok({"text": arg[0]}))
        elif move == "give up":
            s.action = {"action": "final", "text": arg[0]}
        elif move == "attach":
            s.waiting = "attach"
            self.send_call(tx, s.tools["workspace"], {"op": "narrow", "prefix": arg[0].get("prefix"),
                                                      "mode": arg[0].get("mode", "r")}, tag="attach")
        else:  # a tool call; a narrowed end goes with it (C3.3)
            tool, req = arg
            s.waiting = "tool"
            via = s.tools[tool]
            if s.attached is not None:
                req = {**req, "ws": P.ref(s.attached)}
                tx.xfer(s.attached, via)
                s.attached = None
            self.send_call(tx, via, req, tag="tool", tool=tool)

    def on_reply(self, c: Any, call: dict, m: P.Reply) -> None:
        s, tag, out = c.state, call.get("tag"), m.out
        s.waiting = None
        ok = out.get("ok") if P.outcome(out) == "ok" else None
        end = P.ep(P.ok_end(out))
        if tag == "lookup":
            if c.owns(end):
                s.tools[call["name"]] = end
            else:
                s.transcript.append({"role": "tool", "tool": call["name"], "op": "lookup", "out": out})
                s.action = None if call["name"] != "model" else {"action": "final", "text": "no model"}
        elif tag == "infer":
            s.action = ok if isinstance(ok, dict) else {"action": "final", "text": "the model failed"}
        elif tag == "attach":
            if c.owns(end):
                s.attached = end
            else:
                s.transcript.append({"role": "tool", "tool": "workspace", "op": "narrow", "out": out})
                s.action = None
        elif tag == "tool":
            req = {k: v for k, v in call["req"].items() if k != "ws"}
            s.transcript.append({"role": "tool", "tool": call["tool"], "op": req["op"], "req": req, "out": out})
            s.action = None
