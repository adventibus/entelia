"""The standard Agent (SEL13, SEL14; docs/spec/programs.md §13): a pure, step-local program.

Its only interaction is through Engine steps: keyed calls to services it looks up in its
environment registry (A1–A3), each answer appended to its transcript. The harness loop: ask the
Model for the next action on the transcript; an action names a Tool, an operation and its input
(optionally a Workspace scope to attach, narrowed first and transferred with the call); a final
action answers the task. Everything outside the Engine — the model, the files, the commands, the MCP
server, the user — is reached only through services (H_pure, H_svc).
"""

from __future__ import annotations

from entelia.program import Transition
from entelia.wire import View

from . import protocol as P
from .base import Std, owned


class Agent(Std):
    type = "std.agent"
    FIELDS = {"task": None, "transcript": [], "tools": {}, "action": None, "waiting": None,
              "attached": None, "result": None}

    def accept(self, view: View, x: dict, via: P.Ref, req: dict) -> str | None:
        if req["op"] != "task" or not isinstance(req.get("text"), str):
            return "unknown_op"
        return None if x["task"] is None and x["result"] is None else "busy"

    def serve(self, view: View, x: dict, job: dict) -> Transition:
        return Transition({**x, "task": job, "transcript": [{"role": "user", "text": job["req"]["text"]}]})

    def lookup(self, view: View, x: dict, name: str) -> Transition | None:
        r = P.env_ref(x["env"])
        if r is None or not owned(view, r):
            return None
        return self.calling({**x, "waiting": "lookup"}, r, {"op": "lookup", "name": name}, tag="lookup", name=name)

    def step(self, view: View, x: dict) -> Transition | None:
        if x["task"] is None or x["waiting"] is not None:
            return None
        tools = x["tools"]
        if "model" not in tools:
            return self.lookup(view, x, "model")
        a = x["action"]
        if a is None:
            return self.calling({**x, "waiting": "infer"}, tools["model"],
                                {"op": "infer", "transcript": x["transcript"]}, tag="infer")
        if a.get("action") == "final":
            job = x["task"]
            return self.answer(view, {**x, "task": None, "result": a.get("text")}, job, P.ok({"text": a.get("text")}))
        tool = a.get("tool")
        if not isinstance(tool, str):
            return Transition({**x, "action": {"action": "final", "text": "the model gave no tool"}})
        if tool not in tools:
            return self.lookup(view, x, tool)
        attach = a.get("attach")
        if attach is not None and x["attached"] is None:
            if "workspace" not in tools:
                return self.lookup(view, x, "workspace")
            return self.calling({**x, "waiting": "attach"}, tools["workspace"],
                                {"op": "narrow", "prefix": attach.get("prefix"), "mode": attach.get("mode", "r")},
                                tag="attach")
        req = {"op": a.get("op"), **(a.get("input") or {})}
        if not isinstance(req["op"], str):
            return Transition({**x, "action": {"action": "final", "text": "the model gave no operation"}})
        via = tools[tool]
        if not owned(view, via):
            return None
        if x["attached"] is not None:  # the narrowed end goes with the call (C3.3)
            ws = x["attached"]
            req = {**req, "ws": ws}
            y, key = self.new_call({**x, "waiting": "tool", "attached": None}, via, req, tag="tool", tool=tool)

            def fragment(ex):
                ex.xfer(P.ep(ws), P.ep(via))
                self.write_call(ex, via, key, req)

            return Transition(y, fragment)
        return self.calling({**x, "waiting": "tool"}, via, req, tag="tool", tool=tool)

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        x["waiting"] = None
        tag, out = call.get("tag"), m["out"]
        ok = out.get("ok") if P.outcome(m) == "ok" else None
        if tag == "lookup":
            if ok is not None and owned(view, ok.get("ep")):
                x["tools"] = {**x["tools"], call["name"]: ok["ep"]}
            else:
                x["transcript"] = [*x["transcript"], {"role": "tool", "tool": call["name"], "op": "lookup", "out": out}]
                x["action"] = None if call["name"] != "model" else {"action": "final", "text": "no model"}
        elif tag == "infer":
            x["action"] = ok if isinstance(ok, dict) else {"action": "final", "text": "the model failed"}
        elif tag == "attach":
            if ok is not None and owned(view, ok.get("ep")):
                x["attached"] = ok["ep"]
            else:
                x["transcript"] = [*x["transcript"], {"role": "tool", "tool": "workspace", "op": "narrow", "out": out}]
                x["action"] = None
        elif tag == "tool":
            req = {k: v for k, v in call["req"].items() if k != "ws"}
            x["transcript"] = [*x["transcript"], {"role": "tool", "tool": call["tool"], "op": req["op"],
                                                  "req": req, "out": out}]
            x["action"] = None
        return x
