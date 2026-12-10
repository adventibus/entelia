"""The standard services (SEL10–SEL12, SEL15, SEL16; docs/spec/programs.md §9–§12): Model,
Workspace, Sandbox, MCP, Auth and User Interaction. Each is a Tool (``ToolService``) whose external
part is an adapter (``adapters``).
"""

from __future__ import annotations

from typing import Any

from entelia.program import StateAfter, Transition
from entelia.wire import View

from . import adapters as A
from . import protocol as P
from .base import owned
from .tool import ToolService


class Model(ToolService):
    """Inference (SEL16): read-only, invoked in the reading commit."""

    type = "std.model"
    EFFECTS = {"infer": "read"}
    FIELDS = {**ToolService.FIELDS, "script": "echo"}

    def invoke(self, view: View, x: dict, job: dict) -> dict:
        transcript = job["req"].get("transcript")
        if not isinstance(transcript, list):
            return P.refused("bad_request")
        if x["script"] == "claude":
            return P.ok(A.claude_model(transcript))
        return P.ok(A.scripted_model(x["script"], transcript))


def _issue_end(service: ToolService, view: View, x: dict, job: dict, field: str, value: list) -> Transition:
    """A new end made by the service across the reading end (``dup``: the requester gets the far
    end), recorded in ``field`` with ``value`` before any message can arrive on it, and the keyed
    reply naming it, in one commit."""
    made: dict = {}

    def fragment(ex):
        f = ex.dup(P.ep(job["via"]))
        made["f"] = f
        service.write_reply(ex, job, P.ok({"ep": P.ref(f.dual)}))

    def state(ex):
        f = made["f"]
        out = P.ok({"ep": P.ref(f.dual)})
        entry = {"via": job["via"], "key": job["key"], "req": job["req"], "st": "done", "out": out, "x": None}
        return {**x, field: [*x[field], [P.ref(f), *value]], "record": [*x["record"], entry]}

    return Transition(StateAfter(state), fragment)


class Workspace(ToolService):
    """Scoped file storage (SEL11). Every end the service reads through has a recorded scope
    ``[end, prefix, mode]`` or none (fail-closed: nothing is done for it). New scoped ends are made
    only by the service itself (``narrow``, ``derive``)."""

    type = "std.workspace"
    EFFECTS = {"read": "read", "list": "read", "stat": "read", "attach": "read",
               "write": "idempotent", "narrow": "scope", "derive": "scope"}
    FIELDS = {**ToolService.FIELDS, "root": "", "scopes": []}

    def scope(self, x: dict, via: P.Ref) -> list | None:
        return next((s for s in x["scopes"] if s[0] == via), None)

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        req = job["req"]
        if self.entry(x, job["via"], job["key"]) is None and self.EFFECTS[req["op"]] == "scope":
            s = self.scope(x, job["via"])
            if s is None:
                return self.answer(view, x, job, P.refused("no_scope"))
            prefix, mode = s[1], s[2]
            if req["op"] == "narrow":
                prefix = A.norm(req.get("prefix"))
                mode = req.get("mode", s[2])
                if prefix is None or not A.within(prefix, s[1]) or mode not in ("r", "rw") \
                        or (mode == "rw" and s[2] != "rw"):
                    return self.answer(view, x, job, P.refused("beyond_scope"))
            if not owned(view, job["via"]):
                return Transition(x)
            return _issue_end(self, view, x, job, "scopes", [prefix, mode])
        return super().serve(view, x, job)

    def invoke(self, view: View, x: dict, job: dict) -> dict:
        req = job["req"]
        s = self.scope(x, job["via"])
        if s is None:
            return P.refused("no_scope")
        _, prefix, mode = s
        if req["op"] == "attach":  # a credential within the scope (H_K, SEL12)
            return P.ok({"root": x["root"], "prefix": prefix, "mode": mode})
        path = A.norm(req.get("path"))
        if path is None or not A.within(path, prefix):
            return P.refused("out_of_scope")
        if req["op"] == "read":
            text = A.storage_read(x["root"], path)
            return P.ok({"text": text}) if text is not None else P.refused("not_found")
        if req["op"] in ("list", "stat"):
            return P.ok({"names": A.storage_list(x["root"], path)})
        if mode != "rw":
            return P.refused("read_only")
        text = req.get("text")
        if not isinstance(text, str):
            return P.refused("bad_request")
        A.storage_write(x["root"], path, text)
        return P.ok()


class Sandbox(ToolService):
    """Command execution (SEL12), non-repeatable: intent with the right, invocation in a later
    commit under it (H_NR). A request may name a Workspace end transferred with it (``ws``); the
    Sandbox attaches it first and runs over a copy of the attached scope."""

    type = "std.sandbox"
    EFFECTS = {"run": "nonrepeatable"}

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        req = job["req"]
        argv = req.get("argv")
        if "attached" in job:  # the attach reply came: the intent, introduced by this transition
            return self.intend(view, x, {k: job[k] for k in ("via", "key", "req")}, attached=job["attached"])
        if self.entry(x, job["via"], job["key"]) is None:
            if not isinstance(argv, list) or not argv or not all(isinstance(a, str) for a in argv):
                return self.answer(view, x, job, P.refused("bad_request"))
            if "ws" in req:
                if not owned(view, req["ws"]):
                    return self.answer(view, x, job, P.refused("no_workspace"))
                return self.calling(x, req["ws"], {"op": "attach"}, job=job)
        return super().serve(view, x, job)

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        """The attach reply is queued as work; the intent is recorded by a transition, never at
        intake: intake and a transition share a commit, and the invocation must come in a commit
        after the one that introduced the intent (H_NR)."""
        job = call.get("job")
        if job is None:
            return x
        if P.outcome(m) != "ok":
            x["work"] = [*x["work"], {**job, "out": P.refused("attach_failed")}]
            return x
        x["work"] = [*x["work"], {**job, "attached": m["out"]["ok"]}]
        return x

    def invoke(self, view: View, x: dict, job: dict) -> dict:
        result = A.sandbox_run(job["req"]["argv"], job.get("attached"), tag=[job["via"], job["key"]])
        return P.ok(result)


class Mcp(ToolService):
    """An MCP server's tools as Tool operations (SEL15): ``list`` from ``tools/list``; ``invoke``
    maps one-to-one to ``tools/call`` with the secret a credential reference resolves to, as a
    deduplicated operation: the call's idempotency key travels in ``_meta``."""

    type = "std.mcp"
    EFFECTS = {"list": "read", "invoke": "deduplicated"}
    FIELDS = {**ToolService.FIELDS, "command": [], "resource": "mcp"}

    def invoke(self, view: View, x: dict, job: dict) -> dict:
        req = job["req"]
        if req["op"] == "list":
            [r] = A.mcp_session(x["command"], [{"method": "tools/list", "params": {}}], None)
            return P.ok({"tools": [t["name"] for t in r.get("result", {}).get("tools", [])]})
        secret = A.vault_resolve(req.get("cred"), x["resource"])
        if secret is None:
            return P.refused("bad_credential")
        [r] = A.mcp_session(x["command"], [{"method": "tools/call", "params": {
            "name": req.get("operation"), "arguments": req.get("input", {}),
            "_meta": {"idempotencyKey": self.idempotency_key(job)}}}], secret)
        if "error" in r or r.get("result", {}).get("isError"):
            return P.refused("tool_error")
        return P.ok({"content": [c.get("text") for c in r["result"].get("content", [])]})


class Auth(ToolService):
    """Credential mediation (SEL9): ends bound to a principal, made only by the service
    (``session`` through an admin end, ``derive`` through a bound end); ``acquireCredential``
    answers a credential reference ι, never the secret (H_cred), under ``Allow``."""

    type = "std.auth"
    EFFECTS = {"session": "bind", "derive": "bind", "acquireCredential": "idempotent"}
    FIELDS = {**ToolService.FIELDS, "admins": [], "bound": []}

    def principal(self, x: dict, via: P.Ref) -> str | None:
        return next((b[1] for b in x["bound"] if b[0] == via), None)

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        req = job["req"]
        if self.entry(x, job["via"], job["key"]) is None and self.EFFECTS[req["op"]] == "bind":
            if req["op"] == "session":
                principal = req.get("principal") if job["via"] in x["admins"] else None
            else:
                principal = self.principal(x, job["via"])
            if not isinstance(principal, str) or not owned(view, job["via"]):
                return self.answer(view, x, job, P.refused("not_allowed"))
            return _issue_end(self, view, x, job, "bound", [principal])
        return super().serve(view, x, job)

    def invoke(self, view: View, x: dict, job: dict) -> dict:
        principal = self.principal(x, job["via"])
        resource = job["req"].get("resource")
        if principal is None or not isinstance(resource, str):
            return P.refused("unbound")
        if not A.allow(principal, "credential:" + resource):
            return P.refused("denied")
        try:
            return P.ok({"cred": A.vault_issue(resource, principal)})
        except KeyError:
            return P.refused("unknown_resource")


class UserInteraction(ToolService):
    """A question to the session's user (SEL10). The intent commit allocates the request's identity
    ι: a channel made by ``dup`` across the end toward the User executor, which therefore receives
    the far end; the prompt is written on ι. A response read through ι resolves the call once;
    later responses and responses through any other end change nothing."""

    type = "std.ui"
    EFFECTS = {"ask": "interaction"}
    FIELDS = {**ToolService.FIELDS, "parent": None, "ids": []}

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        if self.entry(x, job["via"], job["key"]) is not None:
            return super().serve(view, x, job)
        q = job["req"].get("question")
        if not isinstance(q, str) or not owned(view, x["parent"]):
            return self.answer(view, x, job, P.refused("bad_request"))
        made: dict = {}

        def fragment(ex):
            g = ex.dup(P.ep(x["parent"]))
            made["g"] = g
            ex.send(g, P.payload({"p": "prompt", "question": q}))

        def state(ex):
            entry = {"via": job["via"], "key": job["key"], "req": job["req"], "st": "intent", "out": None,
                     "x": None, "iota": P.ref(made["g"])}
            return {**x, "record": [*x["record"], entry], "ids": [*x["ids"], P.ref(made["g"])]}

        return Transition(StateAfter(state), fragment)

    def step(self, view: View, x: dict) -> Transition | None:
        return None  # intents are resolved by responses only

    def on_message(self, view: View, x: dict, via: P.Ref, m: dict) -> dict:
        if m.get("p") != "respond" or via not in x["ids"]:
            return x
        for i, e in enumerate(x["record"]):
            if e.get("iota") == via and e["st"] == "intent":
                out = P.ok({"answer": m.get("answer"), "by": m.get("principal")})
                x["record"] = [*x["record"][:i], {**e, "st": "done", "out": out}, *x["record"][i + 1:]]
                x["work"] = [*x["work"], {"via": e["via"], "key": e["key"], "req": e["req"], "out": out}]
        return x

    def invoke(self, view: View, x: dict, job: dict) -> Any:
        raise AssertionError("not invoked")
