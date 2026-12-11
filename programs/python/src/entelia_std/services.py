"""The standard services (SEL10–SEL12, SEL15, SEL16; docs/spec/programs.md §9–§12): Model,
Workspace, Sandbox, MCP, Auth and User Interaction. Each is a Tool (``ToolService``) whose external
part is an adapter (``adapters``).
"""

from __future__ import annotations

from typing import Any

from entelia import Endpoint, handle

from . import adapters as A
from . import protocol as P
from .tool import ToolService, ToolState


class ModelState(ToolState):
    script: str = "echo"


class Model(ToolService):
    """Inference (SEL16): read-only, invoked in the reading commit."""

    type = "std.model"
    State = ModelState
    EFFECTS = {"infer": "read"}

    def invoke(self, s: ModelState, job: dict) -> dict:
        transcript = job["req"].get("transcript")
        if not isinstance(transcript, list):
            return P.refused("bad_request")
        if s.script == "claude":
            return P.ok(A.claude_model(transcript))
        return P.ok(A.scripted_model(s.script, transcript))


class WorkspaceState(ToolState):
    root: str = ""
    scopes: list[list] = []  # [end, prefix, mode]


class Workspace(ToolService):
    """Scoped file storage (SEL11). Every end the service reads through has a recorded scope
    ``[end, prefix, mode]`` or none (fail-closed: nothing is done for it). New scoped ends are made
    only by the service itself (``narrow``, ``derive``)."""

    type = "std.workspace"
    State = WorkspaceState
    EFFECTS = {"read": "read", "list": "read", "stat": "read", "attach": "read",
               "write": "idempotent", "narrow": "scope", "derive": "scope"}

    @staticmethod
    def scope(s: WorkspaceState, via: P.Ref) -> list | None:
        return next((k for k in s.scopes if k[0] == via), None)

    def serve(self, tx: Any, job: dict) -> None:
        req = job["req"]
        if self.EFFECTS[req["op"]] != "scope" or self.recorded(tx.state, job) is not None:
            return super().serve(tx, job)
        s = self.scope(tx.state, job["via"])
        if s is None:
            return self.answer(tx, job, P.refused("no_scope"))
        prefix, mode = s[1], s[2]
        if req["op"] == "narrow":
            prefix = A.norm(req.get("prefix"))
            mode = req.get("mode", s[2])
            if prefix is None or not A.within(prefix, s[1]) or mode not in ("r", "rw") \
                    or (mode == "rw" and s[2] != "rw"):
                return self.answer(tx, job, P.refused("beyond_scope"))
        if tx.owns(P.ep(job["via"])):
            self.issue_end(tx, job, tx.state.scopes, [prefix, mode])

    def invoke(self, s: WorkspaceState, job: dict) -> dict:
        req = job["req"]
        scope = self.scope(s, job["via"])
        if scope is None:
            return P.refused("no_scope")
        _, prefix, mode = scope
        if req["op"] == "attach":  # a credential within the scope (H_K, SEL12)
            return P.ok({"root": s.root, "prefix": prefix, "mode": mode})
        path = A.norm(req.get("path"))
        if path is None or not A.within(path, prefix):
            return P.refused("out_of_scope")
        if req["op"] == "read":
            text = A.storage_read(s.root, path)
            return P.ok({"text": text}) if text is not None else P.refused("not_found")
        if req["op"] in ("list", "stat"):
            return P.ok({"names": A.storage_list(s.root, path)})
        if mode != "rw":
            return P.refused("read_only")
        text = req.get("text")
        if not isinstance(text, str):
            return P.refused("bad_request")
        A.storage_write(s.root, path, text)
        return P.ok()


class SandboxState(ToolState):
    ws: Endpoint | None = None  # the Workspace end it runs over, bound once by its provisioner


class Sandbox(ToolService):
    """Command execution for one authority scope (SEL12), non-repeatable: intent with the right,
    invocation in a later commit under it (H_NR).

    A Sandbox is not shared between sessions. A provider (``std.provider`` allowed ``std.sandbox``)
    makes one per session; its provisioner (the Session Provider) binds it to a Workspace end
    narrowed to the session's principal: ``bind`` through the handover end ``g``, the end
    transferred with the call. Only the provider's spawn end and ``g`` lead to a new Sandbox, so the
    end it is bound to came from its provisioner: no end is told apart by its name, and nobody
    outside the session can reach it once ``g`` is in the session's registry. The first ``bind``
    holds; later ones are refused.

    ``run(argv, dir?)`` attaches the bound end (H_K) and runs over a copy of ``dir`` (a path
    within the bound scope; the whole scope by default)."""

    type = "std.sandbox"
    State = SandboxState
    EFFECTS = {"run": "nonrepeatable", "bind": "bind"}

    def serve(self, tx: Any, job: dict) -> None:
        req, s = job["req"], tx.state
        if "attached" in job:  # the attach reply came: the intent, introduced by this transition
            if self.recorded(s, job) is not None:  # the same call read twice (SEL4 T0)
                return super().serve(tx, {k: job[k] for k in ("via", "key", "req")})
            return self.intend(tx, {k: job[k] for k in ("via", "key", "req")}, attached=job["attached"])
        if self.recorded(s, job) is not None:
            return super().serve(tx, job)
        if req["op"] == "bind":
            ws = req.get("ws")
            if s.ws is not None or not isinstance(ws, dict) or not tx.owns(P.ep(ws)):
                return self.answer(tx, job, P.refused("not_bindable"))
            s.ws = P.ep(ws)
            return self.done(tx, job, P.ok())
        argv, where = req.get("argv"), req.get("dir")
        if not isinstance(argv, list) or not argv or not all(isinstance(a, str) for a in argv) \
                or not (where is None or isinstance(where, str)):
            return self.answer(tx, job, P.refused("bad_request"))
        if s.ws is None or not tx.owns(s.ws):
            return self.answer(tx, job, P.refused("unbound"))
        if self.attaching(s, job):
            return None  # the same call again while its attach is outstanding: answered once
        self.send_call(tx, s.ws, {"op": "attach"}, job=job)

    @staticmethod
    def attaching(s: SandboxState, job: dict) -> bool:
        same = lambda j: j is not None and (j["via"], j["key"]) == (job["via"], job["key"])  # noqa: E731
        return any(same(c.get("job")) for c in s.calls) or any(same(w) for w in s.work if "attached" in w)

    def on_reply(self, c: Any, call: dict, m: P.Reply) -> None:
        """The attach reply is queued as work; the intent is recorded by a transition, never at
        intake: intake and a transition share a commit, and the invocation must come in a commit
        after the one that introduced the intent (H_NR)."""
        job = call.get("job")
        if job is None:
            return
        if P.outcome(m.out) != "ok":
            c.state.work.append({**job, "out": P.refused("attach_failed")})
        else:
            c.state.work.append({**job, "attached": m.out["ok"]})

    def invoke(self, s: ToolState, job: dict) -> dict:
        attached, where = job.get("attached"), job["req"].get("dir")
        if where is not None:  # a part of the bound scope
            where = A.norm(where)
            if attached is None or where is None or not A.within(where, attached["prefix"]):
                return P.refused("out_of_scope")
            attached = {**attached, "prefix": where}
        return P.ok(A.sandbox_run(job["req"]["argv"], attached, tag=[job["via"], job["key"]]))


class McpState(ToolState):
    command: list = []
    resource: str = "mcp"


class Mcp(ToolService):
    """An MCP server's tools as Tool operations (SEL15): ``list`` from ``tools/list``; ``invoke``
    maps one-to-one to ``tools/call`` with the secret a credential reference resolves to, as a
    deduplicated operation: the call's idempotency key travels in ``_meta``."""

    type = "std.mcp"
    State = McpState
    EFFECTS = {"list": "read", "invoke": "deduplicated"}

    def invoke(self, s: McpState, job: dict) -> dict:
        req = job["req"]
        if req["op"] == "list":
            [r] = A.mcp_session(s.command, [{"method": "tools/list", "params": {}}], None)
            return P.ok({"tools": [t["name"] for t in r.get("result", {}).get("tools", [])]})
        secret = A.vault_resolve(req.get("cred"), s.resource)
        if secret is None:
            return P.refused("bad_credential")
        [r] = A.mcp_session(s.command, [{"method": "tools/call", "params": {
            "name": req.get("operation"), "arguments": req.get("input", {}),
            "_meta": {"idempotencyKey": self.idempotency_key(job)}}}], secret)
        if "error" in r or r.get("result", {}).get("isError"):
            return P.refused("tool_error")
        return P.ok({"content": [c.get("text") for c in r["result"].get("content", [])]})


class AuthState(ToolState):
    admins: list[Endpoint] = []
    bound: list[list] = []  # [end, principal]


class Auth(ToolService):
    """Credential mediation (SEL9): ends bound to a principal, made only by the service
    (``session`` through an admin end, ``derive`` through a bound end); ``acquireCredential``
    answers a credential reference ι, never the secret (H_cred), under ``Allow``."""

    type = "std.auth"
    State = AuthState
    EFFECTS = {"session": "bind", "derive": "bind", "acquireCredential": "idempotent"}

    @staticmethod
    def principal(s: AuthState, via: P.Ref) -> str | None:
        return next((b[1] for b in s.bound if b[0] == via), None)

    def serve(self, tx: Any, job: dict) -> None:
        req = job["req"]
        if self.EFFECTS[req["op"]] != "bind" or self.recorded(tx.state, job) is not None:
            return super().serve(tx, job)
        via = P.ep(job["via"])
        if req["op"] == "session":
            principal = req.get("principal") if via in tx.state.admins else None
        else:
            principal = self.principal(tx.state, job["via"])
        if not isinstance(principal, str) or not tx.owns(via):
            return self.answer(tx, job, P.refused("not_allowed"))
        self.issue_end(tx, job, tx.state.bound, [principal])

    def invoke(self, s: AuthState, job: dict) -> dict:
        principal = self.principal(s, job["via"])
        resource = job["req"].get("resource")
        if principal is None or not isinstance(resource, str):
            return P.refused("unbound")
        if not A.allow(principal, "credential:" + resource):
            return P.refused("denied")
        try:
            return P.ok({"cred": A.vault_issue(resource, principal)})
        except KeyError:
            return P.refused("unknown_resource")


class InteractionState(ToolState):
    parent: Endpoint | None = None  # the end toward the User executor
    ids: list[Endpoint] = []  # every ι made, never reused


class UserInteraction(ToolService):
    """A question to the session's user (SEL10). The intent commit allocates the request's identity
    ι: a channel made by ``dup`` across the end toward the User executor, which therefore receives
    the far end; the prompt is written on ι. A response read through ι resolves the call once;
    later responses and responses through any other end change nothing."""

    type = "std.ui"
    State = InteractionState
    EFFECTS = {"ask": "interaction"}

    def serve(self, tx: Any, job: dict) -> None:
        if self.recorded(tx.state, job) is not None:
            return super().serve(tx, job)
        question = job["req"].get("question")
        if not isinstance(question, str) or not tx.owns(tx.state.parent):
            return self.answer(tx, job, P.refused("bad_request"))
        iota = tx.dup(tx.state.parent)
        tx.send(iota, P.Prompt(question))
        tx.state.record.append({"via": job["via"], "key": job["key"], "req": job["req"], "st": "intent",
                                "out": None, "x": None, "iota": P.ref(iota)})
        tx.state.ids.append(iota)

    def invoke_intent(self, tx: Any) -> None:
        """Not a transition here: an intent is resolved by its response only."""
        raise AssertionError("not a transition of std.ui")

    @handle(P.Respond, when=lambda c, m: c.via in c.state.ids)
    def take_response(self, c: Any, m: P.Respond) -> None:
        for e in c.state.record:
            if e.get("iota") == P.ref(c.via) and e["st"] == "intent":
                out = P.ok({"answer": m.answer, "by": m.principal})
                e["st"], e["out"] = "done", out
                c.state.work.append({"via": e["via"], "key": e["key"], "req": e["req"], "out": out})

    def invoke(self, s: ToolState, job: dict) -> Any:
        raise AssertionError("not invoked")
