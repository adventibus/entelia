"""Session Provider and User executor (SEL7, SEL9; docs/spec/programs.md §8).

**Session Provider** (exposed, alias ``sessions``): takes ``createSession`` inputs, verifies the
ingress assertion (VerifiedAuth) and ``Allow(principal, createSession)``, obtains a Workspace end
narrowed to the principal's directory and an Auth end bound to the principal (keyed calls), then in
one commit creates the session ``(R, U, UI)``:

- ``R``: a registry whose table holds exactly the names the principal is allowed (TableGranted),
  every entry an endpoint made for this session;
- ``U``: the User executor, which holds ``e⁺`` toward ``R`` (``R`` keeps ``e⁻``) and the end toward
  the session's User Interaction service;
- ``UI``: the session's User Interaction service.

The Session Provider keeps none of the session's ends. The assertion is verified, never committed.

**User executor** ``U`` (exposed by its Worker as ``session.<id>``): ingress record I0–I4 keyed by
the client's key; a request is committed only if BoundAuthorized: the assertion verifies to a
principal ``u``, ``Allow(u, session:<op>)`` holds, and ``u`` is ``U``'s principal or holds a recorded
delegation covering the operation (delegations are added only by the principal's admitted
``delegate`` request); a task is dispatched to a new Agent whose environment is a new end to ``R``;
prompts of the session's questions are kept for the user, each named by its channel ι (never
reused, so a stale response after a restore names no prompt and is refused); a response goes
through ι, carrying the responder. Everything a user may see is in ``U``'s committed data (K4 egress, SEL21.4).
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any

from entelia.program import NOT_DECODED, StateAfter, Transition
from entelia.wire import View

from . import adapters as A
from . import protocol as P
from .agent import Agent
from .base import Std, owned, spawn_named
from .registry import Registry
from .services import UserInteraction

SESSION_ID = re.compile(r"^[a-z0-9]{8,32}$")
NAMES = ("model", "workspace", "sandbox", "mcp", "auth", "ui")


def _json_input(body: bytes) -> Any:
    try:
        v = json.loads(body)
    except (ValueError, UnicodeDecodeError):
        return NOT_DECODED
    return v if isinstance(v, dict) and isinstance(v.get("op"), str) else NOT_DECODED


def digest(req: dict) -> str:
    return hashlib.sha256(json.dumps({k: v for k, v in req.items() if k != "assertion"},
                                     sort_keys=True).encode()).hexdigest()


class SessionProvider(Std):
    type = "std.sessions"
    exposed = True

    @staticmethod
    def alias_of(x: Any) -> str | None:
        return "sessions"  # bound by its Worker when created at run time (user-api.md §2.2)
    FIELDS = {"grants": {}, "sessions": {}, "pending": {}, "refused": 0}
    uses_env = False

    def decode_input(self, body: bytes) -> Any:
        return _json_input(body)

    def on_input(self, view: View, x: dict, value: Any, input_id: int) -> dict:
        sid = value.get("session")
        claims = A.verify_assertion(value.get("assertion"), "sessions")
        if value.get("op") != "createSession" or claims is None or not isinstance(sid, str) \
                or not SESSION_ID.match(sid) or sid in x["sessions"]:
            x["refused"] += 1
            return x
        sub = claims["sub"]
        if not A.allow(sub, "createSession"):
            x["sessions"][sid] = {"status": "denied", "principal": sub}
            return x
        x["sessions"][sid] = {"status": "pending", "principal": sub}
        x["pending"][sid] = {"principal": sub, "asked": False, "workspace": None, "auth": None}
        return x

    def step(self, view: View, x: dict) -> Transition | None:
        for sid, p in x["pending"].items():
            if not p["asked"]:
                return self.ask(view, x, sid, p)
            if p["workspace"] is not None and p["auth"] is not None:
                return self.create(view, x, sid, p)
        return None

    def ask(self, view: View, x: dict, sid: str, p: dict) -> Transition:
        y = {**x, "pending": {**x["pending"], sid: {**p, "asked": True}}}
        ws_req = {"op": "narrow", "prefix": f"/users/{p['principal']}", "mode": "rw"}
        auth_req = {"op": "session", "principal": p["principal"]}
        y, k1 = self.new_call(y, x["grants"]["workspace"], ws_req, session=sid, what="workspace")
        y, k2 = self.new_call(y, x["grants"]["auth"], auth_req, session=sid, what="auth")

        def fragment(ex):
            self.write_call(ex, x["grants"]["workspace"], k1, ws_req)
            self.write_call(ex, x["grants"]["auth"], k2, auth_req)

        return Transition(y, fragment)

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        sid = call.get("session")
        if sid not in x["pending"]:
            return x
        if P.outcome(m) != "ok" or not owned(view, m["out"]["ok"].get("ep")):
            x["pending"].pop(sid)
            x["sessions"][sid]["status"] = "failed"
            return x
        x["pending"][sid][call["what"]] = m["out"]["ok"]["ep"]
        return x

    def create(self, view: View, x: dict, sid: str, p: dict) -> Transition:
        principal = p["principal"]
        allowed = [n for n in NAMES if A.allow(principal, "use:" + n)]
        grants = x["grants"]
        pending = {k: v for k, v in x["pending"].items() if k != sid}
        y = {**x, "pending": pending, "sessions": {**x["sessions"], sid: {"status": "created", "principal": principal}}}

        def fragment(ex):
            q_ui = spawn_named(ex, UserInteraction, lambda e: UserInteraction().initial(parent=P.ref(e.dual)))
            table, moved = [], []
            for name in allowed:
                if name in ("workspace", "auth"):
                    table.append([name, p[name], "derive"])
                    moved.append(p[name])
                    continue
                f = ex.dup(q_ui if name == "ui" else P.ep(grants[name]))
                table.append([name, P.ref(f), "dup"])
                moved.append(P.ref(f))
            q_r = spawn_named(ex, Registry, lambda e: Registry().initial(D=table))
            for e in moved:
                ex.xfer(P.ep(e), q_r)
            for name in ("workspace", "auth"):  # an end not granted is given back to its service
                if name not in allowed:
                    ex.xfer(P.ep(p[name]), P.ep(p[name]))
            q_u = spawn_named(ex, UserSession, lambda e: UserSession().initial(
                principal=principal, session=sid, alias=f"session.{sid}", r=P.ref(q_r), ui=P.ref(q_ui)))
            ex.xfer(q_r, q_u)
            ex.xfer(q_ui, q_u)
            ex.xfer(q_u, q_u)

        return Transition(y, fragment)


DELEGABLE = ("task", "respond")  # the requests a delegation may cover (its scope σ)


def admitted(x: dict, claims: dict | None, op: Any) -> str | None:
    """``BoundAuthorized_{u0,Del}`` (SEL7.3): the principal ``u`` the assertion authenticates
    (``Auth(k) = (u, c)``), if ``Allow(u, c, q)`` and either ``u = u0`` or a recorded delegation
    ``(u, σ)`` covers ``q``; else ``None``. ``q`` is the request's operation, and ``Allow`` is asked
    for the action ``session:<op>``."""
    if claims is None or not isinstance(op, str):
        return None
    u = claims["sub"]
    if not A.allow(u, f"session:{op}"):
        return None
    if u == x["principal"] or any(d == u and op in scope for d, scope in x["delegations"]):
        return u
    return None


def prompt_id(iota: P.Ref) -> str:
    """A prompt's external identity: the name of its channel ι, allocated once and never again,
    restores included (CEM G3), so no later prompt can take it."""
    (kind, parts), = iota["chan"].items()
    return ".".join([kind, *map(str, parts if isinstance(parts, list) else [parts])])


class UserSession(Std):
    type = "std.session"
    exposed = True
    FIELDS = {"principal": "", "session": "", "alias": "", "r": None, "ui": None, "delegations": [],
              "requests": {}, "conflicts": [], "prompts": [], "refused": 0}
    uses_env = False

    @staticmethod
    def alias_of(x: Any) -> str | None:
        return x.get("alias") if isinstance(x, dict) else None

    def decode_input(self, body: bytes) -> Any:
        return _json_input(body)

    def on_input(self, view: View, x: dict, value: Any, input_id: int) -> dict:
        key = value.get("key")
        u = admitted(x, A.verify_assertion(value.get("assertion"), x["alias"]), value.get("op"))
        if u is None or not isinstance(key, str) or not P.is_key(key):
            x["refused"] += 1  # not BoundAuthorized: nothing of it is committed but the count
            return x
        d = digest(value)
        if key in x["requests"]:  # I2: a retry changes nothing; a different request is a conflict
            if x["requests"][key]["digest"] != d and key not in x["conflicts"]:
                x["conflicts"] = [*x["conflicts"], key]
            return x
        op = value["op"]
        entry = {"op": op, "by": u, "digest": d, "out": None}
        prompt = next((i for i, p in enumerate(x["prompts"]) if prompt_id(p["iota"]) == value.get("prompt")), None)
        if op == "task" and isinstance(value.get("text"), str):
            x["requests"][key] = {**entry, "text": value["text"], "status": "accepted"}
        elif op == "respond" and prompt is not None and x["prompts"][prompt]["answer"] is None:
            x["prompts"][prompt] = {**x["prompts"][prompt], "answer": value.get("answer"), "by": u}
            x["requests"][key] = {**entry, "prompt": value["prompt"], "status": "accepted"}
        elif op == "respond":  # not in the record (e.g. dropped by a restore), or already answered
            x["requests"][key] = {**entry, "status": "done", "out": P.refused("unknown_prompt")}
        elif op == "delegate" and u == x["principal"] and isinstance(value.get("to"), str) \
                and isinstance(value.get("scope"), list) and value["scope"] \
                and all(q in DELEGABLE for q in value["scope"]):
            # I4: a delegation is added only by the admitted input whose decision it is
            x["delegations"] = [*x["delegations"], [value["to"], sorted(set(value["scope"]))]]
            x["requests"][key] = {**entry, "status": "done", "out": P.ok()}
        else:
            x["requests"][key] = {**entry, "status": "done", "out": P.refused("bad_request")}
        return x

    def on_message(self, view: View, x: dict, via: P.Ref, m: dict) -> dict:
        if m.get("p") == "prompt" and isinstance(m.get("question"), str) \
                and all(p["iota"] != via for p in x["prompts"]):
            x["prompts"] = [*x["prompts"], {"iota": via, "question": m["question"], "answer": None}]
        return x

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        key = call.get("request")
        if key in x["requests"]:
            x["requests"][key] = {**x["requests"][key], "status": "done", "out": m["out"]}
        return x

    def step(self, view: View, x: dict) -> Transition | None:
        for key, r in x["requests"].items():
            if r["status"] != "accepted":
                continue
            if r["op"] == "task":
                return self.dispatch(view, x, key, r)
            if r["op"] == "respond":
                prompt = next(p for p in x["prompts"] if prompt_id(p["iota"]) == r["prompt"])
                y = {**x, "requests": {**x["requests"], key: {**r, "status": "done", "out": P.ok()}}}
                if not owned(view, prompt["iota"]):
                    return Transition(y)
                msg = {"p": "respond", "answer": prompt["answer"], "principal": r["by"]}
                return Transition(y, lambda ex: ex.send(P.ep(prompt["iota"]), P.payload(msg)))
        return None

    def dispatch(self, view: View, x: dict, key: str, r: dict) -> Transition | None:
        if not owned(view, x["r"]):
            return None
        req = {"op": "task", "text": r["text"]}
        made: dict = {}

        def fragment(ex):
            f = ex.dup(P.ep(x["r"]))
            q_a = spawn_named(ex, Agent, lambda e: Agent().initial(env=P.endpoint_env(P.ref(f))))
            ex.xfer(f, q_a)
            made["q"] = P.ref(q_a)
            self.write_call(ex, made["q"], x["ctr"], req)

        def state(ex):
            y = {**x, "requests": {**x["requests"], key: {**r, "status": "dispatched"}}}
            return self.new_call(y, made["q"], req, request=key)[0]

        return Transition(StateAfter(state), fragment)
