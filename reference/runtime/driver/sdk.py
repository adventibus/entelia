"""The canonical agent SDK (white paper §12.1, spec/sdk/agent-sdk.md), reference implementation.

One call, one transaction: a state function changes `x.data` and records requests; on return the SDK yields exactly
((S', D'), Req*) — or None (rest). Handlers get the same `x` without request methods and are admitted on return.
"""
import copy, json
from kernel import canon

CREATING = {"ask", "spawn", "send", "grant", "forward", "resolve", "emit", "withdraw"}   # M3


def principal_of(x):
    return {"exec": x}


def parent_of(x):
    return {"user": x["user"]} if len(x["path"]) <= 1 else {"exec": {"user": x["user"], "path": x["path"][:-1]}}


def child_of(p, n):
    if "user" in p:
        return {"user": p["user"], "path": [n]}
    return {"user": p["exec"]["user"], "path": p["exec"]["path"] + [n]}


def ix_key(u):
    return canon(u)


class ProgramError(Exception):
    pass


class Ref:
    """What x.observe returns."""
    def __init__(self, status, outcome=None, value=None):
        self.status, self.outcome, self.value = status, outcome, value

    ready = property(lambda s: s.status == "ready")
    live = property(lambda s: s.status == "live")
    ok = property(lambda s: s.outcome == "ok")


class X:
    """The evaluation input (the view) and, for state functions, the request recorder."""

    def __init__(self, view, env, state, data, handler=False):
        self.id, self.life, self.env = view["id"], view["life"], env
        self._view, self.state, self._to = view, state, state
        self.data = copy.deepcopy(data)
        self._data0 = canon(data)
        self._reqs, self._next, self._handler = [], view["next"], handler
        self._defer = False
        self._used = set()
        self.config = env.get("config", {})
        self.bindings = env.get("bindings", {})
        self.parent = parent_of(view["id"])
        self.rights = view.get("rights", [])                      # M4: the SendRefs held, read-only

    # --- view
    def observe(self, u):
        for k, s in self._view["pout"]:
            if ix_key(k) == ix_key(u):
                dec = lambda v: None if v is None else json.loads(v)
                if "live" in s:
                    return Ref("live", value=dec(s["live"]))
                return Ref("ready", s["ready"]["outcome"], dec(s["ready"]["value"]))
        return Ref("absent")

    def ready(self):
        return [k for k, s in self._view["pout"] if "ready" in s]

    def held(self):
        return list(self._view["pin"])

    # --- request recording
    def _req(self, op, **kw):
        if self._handler:
            raise ProgramError("handlers cannot request")
        # lifecycle guards exactly as applyReq: ask, spawn, send (and control), beginEnd need Active; the others need
        # only a receiving execution (Active, Stopped, Ending); consume needs Active or Ending
        if self.life != "active" and op in ("ask", "spawn", "send", "beginEnd"):
            raise ProgramError(f"{op} while {self.life}")
        r = dict(op=op, **{k: v for k, v in kw.items() if v is not None})
        self._reqs.append(r)
        if op in CREATING:
            n = self._next
            self._next += 1
            return {"owner": principal_of(self.id), "n": n}
        return None

    @staticmethod
    def _body(v):
        return None if v is None else canon(v)

    def invoke(self, binding, args, caps=None, config=None):
        """Spawn through a binding. The intent states the capabilities requested (by default, written out: the invoker's
        own) and the configuration overrides; the Core never fills them in."""
        key = self.bindings[binding] if isinstance(binding, str) else binding
        d = self.env["registry"][key]
        caps = list(self.env["caps"]) if caps is None else list(caps)
        return self._req("spawn", kind=d["kind"], intent=canon({"def": key, "args": args, "caps": caps, "config": config or {}}))

    def ask(self, to, body):
        return self._req("ask", to=to, body=self._body(body))

    def send(self, to, body):
        return self._req("send", to=to, body=self._body(body))

    def control(self, to, signal):
        return self._req("send", to=to, control=signal)

    def grant(self, holder, to, right="msg"):
        return self._req("grant", holder=holder, to=to, right=right)

    def _held(self, ref):
        if ref not in self._view["pin"]:
            raise ProgramError(f"not a held EventRef: {ref}")

    def resolve(self, ref, outcome, value=None):
        self._held(ref)
        self._once(ref)
        return self._req("resolve", ref=ref, outcome=outcome, value=self._body(value))

    def forward(self, ref, to):
        self._held(ref)
        self._once(ref)
        return self._req("forward", ref=ref, to=to)

    def emit(self, ref, body):
        self._held(ref)
        return self._req("emit", ref=ref, body=self._body(body))

    def withdraw(self, ref):
        if ref["owner"] != principal_of(self.id) or not self.observe(ref).live:
            raise ProgramError(f"withdraw of a ref that is not our live request: {ref}")
        self._once(ref)
        return self._req("withdraw", ref=ref)

    def consume(self, ref):
        r = self.observe(ref)
        if not r.ready:
            raise ProgramError(f"consume of a ref not ready: {ref}")
        self._once(ref)
        self._req("consume", ref=ref)
        return r

    def kill(self, exec_id):
        self._req("kill", exec=exec_id)

    def end(self, outcome, value=None):
        if self.life != "active":
            raise ProgramError(f"end while {self.life}")
        self.data["__result__"] = value
        self._req("beginEnd", outcome=outcome)

    def goto(self, s):
        self._to = s

    def defer(self):
        self._defer = True

    def _once(self, ref):
        k = ix_key(ref)
        if k in self._used:
            raise ProgramError(f"ref used twice in one batch: {ref}")
        self._used.add(k)

    # --- the result
    def result(self):
        if self._handler:
            return "defer" if self._defer else ("admit", self._to, self.data)
        if not self._reqs and self._to == self.state and canon(self.data) == self._data0:
            return None
        return (self._to, self.data, self._reqs)


class Agent:
    def __init__(self, name, initial_state, init=None, mode_of=None):
        self.name, self.initial_state = name, initial_state
        self.init = init or (lambda env, args: {})
        self.states, self.handlers = {}, {}
        self.prelude = None
        self.ending = None
        self.data_schema = None          # (state, data) -> list of errors; checked on every result

    def state(self, name, to=None):
        def deco(f):
            self.states[name] = (f, to)
            return f
        return deco

    def handler(self, type_, states=None, to=None):
        def deco(f):
            self.handlers[type_] = (f, states, to)
            return f
        return deco

    def set_prelude(self, f):
        self.prelude = f
        return f

    def set_ending(self, f):
        self.ending = f
        return f

    # --- evaluation (pure functions of the view)
    def evaluate(self, view, env, state, data):
        x = X(view, env, state, data)
        if isinstance(view["life"], dict) and "ending" in view["life"]:
            if self.ending:
                self.ending(x)
            return x.result()
        if view["life"] != "active":
            return None
        if self.prelude:
            self.prelude(x)
            r = x.result()
            if r is not None:
                return self._check(state, r)
        x = X(view, env, state, data)
        f, _ = self.states[state]
        f(x)
        return self._check(state, x.result())

    def _schema(self, to, data):
        if self.data_schema:
            errs = self.data_schema(to, data)
            if errs:
                raise ProgramError(f"data invalid in {to}: {errs}")

    def _check(self, state, r):
        if r is None:
            return None
        to = r[0]
        self._schema(to, r[1])
        _, allowed = self.states[state]
        if allowed is not None and to != state and to not in allowed:
            raise ProgramError(f"undeclared edge {state} -> {to}")
        return r

    def declares(self, body):
        return isinstance(body, dict) and body.get("type") in self.handlers

    def handle(self, view, env, state, data, event, body):
        f, states, to = self.handlers[body["type"]]
        if states is not None and state not in states:
            return "defer"
        x = X(view, env, state, data, handler=True)
        f(x, event, body)
        r = x.result()
        if r != "defer":
            self._schema(r[1], r[2])
        if r != "defer" and r[1] != state and r[1] not in ([to] if isinstance(to, str) else (to or [])):
            raise ProgramError(f"undeclared handler edge {state} -> {r[1]} for {body['type']}")   # R_h
        return r

    def result(self, data):
        return data.get("__result__")
