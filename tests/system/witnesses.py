"""The semantic witnesses of ``docs/spec/core-realization.md`` §3: test-only Standard Programs that
realize Core's roles (Entelia-Core C4–C7, C11.1) on the real infrastructure. Their message
contract is §4's; it is non-normative and fixes no production protocol.

Every witness is a Standard Program (C9) written as functions on the raw level (``functional.py``). Its state is a map;
endpoint references in it and in messages are ``Endpoint.to_json()`` values, actual names under
CanonicalNames (K3.2). A RegistryRef (C6.0) is ``["self"]``, ``["endpoint", ref]``,
``["pending", ref]``, or ``None`` before the creating commit sets it.

- ``User`` (C11.1): external items ``["send", r]`` and ``["regVia", n, ref]`` become requests on
  ``e₀⁺``; channel events leave its state unchanged, and what it reads is reported as External API
  outputs after the commit (``UserProgram``, the Level 1 wrapper). It never rests.
- ``Registry`` (C5.1): entries ``D``, reserved ``res``, accepted work ``Q``, ``Allow`` (``admin``:
  the endpoints that may create, register and unregister; ``None``: any), ``Prov`` (``kinds``).
  ``Allow`` is evaluated at intake; a request it does not accept is queued only to be refused.
  The effect conditions are evaluated by the transition, one job per commit, as the Lean witness
  (``Witness/GenericRegistry.lean`` ``Transition``). Root is the instance with ``admin = res = [e₀⁻]`` and ``Self``.
- ``Provider`` (C4.1): ``prov(k)`` through any owned endpoint, or as external input (``ρ = ext``);
  ``blocked`` kinds are not accepted at intake (read and dropped); a kind not in ``kinds``, or
  past its ``limit``, is refused by the transition with a written ``refused``.
- ``Requester`` and ``Leaf``: a plan of actions run one per commit (C6.4: lookup, request,
  handover, delivery by one of C6.1's four rows, use), waiting for each answer; the Leaf also
  serves ``["echo", v]`` with ``["re", v, count]``. Every witness accepts an environment by C6.1's
  acceptance clause.

Provisioning (by a registry's Create, its ordinary provisioning, or a provider) is one commit of
C4.1's shape: ``comp; spawn`` (the spawn end ``q`` kept), for each grant ``k`` ``dup`` across ``k``
then ``xfer`` of the new end over ``q``, and for a channel request ``dup`` across ``q`` then
``xfer`` of the new end ``g`` over ``ρ`` and the answer ``["ok", m, [g]]``.
"""

from __future__ import annotations

import copy
import time
from typing import Any

from entelia import codec, raw
from entelia.errors import ProgramError
from entelia.execution import Execution
from entelia.wire import Alloc, Endpoint, Init, Payload, View
from entelia.worker import current

from functional import NOT_DECODED, ChannelEvent, ExternalEvent, Functional, Transition, build

USER, REGISTRY, PROVIDER, REQUESTER, LEAF = "w.user", "w.registry", "w.provider", "w.requester", "w.leaf"
E0_PLUS, E0_MINUS = Endpoint(Init(0), "+"), Endpoint(Init(0), "-")


# ---- messages and references -----------------------------------------------------------------------


def msg(value: Any) -> Payload:
    """One message: the deterministic encoding of ``value`` (sdk.md §2)."""
    return Payload([codec.encode(value)])


def value_of(p: Payload) -> Any:
    """The value of a one-message payload, or ``None``."""
    items = p.items()
    if len(items) != 1 or items[0][1] != 1:
        return None
    try:
        return codec.decode(items[0][0])
    except codec.EncodingError:
        return None


def ref(ep: Endpoint) -> dict:
    return ep.to_json()


def ep(r: Any) -> Endpoint | None:
    try:
        return Endpoint.from_json(r)
    except (KeyError, TypeError, ValueError):
        return None


def at(ex: Execution, i: int, sign: str = "+") -> Endpoint:
    """The endpoint of the channel allocated at step position ``i`` of this execution (K3.2)."""
    return Endpoint(Alloc(ex.x, ex.n, i), sign)


def env_kind(env: Any) -> str:
    return "none" if env is None else env[0]


def env_ok(env: Any) -> bool:
    return env is None or env == ["self"] or (
        isinstance(env, list) and len(env) == 2 and env[0] in ("endpoint", "pending") and ep(env[1]) is not None)


def owned(view: View, r: Any) -> bool:
    e = ep(r)
    return e is not None and e in view.endpoints


# ---- the base: environment, plan, answers ----------------------------------------------------------


class Witness(Functional):
    """A witness's common part. State keys: ``env`` (RegistryRef), ``slots`` (name → ref),
    ``plan`` (actions left; the head is the current one), ``wait`` (``[request, ref]``: the
    answer awaited through ``ref``), ``log`` (answers and notable events), ``out`` (service
    replies to write), ``served``."""

    KEYS = {"env", "slots", "plan", "wait", "log", "out", "served"}
    serves = False
    # control: the RegistryRef's kind; only the acceptance handler changes it (C6.1).
    handler_graph = {("pending", "endpoint")}

    @classmethod
    def base(cls, plan: list | None = None, env: Any = None, slots: dict | None = None) -> dict:
        return {"env": env, "slots": dict(slots or {}), "plan": list(plan or []), "wait": None,
                "log": [], "out": [], "served": 0}

    def decode(self, v):
        return v if isinstance(v, dict) and self.KEYS <= set(v) else NOT_DECODED

    def control(self, x):
        return env_kind(x["env"])

    def is_initial(self, x):
        return x["wait"] is None and x["log"] == [] and x["out"] == [] and x["served"] == 0

    def invariant(self, x):
        return (env_ok(x["env"]) and all(ep(r) is not None for r in x["slots"].values())
                and (x["wait"] is None or ep(x["wait"][1]) is not None))

    def rest(self, view, x):
        # waits for a channel message: a pending child may rest (C6.1); ``"rests": False`` keeps an
        # executor executable (it releases instead), for a test that acquires it by name
        return x.get("rests", True)

    # -- intake --

    def handle(self, view, x, event):
        if isinstance(event, ExternalEvent):
            return self.external(view, x, event)
        v, via = value_of(event.value), ref(event.ep)
        if not isinstance(v, list) or not v:
            return x
        if v[0] in ("ok", "refused") and len(v) >= 2 and x["wait"] == [v[1], via]:
            return self.answered(x, v)
        if v[0] == "env" and len(v) == 2:
            return self.accept_env(view, x, event.ep, v[1])
        if v == ["stop"]:  # X2: delivered; the receiver's policy decides (``on_stop``: its ending plan)
            y = {**x, "log": [*x["log"], ["stop", via]]}
            return {**y, "plan": x["on_stop"], "wait": None} if x.get("on_stop") else y
        if v[0] == "re" and len(v) == 3 and x["wait"] == [["echo", v[1]], via]:
            return {**x, "wait": None, "plan": x["plan"][1:], "log": [*x["log"], v]}
        if v[0] == "echo" and len(v) == 2 and self.serves:
            return {**x, "out": [*x["out"], [via, v[1]]]}
        if v[0] == "slot" and len(v) == 3 and isinstance(v[1], str) and owned(view, v[2]):
            # a peer names an endpoint it handed over in the same commit (C3.3): kept as a slot
            return {**x, "slots": {**x["slots"], v[1]: v[2]}, "log": [*x["log"], v]}
        if v[0] == "forward" and len(v) == 3:  # scenario 3's policy message: kept as a slot
            return {**x, "slots": {**x["slots"], f"fwd:{v[1]}": v[2]}, "log": [*x["log"], v]}
        return self.request(view, x, event.ep, v)

    def external(self, view, x, event):
        return x

    def request(self, view, x, p: Endpoint, v: list) -> dict:
        return x  # not a request of this role: read and dropped

    def answered(self, x, v):
        action, slots = x["plan"][0], dict(x["slots"])
        if v[0] == "ok" and len(v) == 3 and action[-1] is not None and isinstance(action[-1], str) and v[2]:
            slots[action[-1]] = v[2][0]
        return {**x, "wait": None, "plan": x["plan"][1:], "slots": slots, "log": [*x["log"], v]}

    def entries(self, x) -> list:
        return []

    def accept_env(self, view, x, h: Endpoint, d: Any) -> dict:
        """C6.1 acceptance: from ``Pending(h)``, an ``env(d)`` read through ``h`` with ``d`` owned
        and not an entry gives ``Endpoint(d)``; from any other RegistryRef nothing changes."""
        if x["env"] != ["pending", ref(h)] or not owned(view, d) or d in [q for _, q in self.entries(x)]:
            return {**x, "log": [*x["log"], ["env-ignored", d]]}
        return self.accepted(x, d)

    def accepted(self, x, d):
        return {**x, "env": ["endpoint", d], "log": [*x["log"], ["env", d]]}

    # -- transitions: work of the role first, then replies, then the plan --

    def transition(self, view, x):
        return self.work(view, x) or self.reply(view, x) or self.observe(view, x) or self.step_plan(view, x)

    def observe(self, view, x):
        """X4.3: a view holding ``d̄`` for ``Endpoint(d)`` shows that persistent access has failed;
        this witness's policy reports it once (X4.4: it is not ended, the rest is its policy)."""
        env = x["env"]
        if env_kind(env) != "endpoint" or x.get("observed") or not owned(view, ep(env[1]).dual.to_json()):
            return None
        return Transition({**x, "observed": True, "log": [*x["log"], ["observed-return", env[1]]]})

    def work(self, view, x) -> Transition | None:
        return None

    def reply(self, view, x):
        if not x["out"]:
            return None
        (via, v), rest = x["out"][0], x["out"][1:]
        if not owned(view, via):
            return Transition({**x, "out": rest})
        served = x["served"] + 1
        return Transition({**x, "out": rest, "served": served},
                          lambda ex: ex.send(ep(via), msg(["re", v, served])))

    def endpoint_of(self, x, slot: str) -> Any:
        if slot == "env":
            return x["env"][1] if env_kind(x["env"]) == "endpoint" else None
        return x["slots"].get(slot)

    def step_plan(self, view, x):
        if x["wait"] is not None or not x["plan"]:
            return None
        a = x["plan"][0]
        rest = x["plan"][1:]
        kind = a[0]
        if kind == "ask":  # ["ask", via, request, slot|None]: write, then wait for the answer
            _, via, req, _slot = a
            if via == "env" and x["env"] == ["self"] and req[0] == "lookup":
                q = dict(self.entries(x)).get(req[1])  # C6.3: a lookup at itself reads its table
                if q is None or not owned(view, q):
                    return None
                return Transition({**x, "plan": rest, "slots": {**x["slots"], _slot: q},
                                   "log": [*x["log"], ["self-lookup", req[1], q]]})
            r = self.endpoint_of(x, via)
            if r is None or not owned(view, r):
                return None
            return Transition({**x, "wait": [req, r]}, lambda ex: ex.send(ep(r), msg(req)))
        if kind == "call":  # ["call", slot, v]: a service request, answered by ["re", v, n]
            r = self.endpoint_of(x, a[1])
            if r is None or not owned(view, r):
                return None
            return Transition({**x, "wait": [["echo", a[2]], r]}, lambda ex: ex.send(ep(r), msg(["echo", a[2]])))
        if kind == "send":  # ["send", slot, value]: write a message, no answer awaited
            r = self.endpoint_of(x, a[1])
            if r is None or not owned(view, r):
                return None
            return Transition({**x, "plan": rest}, lambda ex: ex.send(ep(r), msg(a[2])))
        if kind == "regvia":  # ["regvia", registry slot, n, service slot]: the register path
            _, reg, n, svc = a
            r, s = self.endpoint_of(x, reg), self.endpoint_of(x, svc)
            if r is None or s is None or not owned(view, r) or not owned(view, s):
                return None
            return self.regvia(x, rest, ep(r), n, ep(s))
        if kind == "deliver":  # ["deliver", handover slot, row, registry slot]: C6.1 E3
            _, gs, row, rs = a
            g = self.endpoint_of(x, gs)
            r = self.endpoint_of(x, rs) if row in ("inherit", "subst") else None
            if g is None or not owned(view, g) or (row in ("inherit", "subst") and (r is None or not owned(view, r))):
                return None
            return self.deliver(x, rest, ep(g), row, ep(r) if r else None, gs)
        if kind == "xfer":  # ["xfer", slot, over slot]: explicit sharing (C3.3)
            e, over = self.endpoint_of(x, a[1]), self.endpoint_of(x, a[2])
            if e is None or over is None or not owned(view, e) or not owned(view, over):
                return None
            slots = {k: v for k, v in x["slots"].items() if k != a[1]}
            return Transition({**x, "plan": rest, "slots": slots}, lambda ex: ex.transfer(ep(e), ep(over)))
        if kind == "share":  # ["share", slot, over slot, name]: xfer it and name it, one commit (C3.3)
            e, over = self.endpoint_of(x, a[1]), self.endpoint_of(x, a[2])
            if e is None or over is None or not owned(view, e) or not owned(view, over):
                return None
            slots = {k: v for k, v in x["slots"].items() if k != a[1]}

            def share(ex):
                ex.transfer(ep(e), ep(over))
                ex.send(ep(over), msg(["slot", a[3], e]))

            return Transition({**x, "plan": rest, "slots": slots, "log": [*x["log"], ["shared", e]]}, share)
        if kind == "introduce":  # ["introduce", to slot, target slot, name]: connect two peers
            to, target = self.endpoint_of(x, a[1]), self.endpoint_of(x, a[2])
            if to is None or target is None or not owned(view, to) or not owned(view, target):
                return None

            def introduce(ex):  # dup across the target (it gets one end), the other end to the peer
                e = ex.duplicate(ep(target))
                ex.transfer(e, ep(to))
                ex.send(ep(to), msg(["slot", a[3], ref(e)]))

            return Transition({**x, "plan": rest}, introduce)
        if kind == "await":  # ["await", slot]: until a peer names the slot
            r = self.endpoint_of(x, a[1])
            return Transition({**x, "plan": rest}) if r is not None and owned(view, r) else None
        # -- extensions outside Core's Generic programs: return, close, ending (C3.6, K7) --
        if kind == "return":  # ["return", slot]: xfer e e, e to the owner of ē
            e = self.endpoint_of(x, a[1])
            if e is None or not owned(view, e):
                return None
            slots = {k: v for k, v in x["slots"].items() if k != a[1]}
            return Transition({**x, "plan": rest, "slots": slots}, lambda ex: ex.transfer(ep(e), ep(e)))
        if kind == "return_all":  # every endpoint whose dual it does not hold, in one commit
            mine = [e for e in view.endpoints if e.dual not in view.endpoints]

            def give_back(ex):
                for e in mine:
                    ex.transfer(e, e)

            return Transition({**x, "plan": rest, "slots": {}}, give_back)
        if kind == "close":  # ["close", slot]: both ends held and drained
            e = ep(self.endpoint_of(x, a[1]) or {})
            if e is None or e not in view.endpoints or e.dual not in view.endpoints \
                    or view.endpoints[e] or view.endpoints[e.dual]:
                return None
            return Transition({**x, "plan": rest}, lambda ex: ex.close(e.chan))
        if kind == "keep":  # ["keep", name, slot]: a registry names an entry's endpoint (to close it later)
            q = dict(self.entries(x)).get(a[1])
            if q is None:
                return None
            return Transition({**x, "plan": rest, "slots": {**x["slots"], a[2]: q}})
        if kind == "drop":  # ["drop"]: a registry drops its entries and Res (before giving them away)
            return Transition({**x, "plan": rest, "D": [], "res": []})
        if kind == "term":  # from a closed view owning nothing, at an activation's first commit (K7, D-I)
            return Transition(x, lambda ex: ex.terminate()) if not view.endpoints else None
        raise ProgramError(f"{self.type}: unknown plan action {a!r}")

    def regvia(self, x, rest, r: Endpoint, n: str, s: Endpoint) -> Transition:
        """dup across ``s`` (the service gets one end), xfer the other to the registry over ``r``,
        write ``register(n, ⟨g, σ⟩)`` on ``r`` (C11.1, C11.2.2's register path)."""
        made: dict = {}

        def fragment(ex):
            g = ex.duplicate(s)
            ex.transfer(g, r)
            made["req"] = ["register", n, ref(g)]
            ex.send(r, msg(made["req"]))

        return Transition(lambda ex: {**x, "wait": [made["req"], ref(r)]}, fragment)

    def deliver(self, x, rest, g: Endpoint, row: str, r: Endpoint | None, gs: str = "") -> Transition:
        """One delivery commit (C6.1): inheritance and substitution ``dup`` across ``r``, ``xfer``
        the new end ``d`` over ``g``, write ``env(d)`` on ``g``; Self and framing ``dup`` across
        ``g`` (the child gets ``d`` directly) and write ``env(d)``."""
        made: dict = {}

        def fragment(ex):
            if row in ("inherit", "subst"):
                d = ex.duplicate(r)
                ex.transfer(d, g)
            elif row in ("self", "frame"):
                d = ex.duplicate(g).dual  # the far end, which the child receives
            else:
                raise ProgramError(f"{self.type}: unknown delivery row {row!r}")
            made["d"] = ref(d)
            ex.send(g, msg(["env", made["d"]]))

        def state(ex):
            slots = dict(x["slots"])
            if row in ("self", "frame"):  # the requester keeps d̄: named for a later return
                slots[f"d:{gs}"] = ref(ep(made["d"]).dual)
            return {**x, "plan": rest, "slots": slots, "log": [*x["log"], ["delivered", row, ref(g), made["d"]]]}

        return Transition(state, fragment)


# ---- provisioning (C4.1), shared by the Registry and the Provider -----------------------------------


class Provisioner(Witness):
    """Accepted work ``Q`` (``[request, ref | None, accepted]``), the policy ``kinds`` (k →
    ``{"type", "init", "env": "E0"|"E1"|"E2"|"E3"|None, "grants": [ref or name], "table": [[name, i]],
    "limit": int}``) and ``made`` (k → children made)."""

    KEYS = Witness.KEYS | {"Q", "kinds", "made"}

    def is_initial(self, x):
        return super().is_initial(x) and x["Q"] == [] and x["made"] == {}

    def child_state(self, spec: dict, q_child: Endpoint, grants: list[Endpoint], h: Endpoint | None) -> dict:
        """``s₀``: the policy's initial state with the environment clause of C6.1 applied."""
        s0 = copy.deepcopy(spec["init"])
        mode = spec.get("env")
        if mode == "E0":
            s0["env"] = ["self"]
        elif mode == "E1":
            s0["env"] = ["endpoint", ref(q_child)]
        elif mode == "E2":
            s0["env"] = ["endpoint", ref(grants[0])]
        elif mode == "E3":
            s0["env"] = ["pending", ref(h)]
        if mode in ("E1", "E2") and "res" in s0:  # a registry child reserves its environment endpoint
            s0["res"] = [*s0["res"], s0["env"][1]]
        for name, i in spec.get("table", []):  # RInit: entries among the endpoints given (Run B)
            s0["D"] = [*s0["D"], [name, ref(grants[i])]]
        return s0

    def provision(self, view, x, spec: dict, m: Any, rho: Endpoint | None, after: dict,
                  keep_as: str | None = None) -> Transition:
        """The provisioning commit. ``rho``: the request's endpoint (``None``: external, no
        handover, no answer). ``keep_as``: registry Create, the spawn end recorded as ``D(name)``
        and the answer ``ok []``."""
        child = TYPES[spec["type"]]
        grants_from = [ep(self.grant(x, k)) for k in spec.get("grants", [])]
        made: dict = {}

        def fragment(ex):
            base = len(ex.steps)
            spawn_at = base + 2  # comp(d + v); spawn(v)
            q = at(ex, spawn_at)
            grants = [at(ex, spawn_at + 1 + 2 * j) for j in range(len(grants_from))]
            h = at(ex, spawn_at + 1 + 2 * len(grants_from), "-") if rho is not None and keep_as is None else None
            s0 = self.child_state(spec, q.dual, grants, h)
            ex.spawn_data(child.initial_data(s0), "+", q.chan)
            for k, f in zip(grants_from, grants):
                assert ex.duplicate(k) == f
                ex.transfer(f, q)
            made["q"] = ref(q)
            if rho is None:
                return
            if keep_as is not None:
                ex.send(rho, msg(["ok", m, []]))
                return
            g = ex.duplicate(q)
            assert g.dual == h
            ex.transfer(g, rho)
            ex.send(rho, msg(["ok", m, [ref(g)]]))

        def state(ex):
            y = dict(after)
            if keep_as is not None:
                y["D"] = [*after["D"], [keep_as, made["q"]]]
            return y

        return Transition(state, fragment)

    def refuse(self, x, after: dict, m: Any, rho: Endpoint) -> Transition:
        """Refusal: read, compute, write ``refused``; nothing is transferred (C4.1)."""
        return Transition(after, lambda ex: ex.send(rho, msg(["refused", m])))

    def allowed(self, view, x, spec: dict | None, external: bool) -> bool:
        """``Prov``'s condition at the transition: a known kind, under its limit, its grants owned;
        the environment clause (C6.1): E0 only for a registry type, E1 only by a registry's Create,
        E2 with a grant, never E3 for an external request."""
        if spec is None:
            return False
        mode = spec.get("env")
        if (mode == "E0" and spec["type"] != REGISTRY) or (mode == "E2" and not spec.get("grants")):
            return False
        k = spec.get("_kind")
        if spec.get("limit") is not None and x["made"].get(k, 0) >= spec["limit"]:
            return False
        if external and spec.get("env") == "E3":
            return False
        return all(self.grant(x, g) is not None and owned(view, self.grant(x, g)) for g in spec.get("grants", []))

    def grant(self, x, k: Any) -> Any:
        """A grant ``k ∈ G``: a ref, or the name of one of the provider's own endpoints (``"env"``
        or a slot), resolved on its state."""
        return k if isinstance(k, dict) else self.endpoint_of(x, k)

    def spec(self, x, k: Any) -> dict | None:
        s = x["kinds"].get(k) if isinstance(k, str) else None
        return None if s is None else {**s, "_kind": k}

    def counted(self, x, k) -> dict:
        return {**x["made"], k: x["made"].get(k, 0) + 1}


class Registry(Provisioner):
    """C5.1's Generic Registry, with a plan for the roles it plays as a requester (C6.3, framing)."""

    type = REGISTRY
    KEYS = Provisioner.KEYS | {"D", "res", "admin"}

    @classmethod
    def initial(cls, *, env=None, admin=None, kinds=None, D=None, res=None, plan=None, slots=None) -> dict:
        return {**cls.base(plan, env, slots), "Q": [], "kinds": dict(kinds or {}), "made": {},
                "D": list(D or []), "res": list(res or []), "admin": admin}

    def invariant(self, x):
        names = [n for n, _ in x["D"]]
        reserved = list(x["res"])
        return (super().invariant(x) and len(names) == len(set(names))
                and all(q not in reserved for _, q in x["D"])
                and all(ep(q) is not None for _, q in x["D"]) and all(ep(r) is not None for r in reserved))

    def entries(self, x):
        return x["D"]

    def accepted(self, x, d):  # a registry child reserves its environment endpoint (C6.1)
        y = super().accepted(x, d)
        return {**y, "res": [*x["res"], d]}

    def request(self, view, x, p, v):
        kind = v[0]
        if kind == "ok" and len(v) == 3 and x.get("delegate") and isinstance(v[1], list) and v[1][:1] == ["lookup"] \
                and env_kind(x["env"]) == "endpoint" and ref(p) == x["env"][1] and v[2]:
            # the delegating policy: an answer from its environment registry for a forwarded lookup
            fwd = list(x.get("fwd", []))
            k = next((i for i, (n, _) in enumerate(fwd) if n == v[1][1]), None)
            if k is None:
                return x
            n, requester = fwd.pop(k)
            return {**x, "fwd": fwd, "fwd_out": [*x.get("fwd_out", []), [n, v[2][0], requester]]}
        if kind in ("create", "register", "unregister", "lookup", "prov"):
            admin_op = kind in ("create", "register", "unregister")
            accepted = not admin_op or x["admin"] is None or ref(p) in x["admin"]  # Allow, at intake
            return {**x, "Q": [*x["Q"], [v, ref(p), accepted]]}
        return x

    def work(self, view, x):
        if x.get("fwd_out"):  # forward a received end to its requester: xfer it and name it (C3.3)
            (n, g, requester), rest = x["fwd_out"][0], x["fwd_out"][1:]
            if not owned(view, g) or not owned(view, requester):
                return Transition({**x, "fwd_out": rest})

            def forward(ex):
                ex.transfer(ep(g), ep(requester))
                ex.send(ep(requester), msg(["forward", n, g]))

            return Transition({**x, "fwd_out": rest}, forward)
        if not x["Q"]:
            return None
        (m, rho_ref, accepted), after = x["Q"][0], {**x, "Q": x["Q"][1:]}
        rho = ep(rho_ref)
        if rho not in view.endpoints:
            return Transition(after)  # the request's endpoint is gone: dropped, no answer
        D = dict(x["D"])
        if x.get("delegate") and accepted and m[0] == "lookup" and len(m) == 2 and m[1] not in D \
                and env_kind(x["env"]) == "endpoint" and owned(view, x["env"][1]):
            # a local miss: no answer to this lookup (C5.2(3)); the policy asks its own registry
            up = ["lookup", m[1]]
            return Transition({**after, "fwd": [*x.get("fwd", []), [m[1], rho_ref]]},
                              lambda ex: ex.send(ep(x["env"][1]), msg(up)))
        ok_shape = {"create": 3, "register": 3, "unregister": 2, "lookup": 2, "prov": 2}
        if not accepted or len(m) != ok_shape.get(m[0]) or not isinstance(m[1], str):
            return self.refuse(x, after, m, rho)
        if m[0] == "create":
            n, spec = m[1], self.spec(x, m[2])
            if n in D or not self.allowed(view, x, spec, False) or spec.get("env") not in ("E0", "E1", None):
                return self.refuse(x, after, m, rho)
            return self.provision(view, x, spec, m, rho, {**after, "made": self.counted(x, m[2])}, keep_as=n)
        if m[0] == "register":
            n, f = m[1], m[2]
            if n in D or not owned(view, f) or f in x["res"]:
                return self.refuse(x, after, m, rho)
            y = {**after, "D": [*x["D"], [n, f]]}
            return Transition(y, lambda ex: ex.send(rho, msg(["ok", m, []])))
        if m[0] == "unregister":
            y = {**after, "D": [[a, q] for a, q in x["D"] if a != m[1]]}
            return Transition(y, lambda ex: ex.send(rho, msg(["ok", m, []])))
        if m[0] == "lookup":
            q = D.get(m[1])
            if q is None or not owned(view, q):
                return self.refuse(x, after, m, rho)

            def fragment(ex):  # fresh binding: dup across q, xfer the new end over ρ (C5.2(3))
                g = ex.duplicate(ep(q))
                ex.transfer(g, rho)
                ex.send(rho, msg(["ok", m, [ref(g)]]))

            return Transition(after, fragment)
        # ordinary provisioning by the registry's provider part (C5.1, Run D): handed over, not registered
        spec = self.spec(x, m[1])
        if not self.allowed(view, x, spec, False) or spec.get("env") == "E1":
            return self.refuse(x, after, m, rho)
        return self.provision(view, x, spec, m, rho, {**after, "made": self.counted(x, m[1])})


class Provider(Provisioner):
    """C4.1's Generic Provider, with a plan for a self-request (a witness extension, V-2′)."""

    type = PROVIDER
    KEYS = Provisioner.KEYS | {"blocked", "exposed"}

    @classmethod
    def initial(cls, *, env=None, kinds=None, blocked=(), exposed=False, plan=None, slots=None) -> dict:
        return {**cls.base(plan, env, slots), "Q": [], "kinds": dict(kinds or {}), "made": {},
                "blocked": list(blocked), "exposed": exposed}

    def rest(self, view, x):
        return not x["exposed"]  # an exposed provider waits for external input: never rests (K4)

    def decode_input(self, body):
        try:
            v = codec.decode(body)
        except codec.EncodingError:
            return NOT_DECODED
        return v if isinstance(v, list) and len(v) == 2 and v[0] == "prov" else NOT_DECODED

    def external(self, view, x, event):
        return {**x, "Q": [*x["Q"], [event.value, None, event.value[1] not in x["blocked"]]]}

    def request(self, view, x, p, v):
        if v[0] != "prov" or len(v) != 2:
            return x
        if v[1] in x["blocked"]:  # refused at intake: read and dropped, nothing queued
            return {**x, "log": [*x["log"], ["blocked", v, ref(p)]]}
        return {**x, "Q": [*x["Q"], [v, ref(p), True]]}

    def work(self, view, x):
        if not x["Q"]:
            return None
        (m, rho_ref, accepted), after = x["Q"][0], {**x, "Q": x["Q"][1:]}
        spec = self.spec(x, m[1])
        if rho_ref is None:  # external provisioning: no handover, no answer; or dropped
            if not accepted or not self.allowed(view, x, spec, True) or spec.get("env") == "E1":
                return Transition(after)
            return self.provision(view, x, spec, m, None, {**after, "made": self.counted(x, m[1])})
        rho = ep(rho_ref)
        if rho not in view.endpoints:
            return Transition(after)
        if not self.allowed(view, x, spec, False) or spec.get("env") == "E1":
            return self.refuse(x, after, m, rho)
        return self.provision(view, x, spec, m, rho, {**after, "made": self.counted(x, m[1])})


class Requester(Witness):
    """Runs the composition unit (C6.4) from its plan."""

    type = REQUESTER

    @classmethod
    def initial(cls, *, env=None, plan=None, slots=None) -> dict:
        return cls.base(plan, env, slots)


class Leaf(Witness):
    """A typed service: ``["echo", v]`` answered with ``["re", v, count]`` through the endpoint it
    came from; an environment accepted by the acceptance clause; names looked up through it."""

    type = LEAF
    serves = True

    @classmethod
    def initial(cls, *, env=None, plan=None, slots=None) -> dict:
        return cls.base(plan, env, slots)


# ---- the User (C11.1) -----------------------------------------------------------------------------


class User(Functional):
    """C11.1: items accepted from external input, sent one per transition on ``e₀⁺``; channel
    events read and the state unchanged. Never rests (K4)."""

    type = USER

    def initial(self) -> dict:
        return {"items": []}

    def decode(self, v):
        return v if isinstance(v, dict) and set(v) == {"items"} and isinstance(v["items"], list) else NOT_DECODED

    def is_initial(self, x):
        return x["items"] == []

    def decode_input(self, body):
        try:
            v = codec.decode(body)
        except codec.EncodingError:
            return NOT_DECODED
        ok = isinstance(v, list) and v and all(
            isinstance(i, list) and ((len(i) == 2 and i[0] == "send") or (len(i) == 3 and i[0] == "regVia"))
            for i in v)
        return v if ok else NOT_DECODED

    def handle(self, view, x, event):
        if isinstance(event, ExternalEvent):
            return {"items": [*x["items"], *event.value]}
        return x  # a response is reported externally after its commit (K4)

    def transition(self, view, x):
        if not x["items"]:
            return None
        item, rest = x["items"][0], {"items": x["items"][1:]}
        if item[0] == "send":
            return Transition(rest, lambda ex: ex.send(E0_PLUS, msg(item[1])))
        _, n, p = item
        if not owned(view, p):
            return Transition(rest)  # no endpoint to register: the item is dropped

        def fragment(ex):  # the register path: dup across p, xfer the other end to Root, register
            g = ex.duplicate(ep(p))
            ex.transfer(g, E0_PLUS)
            ex.send(E0_PLUS, msg(["register", n, ref(g)]))

        return Transition(rest, fragment)


class UserProgram(raw.Executor):
    """The User's Level 1 wrapper: translated commits (C9.3), then each channel message they read
    posted as an External API output, keyed by the commit (K4: only after it was applied)."""

    type = USER
    program = User()

    def execute(self, activation: raw.Activation) -> None:
        while not current().stopping:
            inputs = [(i.id, i.body) for i in activation.inputs]
            x, n = activation.right_id, activation.commit_count
            c = build(self.program, activation.view, x, n, inputs)
            if c.kind != "step":  # never a rest (K4); with nothing to do, wait a little, release
                time.sleep(0.1)
                return
            execution = raw.Execution(activation)
            for step in c.steps:
                execution.add(step)
            activation.commit(execution, c.inputs)
            for i, e in enumerate(e for e in c.events if isinstance(e, ChannelEvent)):
                for m in e.value:
                    activation.output(f"{x}.{n}.{i}", m)


TYPES = {p.type: p for p in (Registry(), Provider(), Requester(), Leaf(), User())}
PROGRAMS = [UserProgram(), Registry(), Provider(), Requester(), Leaf()]
