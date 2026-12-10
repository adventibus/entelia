"""The registry (Core C5, C6; SEL5): a table of names to endpoints.

``lookup(name)`` gives the requester a new endpoint to the named service:

- ``dup`` entries: a ``dup`` across the entry (the service gets one end), the other end transferred
  to the requester with the reply, in one commit;
- ``derive`` entries (scoped or principal-bound services: Workspace, Auth): a ``derive`` call to the
  service through the entry, whose reply carries a new end **the service** made and recorded with
  the entry's scope (SEL11 fail-closed: a duplicated end would have no scope); that end is then
  transferred to the requester with the reply.

``resolve(name, budget)`` is ``lookup`` that, for a name not in the table, forwards upstream to the
environment registry with ``budget − 1`` (SEL5.3): never with budget 0, never without an
environment (``Fwd = ⊥``), and never after a local refusal. Each forward is a keyed call of its own,
so outstanding forwards are answered in any order. ``list`` gives the names; ``register(name, ep)``
through an admin end adds an entry for an endpoint transferred in the same commit (C3.3);
``grantAdmin`` through an admin end gives the requester a new admin end (Mgmt grows only so).

``create(name, type, init, move?)`` through an admin end (Core C11.1 Create, the E1 environment):
one commit spawns the child in ``init`` and records the parent's end as ``D(name)``. In ``init``,
the text ``"$self"`` stands for the child's end of the new channel, and ``"$grant:<entry>"`` for an
end of an entry given to the child in the same commit: a new end by ``dup``, or, for the entries
named in ``move``, the entry's own end, removed from the table (a scoped or admin end is moved,
never duplicated: a duplicate would carry no scope).
"""

from __future__ import annotations

from entelia.program import StateAfter, Transition
from entelia.wire import View

from . import protocol as P
from .base import TYPES, Std, owned, spawn_named

self_placeholder = P.ep({"chan": {"init": 0}, "sign": "+"})  # any reference: only the shape is checked


def _placeholders(v) -> set[str]:
    if isinstance(v, str) and v.startswith("$grant:"):
        return {v[len("$grant:"):]}
    if isinstance(v, dict):
        return set().union(*(_placeholders(w) for w in v.values())) if v else set()
    if isinstance(v, list):
        return set().union(*(_placeholders(w) for w in v)) if v else set()
    return set()


def _subst(v, given: dict, me):
    if v == "$self":
        return me
    if isinstance(v, str) and v.startswith("$grant:"):
        return given[v[len("$grant:"):]]
    if isinstance(v, dict):
        return {k: _subst(w, given, me) for k, w in v.items()}
    if isinstance(v, list):
        return [_subst(w, given, me) for w in v]
    return v


class Registry(Std):
    type = "std.registry"
    FIELDS = {"D": [], "admins": []}
    uses_env = False  # the environment is given at creation (E1/E2), never delivered later

    def entries(self, x: dict) -> list:
        return [e[1] for e in x["D"]]

    def entry(self, x: dict, name: str) -> list | None:
        return next((e for e in x["D"] if e[0] == name), None)

    def accept(self, view: View, x: dict, via: P.Ref, req: dict) -> str | None:
        op = req["op"]
        if op in ("lookup", "list"):
            return None
        if op == "resolve":
            b = req.get("budget")
            return None if isinstance(b, int) and not isinstance(b, bool) and b >= 0 else "bad_request"
        if op in ("register", "grantAdmin", "create"):
            return None if via in x["admins"] else "not_admin"
        return "unknown_op"

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        req = job["req"]
        if req["op"] == "list":
            return self.answer(view, x, job, P.ok({"names": sorted(e[0] for e in x["D"])}))
        if req["op"] == "register":
            name, e = req.get("name"), req.get("ep")
            if not isinstance(name, str) or not owned(view, e) or self.entry(x, name) is not None:
                return self.answer(view, x, job, P.refused("bad_register"))
            return self.answer(view, {**x, "D": [*x["D"], [name, e, req.get("mode", "dup")]]}, job, P.ok())
        if req["op"] == "create":
            return self.create(view, x, job)
        if req["op"] == "grantAdmin":
            if not owned(view, job["via"]):
                return Transition(x)
            made: dict = {}

            def grant(ex):
                f = ex.dup(P.ep(job["via"]))
                made["f"] = f
                self.write_reply(ex, job, P.ok({"ep": P.ref(f.dual)}))

            return Transition(StateAfter(lambda ex: {**x, "admins": [*x["admins"], P.ref(made["f"])]}), grant)
        name = req.get("name")
        e = self.entry(x, name) if isinstance(name, str) else None
        if e is None and req["op"] == "resolve":
            up = P.env_ref(x["env"])
            if up is None or req["budget"] == 0 or not owned(view, up):
                return self.answer(view, x, job, P.refused("not_found"))
            return self.calling(x, up, {"op": "resolve", "name": name, "budget": req["budget"] - 1}, job=job)
        if e is None or not owned(view, e[1]):
            return self.answer(view, x, job, P.refused("not_found"))
        if not owned(view, job["via"]):
            return Transition(x)
        if e[2] == "derive":
            return self.calling(x, e[1], {"op": "derive"}, job=job)

        def fragment(ex):
            f = ex.dup(P.ep(e[1]))
            ex.xfer(f, P.ep(job["via"]))
            self.write_reply(ex, job, P.ok({"ep": P.ref(f)}))

        return Transition(x, fragment)

    def create(self, view: View, x: dict, job: dict) -> Transition | None:
        req = job["req"]
        name, program, init = req.get("name"), TYPES.get(req.get("type")), req.get("init", {})
        move = req.get("move", [])
        if not isinstance(name, str) or self.entry(x, name) is not None or program is None \
                or not isinstance(init, dict) or not isinstance(move, list):
            return self.answer(view, x, job, P.refused("bad_create"))
        wanted = sorted(_placeholders(init))
        entries = {n: self.entry(x, n) for n in wanted}
        if any(e is None or not owned(view, e[1]) for e in entries.values()) or not set(move) <= set(wanted):
            return self.answer(view, x, job, P.refused("bad_grant"))
        try:  # the child's initial state must be one of its program's (checked again in the commit)
            child = program()
            child.initial_state(child.initial(**_subst(init, {n: P.ref(self_placeholder) for n in wanted},
                                                       P.ref(self_placeholder))))
        except Exception:  # noqa: BLE001
            return self.answer(view, x, job, P.refused("bad_init"))
        if not owned(view, job["via"]):
            return Transition(x)
        made: dict = {}

        def fragment(ex):
            given = {}
            for n in wanted:
                given[n] = entries[n][1] if n in move else P.ref(ex.dup(P.ep(entries[n][1])))
            q = spawn_named(ex, program, lambda e: program().initial(**_subst(init, given, P.ref(e.dual))))
            for g in given.values():
                ex.xfer(P.ep(g), q)
            made["q"] = P.ref(q)
            self.write_reply(ex, job, P.ok())

        def state(ex):
            kept = [e for e in x["D"] if e[0] not in move]
            return {**x, "D": [*kept, [name, made["q"], req.get("mode", "dup")]]}

        return Transition(StateAfter(state), fragment)

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        job = call.get("job")
        if job is None:
            return x
        if P.outcome(m) != "ok" or not owned(view, m["out"]["ok"].get("ep")):
            why = m["out"].get("refused", "uncertain") if call["req"]["op"] == "resolve" else "derive_failed"
            x["work"] = [*x["work"], {**job, "out": P.refused(why)}]
            return x
        x["work"] = [*x["work"], {**job, "give": m["out"]["ok"]["ep"]}]
        return x

    def transition(self, view: View, x: dict) -> Transition | None:
        if x["work"] and "give" in x["work"][0]:
            job, rest = x["work"][0], x["work"][1:]
            y = {**x, "work": rest}
            d = job["give"]
            if not owned(view, job["via"]) or not owned(view, d):
                return Transition(y)

            def fragment(ex):
                ex.xfer(P.ep(d), P.ep(job["via"]))
                self.write_reply(ex, job, P.ok({"ep": d}))

            return Transition(y, fragment)
        return super().transition(view, x)
