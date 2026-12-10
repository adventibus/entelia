"""The registry (Core C5, C6; SEL5): a table of names to endpoints.

``lookup(name)`` gives the requester a new endpoint to the named service:

- ``dup`` entries: a ``dup`` across the entry (the service gets one end), the other end transferred
  to the requester with the reply, in one commit;
- ``derive`` entries (scoped or principal-bound services: Workspace, Auth): a ``derive`` call to the
  service through the entry, whose reply carries a new end **the service** made and recorded with
  the entry's scope (SEL11 fail-closed: a duplicated end would have no scope); that end is then
  transferred to the requester with the reply.

``list`` gives the names; ``register(name, ep)`` through an admin end adds an entry for an endpoint
transferred in the same commit (C3.3).
"""

from __future__ import annotations

from entelia.program import Transition
from entelia.wire import View

from . import protocol as P
from .base import Std, owned


class Registry(Std):
    type = "std.registry"
    FIELDS = {"D": [], "admins": []}
    uses_env = False

    def entries(self, x: dict) -> list:
        return [e[1] for e in x["D"]]

    def entry(self, x: dict, name: str) -> list | None:
        return next((e for e in x["D"] if e[0] == name), None)

    def accept(self, view: View, x: dict, via: P.Ref, req: dict) -> str | None:
        op = req["op"]
        if op in ("lookup", "list"):
            return None
        if op == "register":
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
        name = req.get("name")
        e = self.entry(x, name) if isinstance(name, str) else None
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

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        job = call.get("job")
        if job is None:
            return x
        if P.outcome(m) != "ok" or not owned(view, m["out"]["ok"].get("ep")):
            x["work"] = [*x["work"], {**job, "out": P.refused("derive_failed")}]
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
