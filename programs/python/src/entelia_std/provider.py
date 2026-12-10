"""The configured provider (SEL6; Core C4.1 with the E3 environment clause).

``prov(type, def)`` through any end, admitted by ``Ok`` (the provider's allowed ``types``): one commit
spawns the child in ``init_τ(def, N)`` and hands the requester a new end ``g`` toward it, with
``N = (ē, f⃗, h)`` the child's own initial ends:

- ``"$self"`` in ``def`` stands for ``ē``, the child's end of the spawn channel;
- ``"$grant:<name>"`` for ``f``, the child's end of a new channel to the provider's grant ``name``
  (``dup`` across the grant, transferred to the child in the same commit);
- ``"$handover"`` for ``h``, the child's end of the handover channel (the dual of ``g``).

A child that uses an environment starts ``Pending(h)`` (E3) and accepts the registry its requester
delivers through ``g`` (C6.1). ``InitLinked``: the child's initial data names exactly the ends it
holds after the commit, because the names are the canonical ones the commit allocates.
"""

from __future__ import annotations

from typing import Any

from entelia.program import Transition
from entelia.wire import Alloc, Endpoint, View

from . import protocol as P
from .base import TYPES, Std, owned, spawn_named
from .registry import _placeholders, _subst


def _subst_all(v: Any, given: dict, me: Any, h: Any) -> Any:
    if v == "$handover":
        return h
    if isinstance(v, dict):
        return {k: _subst_all(w, given, me, h) for k, w in v.items()}
    if isinstance(v, list):
        return [_subst_all(w, given, me, h) for w in v]
    return _subst(v, given, me)


class ConfiguredProvider(Std):
    type = "std.provider"
    uses_env = False
    FIELDS = {"grants": {}, "types": [], "made": 0}

    def accept(self, view: View, x: dict, via: P.Ref, req: dict) -> str | None:
        if req["op"] != "prov":
            return "unknown_op"
        if req.get("type") not in x["types"] or req.get("type") not in TYPES or not isinstance(req.get("def"), dict):
            return "not_allowed"  # Ok
        if not _placeholders(req["def"]) <= set(x["grants"]):
            return "not_granted"
        return None

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        req = job["req"]
        program = TYPES[req["type"]]
        names = sorted(_placeholders(req["def"]))
        if not owned(view, job["via"]) or not all(owned(view, x["grants"][n]) for n in names):
            return Transition(x)
        child = program()

        def fragment(ex):
            given = {n: P.ref(ex.dup(P.ep(x["grants"][n]))) for n in names}
            # positions: comp, spawn, one xfer per grant, then the handover dup
            h = Endpoint(Alloc(ex.x, ex.n, len(ex.steps) + 2 + len(names) + 1), "-")

            def init(e):
                s = child.initial(**_subst_all(req["def"], given, P.ref(e.dual), P.ref(h)))
                if child.uses_env:
                    s["env"] = P.pending_env(P.ref(h))
                return s

            q = spawn_named(ex, program, init)
            for f in given.values():
                ex.xfer(P.ep(f), q)
            g = ex.dup(q)
            assert g.dual == h, (g, h)
            ex.xfer(g, P.ep(job["via"]))
            self.write_reply(ex, job, P.ok({"ep": P.ref(g)}))

        return Transition({**x, "made": x["made"] + 1}, fragment)
