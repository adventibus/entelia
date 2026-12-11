"""The Tool record (SEL4, T0–T3) and its invocation rules (docs/spec/programs.md §6).

A ``ToolService`` keeps one record entry per call ``(c̄, κ)``: ``intent(q)``, then ``done(q, out)``.
Each operation has an effect class (H_F_T):

- ``read`` / ``idempotent``: invoked in the commit that reads the call, recorded ``done`` with the
  reply in that commit (a recomputed commit may invoke again: harmless for these classes);
- ``deduplicated``: invoked in the reading commit with an idempotency key fixed by the call
  (``idempotency_key``: the service type, the reading end, κ), so a repeated invocation — a commit
  computed again, a Worker that failed before committing — is recognized by the external service
  (H_F_T: that it honours the key is its hypothesis, not checked here);
- ``nonrepeatable``: the intent is recorded, by a transition (never at intake, which shares the
  transition's commit), with the identity ``x`` of the right it is committed under; the invocation
  happens only in a later commit under the same ``x`` (H_NR) — a later transition, since a commit
  has one — at most once per Worker process for that right (``runtime.once``). An intent found under another right is answered
  ``uncertain`` and stays so: the effect may or may not have happened, and is never repeated.

A repeated call with the same key gets the recorded answer (or ``uncertain`` while an intent of an
earlier right is open); a different request under a used key is refused ``conflict``.
"""

from __future__ import annotations

from typing import Any

from entelia.program import Transition
from entelia.wire import View

from . import protocol as P
from . import runtime
from .base import Std, owned


class ToolService(Std):
    """Subclasses set ``EFFECTS`` (op → class) and implement ``invoke(view, x, job)`` → ``out``;
    ``prepare`` may first make calls of its own (it returns a Transition, or None to go on)."""

    EFFECTS: dict[str, str] = {}
    FIELDS = {"record": []}
    uses_env = False

    def accept(self, view: View, x: dict, via: P.Ref, req: dict) -> str | None:
        return None if req["op"] in self.EFFECTS else "unknown_op"

    def entry(self, x: dict, via: P.Ref, key: Any) -> tuple[int, dict] | None:
        for i, e in enumerate(x["record"]):
            if e["via"] == via and e["key"] == key:
                return i, e
        return None

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        found = self.entry(x, job["via"], job["key"])
        if found is not None:
            _, e = found
            if e["req"] != job["req"]:
                return self.answer(view, x, job, P.refused("conflict"))
            if e["st"] == "done":
                return self.answer(view, x, job, e["out"])
            return self.answer(view, x, job, P.UNCERTAIN)
        effect = self.EFFECTS[job["req"]["op"]]
        if effect in ("read", "idempotent", "deduplicated"):
            out = self.invoke(view, x, job)
            if out is None:  # the operation waits for a call of its own (prepare)
                return Transition(x)
            return self.done(view, x, job, out)
        return self.intend(view, x, job)

    def done(self, view: View, x: dict, job: dict, out: dict) -> Transition:
        entry = {"via": job["via"], "key": job["key"], "req": job["req"], "st": "done", "out": out, "x": None}
        rec = [e for e in x["record"] if not (e["via"] == job["via"] and e["key"] == job["key"])]
        return self.answer(view, {**x, "record": [*rec, entry]}, job, out)

    def intend(self, view: View, x: dict, job: dict, **extra: Any) -> Transition:
        entry = {"via": job["via"], "key": job["key"], "req": job["req"], "st": "intent", "out": None,
                 "x": runtime.current_right(), **extra}
        return Transition({**x, "record": [*x["record"], entry]})

    def step(self, view: View, x: dict) -> Transition | None:
        cur = runtime.current_right()
        for i, e in enumerate(x["record"]):
            if e["st"] != "intent" or not self.ready(e):
                continue
            job = {"via": e["via"], "key": e["key"], "req": e["req"]}
            if e["x"] != cur or cur is None:
                out = P.UNCERTAIN
                y = {**x, "record": [*x["record"][:i], {**e, "st": "uncertain"}, *x["record"][i + 1:]]}
                return self.answer(view, y, job, out)
            out = runtime.once(cur, [e["via"], e["key"]], lambda: self.invoke(view, x, {**job, **e}))
            y = {**x, "record": [*x["record"][:i], {**e, "st": "done", "out": out}, *x["record"][i + 1:]]}
            return self.answer(view, y, job, out)
        return None

    def idempotency_key(self, job: dict) -> str:
        import hashlib
        import json
        return hashlib.sha256(json.dumps([self.type, job["via"], job["key"]], sort_keys=True).encode()).hexdigest()

    def ready(self, entry: dict) -> bool:
        return True

    def invoke(self, view: View, x: dict, job: dict) -> dict | None:
        raise NotImplementedError


__all__ = ["ToolService", "owned"]
