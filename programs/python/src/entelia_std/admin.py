"""The administrator's User executor (Core C7, the operator's entry; docs/spec/programs.md §4).

Exposed (alias ``admin``); its inputs are ``{"op": "call", "key", "to", "req", "give"?}``: a keyed
call through the end named ``to`` (an end of its initial state, or one an earlier call's answer
gave, named by that call's key); ``give`` names an end transferred with the call in the same commit
(C3.3), whose reference the request carries as ``ep``. Answers are kept in its data under the
caller's key, for the operator to observe (K4 egress). Authentication is the alias credential: the
operator's, outside the model.

``{"op": "deliver", "key", "to", "registry"}`` delivers an environment (C6.1 E3, inheritance) to the
child behind the handover end ``to``: a new end across the registry end ``registry``, transferred
over ``to`` with ``env(d)`` in one commit.
"""

from __future__ import annotations

from typing import Any

from entelia.program import StateAfter, Transition
from entelia.wire import View

from . import protocol as P
from .base import Std, owned
from .session import _json_input


class AdminUser(Std):
    type = "std.admin"
    exposed = True
    uses_env = False
    FIELDS = {"ends": {}, "pending": {}, "results": {}}

    def decode_input(self, body: bytes) -> Any:
        return _json_input(body)

    def on_input(self, view: View, x: dict, value: Any, input_id: int) -> dict:
        key = value.get("key")
        if value.get("op") == "deliver" and isinstance(key, str) and key not in x["results"]:
            x["pending"][key] = {"deliver": True, "to": value.get("to"), "registry": value.get("registry"), "sent": False}
            return x
        if value.get("op") != "call" or not isinstance(key, str) or key in x["results"] or key in x["pending"] \
                or not isinstance(value.get("req"), dict) or not isinstance(value["req"].get("op"), str):
            return x
        x["pending"][key] = {"to": value.get("to"), "req": value["req"], "give": value.get("give"), "sent": False}
        return x

    def step(self, view: View, x: dict) -> Transition | None:
        for key, c in x["pending"].items():
            if c["sent"]:
                continue
            to = x["ends"].get(c["to"])
            if c.get("deliver"):
                r = x["ends"].get(c["registry"])
                y = {**x, "pending": {k: v for k, v in x["pending"].items() if k != key}}
                if to is None or r is None or not owned(view, to) or not owned(view, r):
                    return Transition({**y, "results": {**x["results"], key: P.refused("no_such_end")}})
                made: dict = {}

                def deliver(ex, to=to, r=r):
                    d = ex.dup(P.ep(r))
                    made["d"] = P.ref(d)
                    ex.xfer(d, P.ep(to))
                    ex.send(P.ep(to), P.payload(P.env(made["d"])))

                return Transition(StateAfter(lambda ex: {**y, "results": {**x["results"], key: P.ok({"d": made["d"]})}}),
                                  deliver)
            give = x["ends"].get(c["give"]) if c["give"] else None
            y = {**x, "pending": {**x["pending"], key: {**c, "sent": True}}}
            if to is None or not owned(view, to) or (c["give"] and (give is None or not owned(view, give))):
                y["results"] = {**x["results"], key: P.refused("no_such_end")}
                y["pending"] = {k: v for k, v in x["pending"].items() if k != key}
                return Transition(y)
            req = {**c["req"], "ep": give} if give else c["req"]
            ends = {k: v for k, v in x["ends"].items() if k != c["give"]} if give else x["ends"]
            y, k2 = self.new_call({**y, "ends": ends}, to, req, request=key)

            def fragment(ex, to=to, give=give, k2=k2, req=req):
                if give:
                    ex.xfer(P.ep(give), P.ep(to))
                self.write_call(ex, to, k2, req)

            return Transition(y, fragment)
        return None

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        key = call["request"]
        x["pending"].pop(key, None)
        x["results"][key] = m["out"]
        ep = m["out"].get("ok", {}).get("ep") if P.outcome(m) == "ok" else None
        if ep is not None and owned(view, ep):
            x["ends"][key] = ep
        return x
