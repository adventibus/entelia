"""The shared parts of the standard programs (docs/spec/programs.md §2).

A standard program is a Level 2 Standard Program (Core C9) whose state is a map. ``Std`` gives:

- **intake**: every message read is handled by its kind; calls accepted by ``accept`` become work,
  refused ones become a refusal to write; replies are matched to the program's own outstanding
  call through the same endpoint with the same key (SEL3), anything else is read and dropped;
- **environment** (C6.1): RegistryRef in ``env``; ``env(d)`` accepted from ``Pending(h)`` when read
  through ``h`` with ``d`` owned and not an entry; a member notice through ``d`` after acceptance
  (SEL5.4); a pending program rests;
- **calls** (SEL3 caller discipline): keys from the counter ``ctr`` in the program's data, never
  reused on any channel, restores included (the counter is committed with the writes it numbers);
- **work**: the transition takes the head of ``work`` (``serve``), else the program's own ``step``.

Handlers never write (C9); every write is in a transition's fragment.
"""

from __future__ import annotations

import copy
from typing import Any, Callable

from entelia.errors import ProgramError
from entelia.execution import Execution
from entelia.program import NOT_DECODED, ChannelEvent, ExternalEvent, StandardProgram, Transition
from entelia.wire import Endpoint, View

from . import protocol as P

COMMON = {"env": None, "ctr": 0, "calls": [], "work": [], "member": None}
TYPES: dict[str, type] = {}  # every standard program by its type, for run-time creation


def owned(view: View, r: Any) -> bool:
    e = P.ep(r)
    return e is not None and e in view.endpoints


def alloc_end(ex: Execution, sign: str = "+") -> Endpoint:
    """The endpoint of the channel the next step allocates (K3.2 canonical names)."""
    return Endpoint(ex.next_name(), sign)


class Std(StandardProgram[dict]):
    """Base of every standard program. Subclasses set ``type``, ``FIELDS`` (their own state keys
    with default values) and override the hooks."""

    FIELDS: dict[str, Any] = {}
    uses_env = True  # the C6.1 child's side applies

    def __init_subclass__(cls, **kw: Any) -> None:
        super().__init_subclass__(**kw)
        if "type" in cls.__dict__:
            TYPES[cls.type] = cls

    # ---- state ------------------------------------------------------------------------------

    @classmethod
    def keys(cls) -> set[str]:
        return set(COMMON) | set(cls.FIELDS)

    def initial(self, **params: Any) -> dict:
        x = copy.deepcopy(COMMON)
        x.update(copy.deepcopy(self.FIELDS))
        unknown = set(params) - set(x)
        if unknown:
            raise ProgramError(f"{self.type}: unknown initial fields {sorted(unknown)}")
        x.update(params)
        return x

    def decode(self, v: Any) -> Any:
        return v if isinstance(v, dict) and set(v) == self.keys() else NOT_DECODED

    def control(self, x: dict) -> str:
        return P.env_kind(x["env"])

    handler_graph = None  # programs check their own graphs where they have one
    transition_graph = None

    def is_initial(self, x: dict) -> bool:
        return x["work"] == [] and x["calls"] == []

    def invariant(self, x: dict) -> bool:
        return P.env_kind(x["env"]) != "invalid" and isinstance(x["ctr"], int) and x["ctr"] >= 0

    exposed = False

    def rest(self, view: View, x: dict) -> bool:
        """Asked only when no transition is enabled: a waiting program rests (E12) and an arrival
        makes it executable again. An exposed program never rests (K4): the Engine offers it when an
        input is pending, an arrival touched it, or its idle interval passed."""
        return not self.exposed

    # ---- intake -----------------------------------------------------------------------------

    def handle(self, view: View, x: dict, event: Any) -> dict:
        x = copy.deepcopy(x)
        if isinstance(event, ExternalEvent):
            return self.on_input(view, x, event.value, event.input_id)
        assert isinstance(event, ChannelEvent)
        m = P.message(event.value)
        via = P.ref(event.ep)
        if m is None:
            return x  # not a protocol message: read and dropped
        if P.is_reply(m):
            for i, c in enumerate(x["calls"]):
                if c["via"] == via and c["key"] == m["key"]:
                    x["calls"] = x["calls"][:i] + x["calls"][i + 1:]
                    return self.on_reply(view, x, c, m)
            return x  # not a reply to a call of ours on this channel: ignored
        if P.is_call(m):
            why = self.accept(view, x, via, m["req"])
            job = {"via": via, "key": m["key"], "req": m["req"]}
            if why is not None:
                job["refuse"] = why
            x["work"] = [*x["work"], job]
            return x
        if m["p"] == "env" and self.uses_env:
            return self.accept_env(view, x, via, m.get("ep"))
        return self.on_message(view, x, via, m)

    def accept(self, view: View, x: dict, via: P.Ref, req: dict) -> str | None:
        """``Acc`` at intake: ``None`` accepts; a text is the refusal's reason."""
        return "unknown_op"

    def on_input(self, view: View, x: dict, value: Any, input_id: int) -> dict:
        return x

    def on_reply(self, view: View, x: dict, call: dict, m: dict) -> dict:
        return x

    def on_message(self, view: View, x: dict, via: P.Ref, m: dict) -> dict:
        return x

    # ---- environment (C6.1, SEL5.4) -----------------------------------------------------------

    def entries(self, x: dict) -> list:
        return []

    def accept_env(self, view: View, x: dict, via: P.Ref, d: Any) -> dict:
        if P.env_kind(x["env"]) != "pending" or x["env"]["pending"] != via or not owned(view, d) \
                or d in self.entries(x):
            return x
        x["env"] = P.endpoint_env(d)
        x["member"] = "due"  # a member notice through d, in a later transition (SEL5.4)
        return self.accepted(view, x, d)

    def accepted(self, view: View, x: dict, d: P.Ref) -> dict:
        return x

    # ---- transitions ------------------------------------------------------------------------

    def transition(self, view: View, x: dict) -> Transition | None:
        if x["member"] == "due":
            d = P.env_ref(x["env"])
            y = {**x, "member": "sent"}
            if d is not None and owned(view, d):
                return Transition(y, lambda ex: ex.send(P.ep(d), P.payload(P.MEMBER)))
            return Transition(y)
        if x["work"]:
            job, rest = x["work"][0], x["work"][1:]
            y = {**x, "work": rest}
            if "refuse" in job:
                return self.answer(view, y, job, P.refused(job["refuse"]))
            if "out" in job:  # a reply decided at intake (the answer to an earlier call)
                return self.answer(view, y, job, job["out"])
            t = self.serve(view, y, job)
            return t if t is not None else Transition(y)
        return self.step(view, x)

    def serve(self, view: View, x: dict, job: dict) -> Transition | None:
        """One accepted call (the head of ``work``, already removed from ``x``)."""
        return self.answer(view, x, job, P.refused("unknown_op"))

    def step(self, view: View, x: dict) -> Transition | None:
        """The program's own work when no call is pending."""
        return None

    # ---- helpers ----------------------------------------------------------------------------

    @staticmethod
    def write_reply(ex: Execution, job: dict, out: dict) -> None:
        ex.send(P.ep(job["via"]), P.payload(P.reply(job["key"], job["req"], out)))

    def answer(self, view: View, x: dict, job: dict, out: dict,
               before: Callable[[Execution], None] | None = None) -> Transition:
        """Writes the reply to ``job`` (if its endpoint is still owned), after ``before``'s steps."""
        if job.get("via") is None or not owned(view, job["via"]):
            return Transition(x, before or (lambda ex: None))

        def fragment(ex: Execution) -> None:
            if before is not None:
                before(ex)
            self.write_reply(ex, job, out)

        return Transition(x, fragment)

    @staticmethod
    def new_call(x: dict, via: P.Ref, req: dict, **tag: Any) -> tuple[dict, Any]:
        """Records an outstanding call with the next key; returns the new state and the key."""
        key = x["ctr"]
        x = {**x, "ctr": key + 1, "calls": [*x["calls"], {"via": via, "key": key, "req": req, **tag}]}
        return x, key

    @staticmethod
    def write_call(ex: Execution, via: P.Ref, key: Any, req: dict) -> None:
        ex.send(P.ep(via), P.payload(P.call(key, req)))

    def calling(self, x: dict, via: P.Ref, req: dict, **tag: Any) -> Transition:
        y, key = self.new_call(x, via, req, **tag)
        return Transition(y, lambda ex: self.write_call(ex, via, key, req))


def spawn_named(ex: Execution, program: Any, state: Callable[[Endpoint], dict]) -> Endpoint:
    """Spawns a child whose initial state may name the parent's end of the new channel: the end is
    ``alloc(x, n, i)`` for the spawn's position (``spawn_typed`` writes ``comp`` first)."""
    from entelia.wire import Alloc
    e = Endpoint(Alloc(ex.x, ex.n, len(ex.steps) + 2), "+")
    got = ex.spawn_typed(program, state(e), "+", e.chan)
    assert got == e, (got, e)
    return e
