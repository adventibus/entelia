"""The Program API (sdk.md §7): programs declared as a state class, handlers and transitions.

A ``Program`` is compiled, when its class is created, into the Standard Program Model of
``entelia.program`` (Core C9): every commit is still built by ``translate`` (C9.3), so the Program
API adds no execution rule. What it removes is restating: the state class is the codec and the
initial state, the decorators are ``Admit``, ``H``, ``T`` and the graphs ``R_h``, ``R_t``, and a
transition's body builds its fragment and its successor state in one place.

- ``State`` / ``Message``: dataclasses whose encoding is derived from their annotations (§7.2).
- ``@handle(M, source=, target=, when=)``: a handler of channel messages of type ``M``;
  ``@on_input(M, …)``: of external inputs. A handler changes only the state (C9.2).
- ``@transition(source=, target=, when=)``: a normal transition; its body gets a ``Transaction``
  that builds the commit's fragment (send, spawn, dup, xfer, close, terminate) and its state.
- ``@invariant``, ``@initial``: predicates on the state; ``idle``: rest or release when there is
  nothing to do.

The declaration parts live in ``entelia.schema`` (records and their encoding), ``entelia.rules``
(decorators) and ``entelia.transaction`` (contexts); this module compiles them into a
``StandardProgram``. All are internal: ``entelia`` exports the Program API.
"""

from __future__ import annotations

import copy
import dataclasses
import typing
from collections.abc import Callable
from typing import Any, ClassVar, Generic, TypeVar

from . import codec
from .errors import ProgramError
from .execution import Execution
from .program import NOT_DECODED, ChannelEvent, ExternalEvent, StandardProgram, StateAfter, Transition
from .rules import Ctl, Idle, _Rule, handle, initial, invariant, on_input, transition
from .schema import Message, State, _Bad, field
from .transaction import ChildEnds, Guard, HandlerContext, Transaction
from .wire import View

__all__ = [
    "ChildEnds", "Idle", "Message", "Program", "State", "Transaction", "field", "handle", "initial", "invariant",
    "on_input", "transition",
]


@dataclasses.dataclass(frozen=True)
class _Input:
    """An external input's body that some input handler decodes; each handler decodes it again."""

    body: bytes = dataclasses.field(compare=False)


S = TypeVar("S", bound=State)


class Program(StandardProgram[S], Generic[S]):
    """A program declared by its state class and its decorated handlers and transitions (sdk.md
    §7). ``class Counter(Program[CounterState])``; ``type`` names it; ``control`` names the state
    field that is the control state ``S`` (absent: no control state)."""

    State: ClassVar[type]
    control_field: ClassVar[str | None] = None
    idle: Any = None  # Idle, a method ``idle(self, state) -> Idle``, or None (the default)

    _rules: ClassVar[list[_Rule]]
    _invariants: ClassVar[list[str]]
    _initials: ClassVar[list[str]]

    def __init_subclass__(cls, **kw: Any) -> None:
        super().__init_subclass__(**kw)
        for base in cls.__dict__.get("__orig_bases__", ()):
            if typing.get_origin(base) is Program:
                arg = typing.get_args(base)[0]
                if isinstance(arg, type):
                    cls.State = arg
        if "control" in cls.__dict__ and isinstance(cls.__dict__["control"], str):
            cls.control_field = cls.__dict__["control"]
            del cls.control  # the method StandardProgram.control applies
        rules, invariants, initials, seen = [], [], [], set()
        for klass in cls.__mro__:
            for name, member in klass.__dict__.items():
                if name in seen:  # redefined in a subclass: the subclass's member is the rule, or none
                    continue
                seen.add(name)
                mark = getattr(member, "_entelia_rule", None)
                if mark is None:
                    continue
                if mark == "invariant":
                    invariants.append(name)
                elif mark == "initial":
                    initials.append(name)
                else:
                    rules.append(mark)
        cls._rules, cls._invariants, cls._initials = rules, invariants, initials
        if cls.control_field is None and any(r.source is not None or r.target is not None for r in rules):
            raise TypeError(f"{cls.__name__}: source/target need a control field (control = '…')")
        if cls.control_field is not None:
            hs = [r for r in rules if r.kind != "transition"]
            ts = [r for r in rules if r.kind == "transition"]
            cls.handler_graph = staticmethod(cls._graph(hs))  # a function, not a method
            cls.transition_graph = staticmethod(cls._graph(ts))

    @staticmethod
    def _graph(rules: list[_Rule]) -> Callable[[Ctl, Ctl], bool]:
        """``R``: the edges ``source → target`` the rules declare (C9.2 ``R_h``, ``R_t``)."""
        def related(a: Ctl, b: Ctl) -> bool:
            return any(r.from_(a) and r.target is not None and b in r.target for r in rules)
        return related

    @classmethod
    def graph(cls) -> dict[str, list[tuple[Any, Any, str]]]:
        """The declared control graph, for display: ``{"handler"|"transition": [(source, target,
        rule)…]}``, source ``None`` meaning any state. Not a claim that any edge is taken."""
        out: dict[str, list] = {"handler": [], "transition": []}
        for r in cls._rules:
            if r.target is None:
                continue
            for s in sorted(r.source, key=repr) if r.source is not None else [None]:
                for t in sorted(r.target, key=repr):
                    out["transition" if r.kind == "transition" else "handler"].append((s, t, r.name))
        return out

    # ---- the C9 parts, derived -----------------------------------------------------------------

    def encode(self, x: Any) -> codec.Value:
        if not isinstance(x, self.State):
            raise ProgramError(f"{self.type}: the state is a {self.State.__name__}, not {x!r}")
        return x.to_value()

    def decode(self, v: codec.Value) -> Any:
        return self.State.from_value(v)

    def control(self, x: Any) -> Ctl:
        return getattr(x, self.control_field) if self.control_field else None

    def initial(self, **params: Any) -> Any:
        return self.State(**params)

    def construct(self, params: dict[str, codec.Value]) -> Any:
        """``initial`` with each parameter decoded by its field's codec."""
        fields = self.State._field_codecs()
        unknown = sorted(set(params) - set(fields))
        if unknown:
            raise ProgramError(f"{self.type}: not fields of its state: {unknown}")
        try:
            typed = {k: fields[k].decode(v) for k, v in params.items()}
        except _Bad as e:
            raise ProgramError(f"{self.type}: {e}") from None
        return self.initial(**typed)

    def is_initial(self, x: Any) -> bool:
        return all(getattr(self, name)(x) for name in self._initials)

    def invariant(self, x: Any) -> bool:
        return all(getattr(self, name)(x) for name in self._invariants)

    @property
    def takes_input(self) -> bool:
        return any(r.kind == "input" for r in self._rules)

    def decode_input(self, body: bytes) -> Any:
        if any(r.kind == "input" and _decoded(r.message, body) is not NOT_DECODED for r in self._rules):
            return _Input(body)
        return NOT_DECODED

    def _idle(self, x: Any) -> Idle:
        policy = self.idle
        if callable(policy):
            policy = policy(x)
        if policy is None:
            return Idle.RELEASE if self.takes_input else Idle.REST
        return policy

    def rest(self, view: View, x: Any) -> bool:
        return self._idle(x) is Idle.REST

    def exposed(self, x: Any) -> bool:
        return self._idle(x) is Idle.RELEASE

    def _match(self, view: View, x: Any, event: Any) -> tuple[_Rule, Any] | None:
        """The first handler (declaration order) whose message type, source and guard accept the
        event, with the decoded message."""
        if isinstance(event, ChannelEvent):
            # one occurrence (the default schedule's events); a larger payload matches no handler
            kind, m = "handle", (list(event.value)[0] if event.value.size == 1 else None)
        elif isinstance(event, ExternalEvent) and isinstance(event.value, _Input):
            kind, m = "input", event.value.body
        else:
            return None
        for r in self._rules:
            if r.kind != kind or not r.from_(self.control(x)):
                continue
            msg = _decoded(r.message, m)
            if msg is NOT_DECODED:
                continue
            ctx = HandlerContext(copy.deepcopy(x), view, getattr(event, "ep", None), getattr(event, "input_id", None))
            if r.when is None or r.when(ctx, copy.deepcopy(msg)):
                return r, msg
        return None

    def admit(self, view: View, x: Any, event: Any) -> bool:
        return self._match(view, x, event) is not None

    def handle(self, view: View, x: Any, event: Any) -> Any:
        found = self._match(view, x, event)
        if found is None:  # translate asks admit first; a handler is found again deterministically
            raise ProgramError(f"{self.type}: no handler for {event!r}")
        r, msg = found
        # the handler works on a copy, so its target is checked against the state before it ran
        ctx = HandlerContext(copy.deepcopy(x), view, getattr(event, "ep", None), getattr(event, "input_id", None))
        getattr(self, r.name)(ctx, msg)
        return self._settle(r, x, ctx.state)

    def transition(self, view: View, x: Any) -> Transition | None:
        for r in self._rules:
            if r.kind != "transition" or not r.from_(self.control(x)):
                continue
            if r.when is not None and not r.when(Guard(copy.deepcopy(x), view)):
                continue
            result: dict[str, Any] = {}

            def fragment(ex: Execution, r: _Rule = r) -> None:
                tx = Transaction(ex, copy.deepcopy(x))
                getattr(self, r.name)(tx)
                result["state"] = self._settle(r, x, tx.state)

            return Transition(StateAfter(lambda ex: result["state"]), fragment)
        return None

    def _settle(self, r: _Rule, before: Any, after: Any) -> Any:
        """Applies the rule's target to the control field, and checks the body kept to it."""
        if not isinstance(after, self.State):
            raise ProgramError(f"{self.type}.{r.name}: the state became {after!r}")
        if self.control_field is None:
            return after
        s0, s1 = self.control(before), self.control(after)
        if r.target is None:
            if s1 != s0:
                raise ProgramError(f"{self.type}.{r.name}: changes the control state {s0!r} -> {s1!r} "
                                   "without a target")
        elif len(r.target) == 1:
            (t,) = r.target
            if s1 != s0 and s1 != t:
                raise ProgramError(f"{self.type}.{r.name}: sets {s1!r}; its target is {t!r}")
            setattr(after, self.control_field, t)
        elif s1 not in r.target:
            raise ProgramError(f"{self.type}.{r.name}: must choose a target in {sorted(r.target, key=repr)}, "
                               f"not {s1!r}")
        return after


def _decoded(message: Any, m: bytes | None) -> Any:
    if m is None:
        return NOT_DECODED
    if message is bytes:
        return m
    return message.from_bytes(m)
