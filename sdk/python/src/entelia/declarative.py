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
from .rules import ABSENT, OWN, Ctl, Fragment, Idle, Keyed, Predicate, _Derived, _Rule, derived, handle, initial, invariant, on_input, transition
from .schema import Message, State, _Bad, field
from .transaction import ChildEnds, Guard, HandlerContext, Transaction
from .wire import View

__all__ = [
    "ABSENT", "OWN", "ChildEnds", "Fragment", "Idle", "Keyed", "Message", "Predicate", "Program", "State", "Transaction", "derived",
    "field", "handle", "initial", "invariant", "on_input", "transition",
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
    control_function: ClassVar[Callable[[Any], Ctl] | None] = None  # control = derived(f)
    fragments: ClassVar[tuple[type, ...]] = ()  # Fragment classes, in rule order after the program's own
    keyed: ClassVar[tuple[Keyed, ...]] = ()  # the keyed machines (sdk.md §7.5)
    idle: Any = None  # Idle, a method ``idle(self, state) -> Idle``, or None (the default)
    reservations_field: ClassVar[str | None] = None  # reservations = "<field>": effect reservations (sdk.md §6.5)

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
            cls.control_field, cls.control_function = cls.__dict__["control"], None
            del cls.control  # the method StandardProgram.control applies
        elif "control" in cls.__dict__ and isinstance(cls.__dict__["control"], _Derived):
            cls.control_field, cls.control_function = None, staticmethod(cls.__dict__["control"].function)
            del cls.control
        if "reservations" in cls.__dict__ and isinstance(cls.__dict__["reservations"], str):
            cls.reservations_field = cls.__dict__["reservations"]
            del cls.reservations  # the method Program.reservations applies
        inherited = [k.__name__ for k in cls.__mro__ if k is not Fragment and issubclass(k, Fragment)]
        if inherited:
            raise TypeError(f"{cls.__name__}: fragments are listed in 'fragments', not inherited: {inherited}")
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
        if list(cls.fragments).count(OWN) > 1:
            raise TypeError(f"{cls.__name__}: OWN appears more than once in 'fragments'")
        own, rules = rules, []
        for frag in (cls.fragments if OWN in cls.fragments else (OWN, *cls.fragments)):  # the listed order
            if frag is OWN:
                rules.extend(own)
                continue
            if not (isinstance(frag, type) and issubclass(frag, Fragment)):
                raise TypeError(f"{cls.__name__}: {frag!r} in 'fragments' is not a Fragment")
            missing = [n for n in frag.needs if not callable(getattr(cls, n, None))]
            if missing:
                raise TypeError(f"{cls.__name__}: fragment {frag.__name__} needs {missing}")
            for klass in frag.__mro__:
                if klass in (Fragment, object):
                    continue
                for name, member in klass.__dict__.items():
                    mark = getattr(member, "_entelia_rule", None)
                    if isinstance(mark, _Rule):
                        if name in seen:
                            raise TypeError(f"{cls.__name__}: rule {name!r} of {frag.__name__} is defined twice")
                        seen.add(name)
                        rules.append(dataclasses.replace(mark, owner=frag))
        fields = set(cls.State.field_schemas()) if hasattr(cls, "State") and hasattr(cls.State, "field_schemas") else None
        for frag in cls.fragments:
            if frag is OWN:
                continue
            if fields is not None and not set(frag.writes) <= fields:
                raise TypeError(f"{cls.__name__}: fragment {frag.__name__} writes {sorted(set(frag.writes) - fields)}, "
                                "not fields of the state")
        names = [k.field for k in cls.keyed]
        for r in rules:
            unknown = [n for n, _ in r.moves if n not in names]
            if unknown:
                raise TypeError(f"{cls.__name__}.{r.name}: moves {unknown}, not keyed machines")
        cls._rules, cls._invariants, cls._initials = rules, invariants, initials
        controlled = cls.control_field is not None or cls.control_function is not None
        if not controlled and any(r.source is not None or r.target is not None for r in rules):
            raise TypeError(f"{cls.__name__}: source/target need a control (control = '…' or derived(f))")
        if controlled:
            hs = [r for r in rules if r.kind not in ("transition", "refusal")]
            ts = [r for r in rules if r.kind in ("transition", "refusal")]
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
                    out["transition" if r.kind in ("transition", "refusal") else "handler"].append((s, t, r.name))
        return out

    @classmethod
    def moves(cls, field: str) -> frozenset[tuple[Any, Any]]:
        """The edges ``(status, status)`` the rules declare for the keyed machine ``field``; ``ABSENT``
        is the status of an entry the field lacks (sdk.md §7.6)."""
        if field not in [k.field for k in cls.keyed]:
            raise ProgramError(f"{getattr(cls, 'type', cls.__name__)}: {field!r} is not a keyed machine")
        return frozenset(e for r in cls._rules for e in r.edges(field))

    # ---- the C9 parts, derived -----------------------------------------------------------------

    def encode(self, x: Any) -> codec.Value:
        if not isinstance(x, self.State):
            raise ProgramError(f"{self.type}: the state is a {self.State.__name__}, not {x!r}")
        return x.to_value()

    def decode(self, v: codec.Value) -> Any:
        return self.State.from_value(v)

    def control(self, x: Any) -> Ctl:
        if self.control_function is not None:
            return self.control_function(x)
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
        return all(p.holds(x) for p in self.predicates() if p.kind == "initial")

    def invariant(self, x: Any) -> bool:
        return all(p.holds(x) for p in self.predicates() if p.kind == "invariant")

    def predicates(self) -> tuple[Predicate, ...]:
        """Every declared ``@initial`` and ``@invariant`` predicate (sdk.md §7.6)."""
        return tuple(Predicate(name, kind, getattr(self, name)._entelia_reads, getattr(self, name))
                     for kind, names in (("initial", self._initials), ("invariant", self._invariants))
                     for name in names)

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
        return self.handle_traced(view, x, event)[0]

    def handle_traced(self, view: View, x: Any, event: Any) -> tuple[Any, str | None]:
        found = self._match(view, x, event)
        if found is None:  # translate asks admit first; a handler is found again deterministically
            raise ProgramError(f"{self.type}: no handler for {event!r}")
        r, msg = found
        # the handler works on a copy, so its target is checked against the state before it ran
        ctx = HandlerContext(copy.deepcopy(x), view, getattr(event, "ep", None), getattr(event, "input_id", None))
        self._body(r)(ctx, msg)
        return self._settle(r, x, ctx.state), self._name(r)

    def transition(self, view: View, x: Any) -> Transition | None:
        for r in self._rules:
            if r.kind != "transition" or not r.from_(self.control(x)):
                continue
            if r.when is not None and not r.when(Guard(copy.deepcopy(x), view)):
                continue
            result: dict[str, Any] = {}

            def fragment(ex: Execution, r: _Rule = r) -> None:
                tx = Transaction(ex, copy.deepcopy(x), self)
                self._body(r)(tx)
                result["state"] = self._settle(r, x, tx.state)

            return Transition(StateAfter(lambda ex: result["state"]), fragment, rule=self._name(r))
        return None

    def refused(self, view: View, x: Any, error: Any) -> Transition | None:
        """The first refusal transition (``on_refusal=True``) in rule order whose source and guard
        hold (the guard sees ``ctx.error``), or ``None`` (sdk.md §6.4)."""
        for r in self._rules:
            if r.kind != "refusal" or not r.from_(self.control(x)):
                continue
            if r.when is not None:
                g = Guard(copy.deepcopy(x), view)
                g.error = error
                if not r.when(g):
                    continue
            result: dict[str, Any] = {}

            def fragment(ex: Execution, r: _Rule = r) -> None:
                tx = Transaction(ex, copy.deepcopy(x), self)
                self._body(r)(tx, error)
                result["state"] = self._settle(r, x, tx.state)

            return Transition(StateAfter(lambda ex: result["state"]), fragment, rule=self._name(r))
        return None

    @property
    def declares_refusal(self) -> bool:
        return any(r.kind == "refusal" for r in self._rules)

    def reservations(self, x: Any) -> Any:
        """The effect reservations of ``x``: the field ``reservations`` names (key -> right)."""
        if self.reservations_field is None:
            return {}
        return getattr(x, self.reservations_field)


    def _body(self, r: _Rule) -> Callable:
        """The rule's function, bound to the program: a fragment's rule runs with the program as
        ``self``; the program's own is looked up by name (a subclass's redefinition is the rule)."""
        if r.owner is None:
            return getattr(self, r.name)
        f = next(k.__dict__[r.name] for k in r.owner.__mro__ if r.name in k.__dict__)
        return f.__get__(self)

    @staticmethod
    def _name(r: _Rule) -> str:
        return f"{r.owner.__name__}.{r.name}" if r.owner is not None else r.name

    @classmethod
    def describe(cls) -> dict[str, Any]:
        """The program's construction, for review (sdk.md §7.5): its control, keyed machines (each
        with the edges its rules declare), fragments with their write scopes, and its rules in the
        order a transition is chosen and a handler matched."""
        def show(v: Any) -> Any:
            return sorted(map(repr, v)) if v is not None else None
        control = ({"field": cls.control_field} if cls.control_field else
                   {"derived": cls.control_function.__name__} if cls.control_function else None)
        keyed = {k.field: {"status": k.status, "edges": sorted((repr(a), repr(b)) for a, b in cls.moves(k.field))} for k in cls.keyed}
        rules = [{"kind": r.kind, "rule": cls._name(r),
                  "message": getattr(r.message, "__name__", None) if r.message is not None else None,
                  "source": show(r.source), "target": show(r.target),
                  "moves": {n: sorted((repr(a), repr(b)) for a, b in e) for n, e in r.moves}} for r in cls._rules]
        return {"type": getattr(cls, "type", cls.__name__), "control": control, "keyed": keyed,
                "fragments": [{"fragment": "OWN"} if f is OWN else
                              {"fragment": f.__name__, "writes": list(f.writes), "needs": list(f.needs)}
                              for f in cls.fragments],
                "rules": rules}

    def _settle(self, r: _Rule, before: Any, after: Any) -> Any:
        """The successor state of rule ``r``: its target applied to a field control first, then every
        check on that final state — the control edge, the fragment's write scope, the keyed moves."""
        if not isinstance(after, self.State):
            raise ProgramError(f"{self.type}.{r.name}: the state became {after!r}")
        name = f"{self.type}.{self._name(r)}"
        # 1. Control: a field control gets its single target; a derived one is only checked.
        s0, s1 = self.control(before), self.control(after)
        if self.control_function is not None:
            if r.target is None and s1 != s0:
                raise ProgramError(f"{name}: changes the control state {s0!r} -> {s1!r} without a target")
            if r.target is not None and s1 not in r.target:
                raise ProgramError(f"{name}: reaches {s1!r}, not a target in {sorted(r.target, key=repr)}")
        elif self.control_field is not None:
            if r.target is None:
                if s1 != s0:
                    raise ProgramError(f"{name}: changes the control state {s0!r} -> {s1!r} without a target")
            elif len(r.target) == 1:
                (t,) = r.target
                if s1 != s0 and s1 != t:
                    raise ProgramError(f"{name}: sets {s1!r}; its target is {t!r}")
                setattr(after, self.control_field, t)
            elif s1 not in r.target:
                raise ProgramError(f"{name}: must choose a target in {sorted(r.target, key=repr)}, not {s1!r}")
        # 2. The fragment's write scope, on the final state (the applied target included).
        if r.owner is not None:
            changed = [f for f in self.State.field_schemas() if getattr(before, f) != getattr(after, f)]
            outside = [f for f in changed if f not in r.owner.writes]
            if outside:
                raise ProgramError(f"{name}: changes {outside}, outside its fragment's writes {list(r.owner.writes)}")
        # 3. Every keyed entry whose status changed took an edge the rule declares.
        for k in self.keyed:
            sb, sa = k.statuses(before), k.statuses(after)
            allowed = r.edges(k.field)
            for key in [*sb, *(q for q in sa if q not in sb)]:
                a, b = sb.get(key, ABSENT), sa.get(key, ABSENT)
                if a != b and (a, b) not in allowed:
                    raise ProgramError(f"{name}: moves {k.field}[{key!r}] {a!r} -> {b!r}, not an edge it declares")
        return after

def _decoded(message: Any, m: bytes | None) -> Any:
    if m is None:
        return NOT_DECODED
    if message is bytes:
        return m
    return message.from_bytes(m)
