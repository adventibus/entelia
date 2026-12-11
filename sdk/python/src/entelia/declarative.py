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
"""

from __future__ import annotations

import copy
import dataclasses
import enum
import functools
import types
import typing
from collections.abc import Callable, Collection, Hashable
from typing import Any, ClassVar, Generic, TypeVar

from . import codec
from .errors import ProgramError
from .execution import Execution
from .program import NOT_DECODED, ChannelEvent, ExternalEvent, StandardProgram, StateAfter, Transition
from .wire import ChannelName, Endpoint, Payload, View

__all__ = [
    "ChildEnds", "Idle", "Message", "Program", "State", "Transaction", "field", "handle", "initial", "invariant",
    "on_input", "transition",
]

field = dataclasses.field


# ---- schema-derived encoding (sdk.md §7.2) -------------------------------------------------------


class _Bad(Exception):
    """A value that is not of the declared type (encoding) or not its encoding (decoding)."""


class _Codec:
    def encode(self, v: Any) -> codec.Value:  # pragma: no cover — every codec overrides
        raise NotImplementedError

    def decode(self, v: codec.Value) -> Any:  # pragma: no cover
        raise NotImplementedError


class _Exact(_Codec):
    """``None``, ``bool``, ``int``, ``str``, ``bytes``: the value itself, of exactly that type."""

    def __init__(self, tp: type) -> None:
        self.tp = tp

    def encode(self, v: Any) -> codec.Value:
        if type(v) is not self.tp:
            raise _Bad(f"{v!r} is not {self.tp.__name__}")
        return v

    decode = encode


class _AnyValue(_Codec):
    """``Any``: a value of the codec's data model, unchanged."""

    def encode(self, v: Any) -> codec.Value:
        try:
            codec.check(v)
        except codec.EncodingError as e:
            raise _Bad(str(e)) from None
        return copy.deepcopy(v)

    def decode(self, v: codec.Value) -> Any:
        return v


class _List(_Codec):
    def __init__(self, item: _Codec, as_tuple: bool = False) -> None:
        self.item, self.as_tuple = item, as_tuple

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, tuple if self.as_tuple else list):
            raise _Bad(f"{v!r} is not a {'tuple' if self.as_tuple else 'list'}")
        return [self.item.encode(i) for i in v]

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, list):
            raise _Bad("not a list")
        items = [self.item.decode(i) for i in v]
        return tuple(items) if self.as_tuple else items


class _Tuple(_Codec):
    """``tuple[A, B, …]``: a list of exactly that many items."""

    def __init__(self, items: list[_Codec]) -> None:
        self.items = items

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, tuple) or len(v) != len(self.items):
            raise _Bad(f"{v!r} is not a {len(self.items)}-tuple")
        return [c.encode(i) for c, i in zip(self.items, v)]

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, list) or len(v) != len(self.items):
            raise _Bad(f"not a {len(self.items)}-item list")
        return tuple(c.decode(i) for c, i in zip(self.items, v))


class _Dict(_Codec):
    def __init__(self, value: _Codec) -> None:
        self.value = value

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, dict) or not all(isinstance(k, str) for k in v):
            raise _Bad(f"{v!r} is not a dict with text keys")
        return {k: self.value.encode(i) for k, i in v.items()}

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, dict):
            raise _Bad("not a map")
        return {k: self.value.decode(i) for k, i in v.items()}


class _Union(_Codec):
    """``A | B | …``: encoded by the first alternative that accepts the value; decoded by the first
    alternative that accepts the encoding and gives the same encoding back."""

    def __init__(self, options: list[_Codec]) -> None:
        self.options = options

    def encode(self, v: Any) -> codec.Value:
        for o in self.options:
            try:
                return o.encode(v)
            except _Bad:
                continue
        raise _Bad(f"{v!r} matches no alternative")

    def decode(self, v: codec.Value) -> Any:
        for o in self.options:
            try:
                x = o.decode(v)
            except _Bad:
                continue
            if self.encode(x) == v:
                return x
        raise _Bad("matches no alternative")


class _Enum(_Codec):
    def __init__(self, tp: type[enum.Enum]) -> None:
        self.tp = tp

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, self.tp):
            raise _Bad(f"{v!r} is not a {self.tp.__name__}")
        return v.value

    def decode(self, v: codec.Value) -> Any:
        try:
            return self.tp(v)
        except (ValueError, TypeError):
            raise _Bad(f"not a {self.tp.__name__}") from None


class _Endpoint(_Codec):
    """An endpoint, as ``Endpoint.to_json()`` (``{"chan", "sign"}``): a name; it transfers nothing."""

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, Endpoint):
            raise _Bad(f"{v!r} is not an Endpoint")
        return v.to_json()

    def decode(self, v: codec.Value) -> Any:
        try:
            e = Endpoint.from_json(v)
        except Exception:  # noqa: BLE001 — any malformed reference is "not an endpoint"
            raise _Bad("not an endpoint") from None
        if e.to_json() != v:
            raise _Bad("not the canonical form of an endpoint")
        return e


class _Record(_Codec):
    """A ``State`` or ``Message``: a map of its fields (and, for a message, its tag)."""

    def __init__(self, cls: type) -> None:
        self.cls = cls

    def fields(self) -> dict[str, _Codec]:
        return self.cls._field_codecs()

    def encode(self, v: Any) -> codec.Value:
        if type(v) is not self.cls:
            raise _Bad(f"{v!r} is not a {self.cls.__name__}")
        out = {name: c.encode(getattr(v, name)) for name, c in self.fields().items()}
        tag = self.cls._tag_entry()
        if tag is not None:
            out[tag[0]] = tag[1]
        return out

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, dict):
            raise _Bad("not a map")
        fields = self.fields()
        tag = self.cls._tag_entry()
        keys = set(v)
        if tag is not None:
            if v.get(tag[0]) != tag[1]:
                raise _Bad("another tag")
            keys.discard(tag[0])
        if not keys <= set(fields):
            raise _Bad(f"unknown fields {sorted(keys - set(fields))}")
        required = {f.name for f in dataclasses.fields(self.cls)
                    if f.default is dataclasses.MISSING and f.default_factory is dataclasses.MISSING}
        if not self.cls._lenient and keys != set(fields) or not required <= keys:
            raise _Bad("missing fields")
        return self.cls(**{name: fields[name].decode(v[name]) for name in keys})


@functools.cache
def _codec_for(tp: Any) -> _Codec:
    if tp is Any:
        return _AnyValue()
    if tp is None or tp is type(None):
        return _Exact(type(None))
    if tp in (bool, int, str, bytes):
        return _Exact(tp)
    if tp is list:
        return _List(_AnyValue())
    if tp is dict:
        return _Dict(_AnyValue())
    if isinstance(tp, type) and issubclass(tp, enum.Enum):
        return _Enum(tp)
    if tp is Endpoint:
        return _Endpoint()
    if isinstance(tp, type) and issubclass(tp, _Record_Base):
        return _Record(tp)
    origin, args = typing.get_origin(tp), typing.get_args(tp)
    if origin is list:
        return _List(_codec_for(args[0]))
    if origin is dict:
        if args[0] is not str:
            raise TypeError(f"a dict state field needs text keys, not {args[0]!r}")
        return _Dict(_codec_for(args[1]))
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return _List(_codec_for(args[0]), as_tuple=True)
        return _Tuple([_codec_for(a) for a in args])
    if origin in (typing.Union, types.UnionType):
        # None first: an optional value encodes None as itself, never through another alternative
        ordered = sorted(args, key=lambda a: a is not type(None))
        return _Union([_codec_for(a) for a in ordered])
    raise TypeError(f"{tp!r} is not a supported state type (sdk.md §7.2)")


def _wrap_mutable_defaults(cls: type) -> None:
    """A list, dict, set or record default becomes a factory of a copy (each instance its own)."""
    for name in cls.__dict__.get("__annotations__", {}):
        default = cls.__dict__.get(name, dataclasses.MISSING)
        if isinstance(default, (list, dict, set)) or isinstance(default, _Record_Base):
            setattr(cls, name, dataclasses.field(default_factory=functools.partial(copy.deepcopy, default)))


class _Record_Base:
    """Common base of ``State`` and ``Message``."""

    _lenient: ClassVar[bool] = False

    def __init_subclass__(cls, **kw: Any) -> None:
        super().__init_subclass__(**kw)
        _wrap_mutable_defaults(cls)
        dataclasses.dataclass(cls)

    @classmethod
    def _field_codecs(cls) -> dict[str, _Codec]:
        cached = cls.__dict__.get("_codecs")
        if cached is None:
            hints = typing.get_type_hints(cls)
            cached = {f.name: _codec_for(hints[f.name]) for f in dataclasses.fields(cls)}
            setattr(cls, "_codecs", cached)
        return cached

    @classmethod
    def _tag_entry(cls) -> tuple[str, str] | None:
        return None

    def to_value(self) -> codec.Value:
        """The value of the codec's data model this record encodes to."""
        try:
            return _Record(type(self)).encode(self)
        except _Bad as e:
            raise ProgramError(f"{type(self).__name__}: {e}") from None

    @classmethod
    def from_value(cls, v: codec.Value) -> Any:
        """The record ``v`` encodes, or ``NOT_DECODED``."""
        try:
            return _Record(cls).decode(v)
        except (_Bad, TypeError):
            return NOT_DECODED


class State(_Record_Base):
    """A program's state ``x``: a dataclass of supported field types (sdk.md §7.2). Its encoding is
    the map of its fields, decoded strictly: exactly these fields, each of its type."""


class Message(_Record_Base):
    """A message: a dataclass whose encoding is the map of its fields plus its tag.

    ``class Add(Message, tag="add")``: the tag (default: the class name) under the key
    ``tag_key`` (default ``"type"``; set on a base class for a protocol, inherited). Decoding needs
    the tag and every field without a default; fields with a default may be absent; unknown fields
    make it another message."""

    _lenient = True
    _tag: ClassVar[str]
    _tag_key: ClassVar[str] = "type"

    def __init_subclass__(cls, tag: str | None = None, tag_key: str | None = None, **kw: Any) -> None:
        if tag_key is not None:
            cls._tag_key = tag_key
        cls._tag = tag if tag is not None else cls.__name__
        super().__init_subclass__(**kw)

    @classmethod
    def _tag_entry(cls) -> tuple[str, str] | None:
        return cls._tag_key, cls._tag

    def payload(self) -> Payload:
        """The payload holding this one message."""
        return Payload([codec.encode(self.to_value())])

    @classmethod
    def from_bytes(cls, m: bytes) -> Any:
        try:
            return cls.from_value(codec.decode(m))
        except codec.EncodingError:
            return NOT_DECODED


def to_payload(value: Any) -> Payload:
    """What ``Transaction.send`` writes: a ``Message``, a ``Payload``, raw ``bytes`` (one message),
    or a value of the codec's data model (one message, its encoding)."""
    if isinstance(value, Message):
        return value.payload()
    if isinstance(value, Payload):
        return value
    if isinstance(value, bytes):
        return Payload([value])
    try:
        return Payload([codec.encode(value)])
    except codec.EncodingError as e:
        raise ProgramError(f"not a message: {e}") from None


# ---- handlers and transitions (sdk.md §7.1, §7.3) -------------------------------------------------


Ctl = Hashable
_ANY: Any = object()


def _controls(v: Any) -> frozenset | None:
    """``None`` (any), or the set of control values ``v`` names."""
    if v is None:
        return None
    if isinstance(v, (set, frozenset, list, tuple)):
        return frozenset(v)
    return frozenset([v])


@dataclasses.dataclass(frozen=True)
class _Rule:
    kind: str  # "handle", "input", "transition"
    name: str
    message: Any  # a Message subclass, bytes, or None for transitions
    source: frozenset | None
    target: frozenset | None
    when: Callable[..., bool] | None

    def from_(self, s: Ctl) -> bool:
        return self.source is None or s in self.source


def _rule(kind: str, message: Any, source: Any, target: Any, when: Any) -> Callable[[Callable], Callable]:
    def mark(f: Callable) -> Callable:
        f._entelia_rule = _Rule(kind, f.__name__, message, _controls(source), _controls(target), when)  # type: ignore[attr-defined]
        return f
    return mark


def handle(message: Any, *, source: Any = None, target: Any = None,
           when: Callable[[Any, Any], bool] | None = None) -> Callable[[Callable], Callable]:
    """A handler of channel messages of type ``message`` (a ``Message`` class, or ``bytes`` for
    every message, raw). ``when(ctx, event)`` is the admission guard: an event no handler admits is
    not read (C9 P-3, deferred admission). ``source``/``target``: the control states it applies in
    and leads to (absent: any / state-preserving)."""
    return _rule("handle", message, source, target, when)


def on_input(message: Any, *, source: Any = None, target: Any = None,
             when: Callable[[Any, Any], bool] | None = None) -> Callable[[Callable], Callable]:
    """A handler of external inputs whose body decodes to ``message`` (``bytes``: every input)."""
    return _rule("input", message, source, target, when)


def transition(*, source: Any = None, target: Any = None,
               when: Callable[[Any], bool] | None = None) -> Callable[[Callable], Callable]:
    """A normal transition, enabled in ``source`` when ``when(ctx)`` holds; the first enabled one in
    declaration order is taken. Its body builds the commit's fragment through a ``Transaction``."""
    return _rule("transition", None, source, target, when)


def invariant(f: Callable) -> Callable:
    """``Inv``: a predicate on the state, checked on every state the SDK writes (C9 P-6)."""
    f._entelia_rule = "invariant"  # type: ignore[attr-defined]
    return f


def initial(f: Callable) -> Callable:
    """``Init``: a predicate an initial state must satisfy, beyond being a state."""
    f._entelia_rule = "initial"  # type: ignore[attr-defined]
    return f


class Idle(enum.Enum):
    """What an executor with nothing to do does (C9 ``Rest``; K4)."""

    REST = "rest"  # an empty commit: it runs again when its context changes (a message arrives)
    RELEASE = "release"  # never rests: it waits for external input, and the right is released


class Guard:
    """What a guard reads: a copy of the state and the view. Changes are discarded."""

    def __init__(self, state: Any, view: View) -> None:
        self.state, self.view = state, view

    def owns(self, ep: Endpoint | None) -> bool:
        return ep is not None and ep in self.view.endpoints


class HandlerContext(Guard):
    """A handler's context: the state to change, the view before the event (C9.3, ``Λ_{i−1}``), the
    endpoint the message was read through (``None`` for an external input) or the input's id.
    A handler has no channel operation: the SDK reads the message (C9.2)."""

    def __init__(self, state: Any, view: View, via: Endpoint | None, input_id: int | None) -> None:
        super().__init__(state, view)
        self.via, self.input_id = via, input_id


@dataclasses.dataclass(frozen=True)
class ChildEnds:
    """A child's own initial ends, as its state may name them: its end of the spawn channel and
    its ends of the link channels (``Transaction.spawn(links=k)``)."""

    spawn: Endpoint
    links: list[Endpoint]


class Transaction:
    """A transition's local execution under construction (C9.3 ``ô``): the operations of one commit
    and the state it ends in. Nothing is sent until the whole commit is built and checked; the
    Engine checks it again. It is not a transaction over anything outside the commit: an external
    call made in a transition body is not undone if the commit is not applied."""

    def __init__(self, ex: Execution, state: Any) -> None:
        self._ex, self.state = ex, state

    @property
    def view(self) -> View:
        """The view reached so far (after the intake and the operations already built)."""
        return self._ex.view

    def owns(self, ep: Endpoint | None) -> bool:
        return ep is not None and self._ex.view is not None and ep in self._ex.view.endpoints

    def send(self, ep: Endpoint, message: Any) -> None:
        """Writes one message on ``ep`` (Compute adding it to the private data, then write)."""
        self._ex.send(ep, to_payload(message))

    def spawn(self, program: Any, state: Any = None, *, sign: str = "+", links: int = 0,
              **fields: Any) -> Any:
        """Creates an executor of ``program``; returns this executor's end of the new channel, or,
        with ``links=k``, ``(end, [l₁ … l_k])``: ``k`` more channels to the child, made right after
        it (``dup`` across the new channel), this executor holding the ``l``'s.

        The child's initial state is ``state``; or ``state(ends)``, a function of the child's own
        ends (``ends.spawn``, ``ends.links``) for a child whose state names them (SEL6
        ``InitLinked``); or ``program``'s state class built from ``fields``."""
        prog = program() if isinstance(program, type) else program
        if state is None:
            state_cls = getattr(prog, "State", None)
            if state_cls is None:
                raise ProgramError(f"{prog.type}: give the child's state")
            state = state_cls(**fields)
        elif fields:
            raise ProgramError("give the child's state or its fields, not both")
        # names of this commit's later allocations (K3.2): comp, spawn, then one dup per link
        child_links = [Endpoint(self._ex.next_name(after=2 + j), "-" if sign == "+" else "+") for j in range(links)]
        build = (lambda e: state(ChildEnds(e.dual, list(child_links)))) if callable(state) else state
        end = self._ex.spawn_typed(prog, build, sign)
        mine = [self._ex.dup(end, sign) for _ in range(links)]
        assert [m.dual for m in mine] == child_links, (mine, child_links)
        return (end, mine) if links else end

    def dup(self, via: Endpoint, sign: str = "+") -> Endpoint:
        """A new channel across ``via``: returns this executor's end; the dual goes to the owner of
        ``via``'s dual."""
        return self._ex.dup(via, sign)

    def xfer(self, ep: Endpoint, via: Endpoint) -> None:
        """Transfers ``ep`` over ``via`` to the owner of ``via``'s dual."""
        self._ex.xfer(ep, via)

    def close(self, chan: ChannelName | Endpoint) -> None:
        self._ex.close(chan.chan if isinstance(chan, Endpoint) else chan)

    def terminate(self) -> None:
        """Ends this executor (``term``): the last operation of the commit; no state is written."""
        self._ex.term()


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
        ctx = HandlerContext(x, view, getattr(event, "ep", None), getattr(event, "input_id", None))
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
