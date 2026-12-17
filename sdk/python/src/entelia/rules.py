"""Program API, internal: the decorators that declare a program's handlers, transitions and
predicates, and the idle policy (sdk.md §7.1, §7.3). See ``entelia.declarative``."""

from __future__ import annotations

import dataclasses
import enum
from collections.abc import Callable, Hashable
from typing import Any, Literal

from .errors import ProgramError

__all__ = ["ABSENT", "OWN", "Fragment", "Idle", "Keyed", "Predicate", "derived", "handle", "initial", "invariant",
           "on_input", "transition"]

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


class _Absent:
    def __repr__(self) -> str:
        return "ABSENT"


ABSENT: Any = _Absent()  # the status of an entry a keyed machine does not have (added, removed)

Moves = tuple[tuple[str, frozenset], ...]


def _moves(moves: Any) -> Moves:
    """``{field: [(from, to)…]}`` as a hashable value, edges checked to be pairs."""
    if not moves:
        return ()
    out = []
    for name, edges in sorted(moves.items()):
        edges = frozenset(tuple(e) for e in edges)
        if not all(len(e) == 2 for e in edges):
            raise TypeError(f"moves[{name!r}]: edges are (from, to) pairs")
        out.append((name, edges))
    return tuple(out)


@dataclasses.dataclass(frozen=True)
class _Rule:
    kind: str  # "handle", "input", "transition"
    name: str
    message: Any  # a Message subclass, bytes, or None for transitions
    source: frozenset | None
    target: frozenset | None
    when: Callable[..., bool] | None
    moves: Moves = ()  # the keyed-machine edges the rule may take, by field
    owner: type | None = None  # the Fragment that declares it; None: the program itself

    def from_(self, s: Ctl) -> bool:
        return self.source is None or s in self.source

    def edges(self, name: str) -> frozenset:
        return next((e for n, e in self.moves if n == name), frozenset())


def _rule(kind: str, message: Any, source: Any, target: Any, when: Any, moves: Any) -> Callable[[Callable], Callable]:
    def mark(f: Callable) -> Callable:
        f._entelia_rule = _Rule(kind, f.__name__, message, _controls(source), _controls(target), when,  # type: ignore[attr-defined]
                                _moves(moves))
        return f
    return mark


def handle(message: Any, *, source: Any = None, target: Any = None,
           when: Callable[[Any, Any], bool] | None = None, moves: Any = None) -> Callable[[Callable], Callable]:
    """A handler of channel messages of type ``message`` (a ``Message`` class, or ``bytes`` for
    every message, raw). ``when(ctx, event)`` is the admission guard: an event no handler admits is
    not read (C9 P-3, deferred admission). ``source``/``target``: the control states it applies in
    and leads to (absent: any / state-preserving). ``moves``: ``{field: [(from, to)…]}``, the edges
    of the program's keyed machines it may take (absent: it changes no entry's status)."""
    return _rule("handle", message, source, target, when, moves)


def on_input(message: Any, *, source: Any = None, target: Any = None,
             when: Callable[[Any, Any], bool] | None = None, moves: Any = None) -> Callable[[Callable], Callable]:
    """A handler of external inputs whose body decodes to ``message`` (``bytes``: every input)."""
    return _rule("input", message, source, target, when, moves)


def transition(*, source: Any = None, target: Any = None,
               when: Callable[[Any], bool] | None = None, moves: Any = None,
               on_refusal: bool = False) -> Callable[[Callable], Callable]:
    """A normal transition, enabled in ``source`` when ``when(ctx)`` holds; the first enabled one in
    the program's rule order is taken (``Program.describe()``). Its body builds the commit's
    fragment through a ``Transaction``.

    ``on_refusal=True`` declares a **refusal transition** (sdk.md §6.4): never taken as a normal
    transition, only by the runtime when a commit of this state on this view cannot progress by
    retrying, on the same view, where its ``source`` and ``when`` allow (the guard also sees
    ``ctx.error``). Its body is ``f(self, tx, error)``; ``error.code`` is a stable code. It is an
    edge of ``R_t`` like the others, checked like every transition."""
    return _rule("refusal" if on_refusal else "transition", None, source, target, when, moves)


# ---- construction (sdk.md §7.5) -------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class Keyed:
    """A keyed machine: one control state per entry of the state field ``field`` — a map (entries by
    key) or a list (entries by ``key(entry)``). ``status`` names the entry's control field; absent,
    the entry itself is its status. An entry the field lacks has status ``ABSENT``. Every change of
    an entry's status (added and removed entries included) must be an edge the rule declares in
    ``moves``; one rule may move several entries."""

    field: str
    status: str | None = None
    key: Callable[[Any], Hashable] | None = None

    def statuses(self, x: Any) -> dict:
        v = getattr(x, self.field)
        if isinstance(v, dict):
            items = list(v.items())
        elif self.key is not None:
            items = [(self.key(e), e) for e in v]
        else:
            raise TypeError(f"Keyed({self.field!r}): a list field needs key=")
        out = {}
        for k, e in items:
            if k in out:
                raise ProgramError(f"Keyed({self.field!r}): two entries with the key {k!r}")
            if self.status is None:
                st = e
            elif isinstance(e, dict) and self.status in e:
                st = e[self.status]
            elif not isinstance(e, dict) and hasattr(e, self.status):
                st = getattr(e, self.status)
            else:
                raise ProgramError(f"Keyed({self.field!r}): the entry {k!r} has no status {self.status!r}")
            try:
                hash(st)
            except TypeError:
                raise ProgramError(f"Keyed({self.field!r}): the status of {k!r} is not hashable: {st!r}") from None
            out[k] = st
        return out


@dataclasses.dataclass(frozen=True)
class _Derived:
    function: Callable[[Any], Ctl]


def derived(function: Callable[[Any], Ctl]) -> Any:
    """``control = derived(f)``: the control state is ``f(state)``, a projection the SDK cannot set.
    A rule's ``target`` is then checked, never applied: the state its body builds must project into
    it (or, without a target, onto the same control state)."""
    return _Derived(function)


class _Own:
    def __repr__(self) -> str:
        return "OWN"


OWN: Any = _Own()  # in a program's ``fragments``: where its own rules go in the order (default: first)


class Fragment:
    """A construction unit of a program: rules (handlers, transitions) and helpers, composed by the
    program's ``fragments`` list, never by inheritance (sdk.md §7.5). ``writes``: the state fields
    its rules may change (checked on every rule it declares); ``needs``: the program methods its
    rules call (checked when the program is defined). Its rules run with the program as ``self``."""

    writes: tuple[str, ...] = ()
    needs: tuple[str, ...] = ()


@dataclasses.dataclass(frozen=True)
class Predicate:
    """A declared predicate of a program instance (``Program.predicates()``): its name, its kind, and
    the only state fields it reads (``None``: it declares none, so it may read any)."""

    name: str
    kind: Literal["invariant", "initial"]
    reads: tuple[str, ...] | None
    function: Callable[[Any], bool] = dataclasses.field(repr=False, compare=False)

    def holds(self, x: Any) -> bool:
        """The predicate on the state ``x``; one that declares its reads sees only those fields."""
        return self.function(ReadView(x, self.reads, self.name) if self.reads is not None else x)


def _predicate(kind: str, f: Callable | None, reads: tuple[str, ...] | None) -> Any:
    def mark(g: Callable) -> Callable:
        g._entelia_rule = kind  # type: ignore[attr-defined]
        g._entelia_reads = tuple(reads) if reads is not None else None  # type: ignore[attr-defined]
        return g
    return mark(f) if f is not None else mark


def invariant(f: Callable | None = None, *, reads: tuple[str, ...] | None = None) -> Any:
    """``Inv``: a predicate on the state, checked on every state the SDK writes (C9 P-6).

    ``reads`` (optional) names the only state fields the predicate reads. The SDK enforces it:
    the predicate is evaluated on a view of the state that refuses every other field
    (``ProgramError``). A creator may rely on it, for example to know that an invariant reading
    only fields every initial state sets alike holds for every initial state
    (``initialization.unsettled``)."""
    return _predicate("invariant", f, reads)


class ReadView:
    """A state restricted to the fields a predicate declares it reads."""

    __slots__ = ("_x", "_reads", "_name")

    def __init__(self, x: Any, reads: tuple[str, ...], name: str) -> None:
        object.__setattr__(self, "_x", x)
        object.__setattr__(self, "_reads", reads)
        object.__setattr__(self, "_name", name)

    def __getattr__(self, field: str) -> Any:
        if field not in self._reads:
            from .errors import ProgramError
            raise ProgramError(f"invariant {self._name} reads {field!r}, not among its declared reads {list(self._reads)}")
        return getattr(self._x, field)

    def __setattr__(self, field: str, value: Any) -> None:
        raise AttributeError("an invariant does not change the state")


def initial(f: Callable | None = None, *, reads: tuple[str, ...] | None = None) -> Any:
    """``Init``: a predicate an initial state must satisfy, beyond being a state. ``reads`` as for
    ``invariant``."""
    return _predicate("initial", f, reads)


class Idle(enum.Enum):
    """What an executor with nothing to do does (C9 ``Rest``; K4)."""

    REST = "rest"  # an empty commit: it runs again when its context changes (a message arrives)
    RELEASE = "release"  # never rests: it waits for external input, and the right is released
