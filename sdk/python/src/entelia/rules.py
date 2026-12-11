"""Program API, internal: the decorators that declare a program's handlers, transitions and
predicates, and the idle policy (sdk.md §7.1, §7.3). See ``entelia.declarative``."""

from __future__ import annotations

import dataclasses
import enum
from collections.abc import Callable, Hashable
from typing import Any

__all__ = ["Idle", "handle", "initial", "invariant", "on_input", "transition"]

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
