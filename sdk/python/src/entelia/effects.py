"""The external-effect protocol (sdk.md §6.5, SDK-01): how a program calls an external system
from inside C9 and the Worker, and what the runtime guarantees about such a call.

The rules:

1. Handlers, guards, invariants and codecs are side-effect-free. A transition's fragment is a
   computation over the view; recomputing it is safe.
2. An effectful operation runs only under an explicit execution contract: ``tx.effect(...)`` in a
   transition body, ``act.effect(...)`` in a Level 1 program. Nothing else is an effect the SDK
   knows of.
3. A **repeatable** effect (a read, an idempotent call, a model completion whose result is only
   recorded) may run again when its commit is not applied; its result is then discarded, and the
   discard is reported, never silent.
4. A **non-repeatable** effect runs only after a durable intent: a committed reservation of its
   key under the current right (``tx.reserve(key)`` in an earlier commit of the same activation).
   It runs at most once per reservation: under any later right the reservation is ``uncertain``.
5. An uncertain effect is never retried by the SDK. ``EffectUncertain`` reaches the program, which
   records in a committed state what that means (for example, answering ``uncertain``).
6. No new external call starts once the activation is over: reclaimed, its right lost, the
   Worker stopping, or its activation budget spent (``BudgetSpent``).
7. A lost external answer is not a lost commit answer. A commit whose answer was lost is settled
   by the outcome query (worker.md §4.2), at most once applied (D-3). An external call whose
   answer was lost is ``uncertain`` (non-repeatable) or simply failed (repeatable); nothing in the
   Engine settles it.

Before an effect starts, the runtime checks what it can: the activation is live and not
stopping, its budget is not spent (so the commit after the effect will be sent: a commit started
within budget is never dropped for an activation budget), the per-commit budget of the steps
already built, and the time left before the stall or hard deadline (the call's timeout is capped
to it). What it cannot check, a fan-out after the call that exceeds the per-commit budget, ends
in a refused commit: the effect is then reported (``uncertain`` for a non-repeatable effect,
``discarded`` for a repeatable one) in the Worker's log and health report, never dropped silently.
"""

from __future__ import annotations

import contextvars
import time
from collections.abc import Callable
from typing import Any

from . import errors

_deadline: contextvars.ContextVar[float | None] = contextvars.ContextVar("entelia_effect_deadline", default=None)

NOT_STARTED, DONE, FAILED, UNCERTAIN = "not_started", "done", "failed", "uncertain"


def _not_sent(e: BaseException) -> bool:
    """The call certainly did not reach the external system (no connection was made)."""
    try:
        import httpx  # noqa: PLC0415

        if isinstance(e, httpx.ConnectError):
            return True
    except ImportError:  # pragma: no cover
        pass
    import urllib.error  # noqa: PLC0415

    if isinstance(e, urllib.error.URLError) and isinstance(getattr(e, "reason", None), ConnectionRefusedError):
        return True
    return isinstance(e, (ConnectionRefusedError, errors.Unavailable))


def _lost_answer(e: BaseException) -> bool:
    """The call may have reached the external system, and its answer is not known."""
    try:
        import httpx  # noqa: PLC0415

        if isinstance(e, httpx.TransportError):
            return True
    except ImportError:  # pragma: no cover
        pass
    import urllib.error  # noqa: PLC0415

    if isinstance(e, urllib.error.HTTPError):
        return False  # an answer
    return isinstance(e, (TimeoutError, ConnectionError, urllib.error.URLError, errors.OutcomeUnknown))


def run(act: Any, fn: Callable[..., Any], args: tuple, kwargs: dict, *, key: str | None, repeatable: bool,
        reserved: int | None, timeout_ms: int | None, meter: Any = None) -> Any:
    """``fn(*args, **kwargs)`` under the effect protocol on the activation ``act`` (the internal
    one: ``Activation`` or a process slot's proxy). Without an activation (a unit test of a
    translation), a repeatable effect simply runs; a non-repeatable one is refused."""
    if act is None:
        if not repeatable:
            raise errors.ProgramError(f"a non-repeatable effect {key!r} outside an activation")
        return fn(*args, **kwargs)
    if meter is not None and not meter.room(1.0):  # the steps built so far are already at a bound
        raise errors.BudgetExceeded("steps before an effect", meter.steps, getattr(meter.budget, "steps", 0))
    timeout_s = act._effect_begin(key, repeatable, reserved, timeout_ms)
    token = _deadline.set(time.monotonic() + timeout_s)
    status = DONE
    try:
        return fn(*args, **kwargs)
    except BaseException as e:
        if repeatable:
            status = FAILED
            raise
        if _not_sent(e):
            status = NOT_STARTED
            raise
        if _lost_answer(e):
            status = UNCERTAIN
            raise errors.EffectUncertain(key, f"no answer ({type(e).__name__}: {e})") from e
        status = FAILED  # a definite answer: the program knows what happened
        raise
    finally:
        _deadline.reset(token)
        act._effect_end(key, repeatable, status)


def deadline_timeout(default: float) -> float:
    """A timeout in seconds for one external request: ``default``, lowered to what the current
    effect and activation have left (``current().deadline_left_ms``). Backends use it in place of
    fixed timeouts, so that a call ends before its activation is reclaimed. At least 1 ms."""
    left = default
    d = _deadline.get()
    now = time.monotonic()
    if d is not None:
        left = min(left, d - now)
    from .worker import current  # noqa: PLC0415

    ctx = current()
    if ctx is not None:
        dl = ctx.deadline_left_ms
        if dl is not None:
            left = min(left, dl / 1000)
    return max(left, 0.001)
