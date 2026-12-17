"""Failure classes (sdk.md §6.4, SDK-05): what the Worker does when a program, a hook or the SDK
raises.

| class | Worker action | counted |
|---|---|---|
| ``retry_later`` | release with the exact hint (capped at ``max_error_retry_ms``); info log | no |
| ``transient`` | release with the transient backoff (1 s doubling, cap 60 s, jitter) or the given hint; ``degraded`` | no; never a refusal |
| ``refusal`` | the refusal path: the program's declared refusal transition where its guard allows, else the longest hint and ``stuck`` | — |
| ``defect`` | the doubling hint; after ``defect_attempts`` on the same view, the refusal path | yes |
| ``engine`` | an Engine defect: doubling hint, error log | no |
| ``over`` | the activation is over (its right ended, or it yields): release if still held | no |

``classify(exc)`` gives the class of every SDK exception by the table ``SDK_CLASSES`` (a test keeps
it complete), then asks the Worker's ``classify`` hook for anything else (``default_classify``
recognizes the usual transient network failures), and calls the rest defects.
"""

from __future__ import annotations

import dataclasses
import email.utils
import time
from collections.abc import Callable
from typing import Any

from . import errors
from .execution import IllegalStep

RETRY_LATER, TRANSIENT, REFUSAL, DEFECT, ENGINE, OVER = "retry_later", "transient", "refusal", "defect", "engine", "over"
KINDS = (RETRY_LATER, TRANSIENT, REFUSAL, DEFECT, ENGINE, OVER)
LONGEST = -1  # after_ms: the Worker's longest hint (max_error_retry_ms)


@dataclasses.dataclass(frozen=True)
class Failure:
    """A classified failure: its ``kind`` (one of ``KINDS``), a stable ``code`` (never a
    traceback), a message for the log, and the hint it asks for (``None``: the class's own;
    ``LONGEST``: ``max_error_retry_ms``)."""

    kind: str
    code: str
    message: str = ""
    after_ms: int | None = None

    def to_json(self) -> dict[str, Any]:
        return dataclasses.asdict(self)


# Every exception the SDK raises, or maps from an API error code, and its class. Order matters only
# for subclasses: the first entry the exception is an instance of applies.
SDK_CLASSES: list[tuple[type[BaseException], str, int | None]] = [
    (errors.ActivationOver, OVER, None),  # BudgetSpent, CommitApplied included
    (errors.StopWorker, OVER, None),  # and the Worker stops (sdk.md §6.1)
    (errors.RetryLater, RETRY_LATER, None),
    (errors.Transient, TRANSIENT, None),
    (errors.EffectUncertain, REFUSAL, None),
    (errors.Refusal, REFUSAL, None),  # BudgetExceeded included
    (errors.ProgramError, REFUSAL, None),  # a local check: depends only on the view and the state
    (IllegalStep, REFUSAL, None),
    (errors.RepresentationLimit, RETRY_LATER, LONGEST),  # not a defect; can clear when others move
    (errors.EngineDefect, ENGINE, None),
    # API error codes (errors.BY_CODE)
    (errors.IllegalStepError, REFUSAL, None),
    (errors.TooLarge, REFUSAL, None),
    (errors.LimitExceeded, RETRY_LATER, LONGEST),
    (errors.RightsExhausted, RETRY_LATER, LONGEST),
    (errors.RealizationFailed, ENGINE, None),
    (errors.Unavailable, TRANSIENT, None),
    (errors.OutcomeUnknown, TRANSIENT, None),
    (errors.StaleRight, OVER, None),
    (errors.NotLive, OVER, None),
    (errors.RightHeld, OVER, None),
    (errors.NotExecutable, OVER, None),
    (errors.Unauthorized, RETRY_LATER, LONGEST),  # the Worker's credential, not the program
    (errors.Malformed, DEFECT, None),
    (errors.BadPrefix, DEFECT, None),
    (errors.BeyondRetention, DEFECT, None),
    (errors.GenerationChanged, DEFECT, None),
    (errors.UnknownAlias, DEFECT, None),
    (errors.UnknownInput, DEFECT, None),
    (errors.AliasInUse, DEFECT, None),
    (errors.Ended, DEFECT, None),
    (errors.EnteliaError, DEFECT, None),
]


def _code(exc: BaseException) -> str:
    code = getattr(exc, "code", None)
    return code if isinstance(code, str) and code else type(exc).__name__


def sdk_class(exc: BaseException) -> Failure | None:
    """The class of an SDK exception (``SDK_CLASSES``), or ``None`` for any other."""
    for cls, kind, after in SDK_CLASSES:
        if isinstance(exc, cls):
            if isinstance(exc, (errors.RetryLater, errors.Transient)):
                after = exc.after_ms
            return Failure(kind, _code(exc), str(exc), after)
    return None


TRANSIENT_STATUS = {408, 425, 429}


def _retry_after(headers: Any) -> int | None:
    """``Retry-After`` in ms (seconds or an HTTP date), or ``None``."""
    value = headers.get("retry-after") if headers is not None else None
    if not value:
        return None
    try:
        return max(0, int(float(value) * 1000))
    except ValueError:
        pass
    try:
        when = email.utils.parsedate_to_datetime(value).timestamp()
    except (TypeError, ValueError):
        return None
    return max(0, int((when - time.time()) * 1000))


def default_classify(exc: BaseException) -> Failure | None:
    """Transient for the usual network failures of a backend: ``TimeoutError``, ``ConnectionError``,
    httpx transport errors, and HTTP 408, 425, 429 and 5xx (``httpx.HTTPStatusError``,
    ``urllib.error.HTTPError``), with their ``Retry-After``. Anything else: ``None``.

    A timeout or a lost answer of a call that may already have had its effect is not transient:
    under the effect protocol a non-repeatable call raises ``EffectUncertain`` instead."""
    status, headers = None, None
    try:
        import httpx  # noqa: PLC0415
    except ImportError:  # pragma: no cover
        httpx = None  # type: ignore[assignment]
    if httpx is not None:
        if isinstance(exc, httpx.HTTPStatusError):
            status, headers = exc.response.status_code, exc.response.headers
        elif isinstance(exc, httpx.TransportError):
            return Failure(TRANSIENT, "network", str(exc) or type(exc).__name__)
    import urllib.error  # noqa: PLC0415

    if isinstance(exc, urllib.error.HTTPError):
        status, headers = exc.code, exc.headers
    elif isinstance(exc, urllib.error.URLError):
        return Failure(TRANSIENT, "network", str(exc))
    if status is not None:
        if status in TRANSIENT_STATUS or 500 <= status <= 599:
            return Failure(TRANSIENT, f"http_{status}", str(exc), _retry_after(headers))
        return None
    if isinstance(exc, (TimeoutError, ConnectionError)):
        return Failure(TRANSIENT, "timeout" if isinstance(exc, TimeoutError) else "network", str(exc) or type(exc).__name__)
    return None


def classify(exc: BaseException, hook: Callable[[BaseException], Failure | None] | None = None) -> Failure:
    """The class of ``exc``: the SDK's table, then ``hook`` (the Worker's ``classify``), else a
    defect."""
    found = sdk_class(exc)
    if found is not None:
        return found
    if hook is not None:
        found = hook(exc)
        if found is not None:
            if found.kind not in KINDS:
                raise ValueError(f"classify: {found.kind!r} is not a failure class")
            return found
    return Failure(DEFECT, type(exc).__name__, str(exc) or repr(exc))
