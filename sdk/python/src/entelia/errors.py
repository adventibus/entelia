"""Exceptions named after the API error codes (api.md §2.1, engine.md §17)."""

from __future__ import annotations

from typing import Any


def _rebuild(cls: type, message: str, state: dict[str, Any]) -> BaseException:
    e = cls.__new__(cls)
    e.args = (message,)
    e.__dict__.update(state)
    return e


class _Portable:
    """Pickles by its message and attributes, whatever its constructor takes: SDK exceptions cross
    the pipe between a Worker and its process slots (sdk.md §6.2)."""

    def __reduce__(self) -> Any:
        return _rebuild, (type(self), str(self), dict(self.__dict__))


class EnteliaError(_Portable, Exception):
    """An error answered by the server: its status, code, message and details."""

    code = "error"

    def __init__(self, message: str = "", *, status: int | None = None, details: dict[str, Any] | None = None):
        super().__init__(message)
        self.message = message
        self.status = status
        self.details = details or {}


class Malformed(EnteliaError):
    code = "malformed"


class Unauthorized(EnteliaError):
    code = "unauthorized"


class TooLarge(EnteliaError):
    code = "too_large"


class NotLive(EnteliaError):
    code = "not_live"


class RightHeld(EnteliaError):
    code = "right_held"


class NotExecutable(EnteliaError):
    code = "not_executable"


class StaleRight(EnteliaError):
    code = "stale_right"


class IllegalStepError(EnteliaError):
    """The Engine refused the execution: ``index`` (1-based) and ``premise`` (engine.md §4)."""

    code = "illegal_step"

    @property
    def index(self) -> int:
        return self.details["index"]

    @property
    def premise(self) -> str:
        return self.details["premise"]


class LimitExceeded(EnteliaError):
    """``limit_exceeded``: a legal execution whose result exceeds a limit of the representation,
    at step ``index`` (1-based); ``limit`` is ``count`` (engine.md §4). Nothing was applied."""

    code = "limit_exceeded"

    @property
    def index(self) -> int:
        return self.details["index"]

    @property
    def limit(self) -> str:
        return self.details["limit"]


class BadPrefix(EnteliaError):
    code = "bad_prefix"


class BeyondRetention(EnteliaError):
    """The point or record is below the horizon (a forgotten point); nothing was done."""

    code = "beyond_retention"

    @property
    def horizon(self) -> int | None:
        return (self.details or {}).get("horizon")


class GenerationChanged(EnteliaError):
    """A forget or a guarded restore found another generation (``generation``); nothing was done."""

    code = "generation_changed"

    @property
    def generation(self) -> int | None:
        return (self.details or {}).get("generation")


class UnknownAlias(EnteliaError):
    code = "unknown_alias"


class UnknownInput(EnteliaError):
    code = "unknown_input"


class AliasInUse(EnteliaError):
    code = "alias_in_use"


class Ended(EnteliaError):
    """The alias's executor has ended (G1's committed-data read, ``410``)."""

    code = "ended"


class RealizationFailed(EnteliaError):
    code = "realization_failed"


class RightsExhausted(EnteliaError):
    code = "rights_exhausted"


class Unavailable(EnteliaError):
    """``store_unavailable``: the request had no effect; it may be retried."""

    code = "store_unavailable"


class OutcomeUnknown(EnteliaError):
    """``outcome_unknown``, a timeout or a lost connection: the request may have taken effect;
    settle it before anything else (api.md §2.1)."""

    code = "outcome_unknown"


BY_CODE: dict[str, type[EnteliaError]] = {
    cls.code: cls
    for cls in [
        Malformed, Unauthorized, TooLarge, NotLive, RightHeld, NotExecutable, StaleRight,
        IllegalStepError, LimitExceeded, BadPrefix, BeyondRetention, GenerationChanged, UnknownAlias, UnknownInput, AliasInUse, Ended, RealizationFailed,
        RightsExhausted, Unavailable, OutcomeUnknown,
    ]
}


class RepresentationLimit(_Portable, Exception):
    """Not a program defect: a legal execution whose result exceeds a limit of the representation
    (a count above ``2^64 − 1``, engine.md §4), found by the local check or answered
    ``limit_exceeded``. ``index`` is the step (1-based), ``limit`` the limit's code. Nothing was
    sent, or nothing was applied; the Worker releases with the longest hint and logs it as a limit
    of the implementation (sdk.md §6.4: ``retry_later``, never a refusal)."""

    code = "limit_exceeded"

    def __init__(self, index: int, limit: str) -> None:
        super().__init__(f"step {index}: the {limit} limit of the representation")
        self.index = index
        self.limit = limit


class EngineDefect(_Portable, Exception):
    """Not a program defect: the Engine reported one of its own (``realization_failed``) for an
    execution that is not applied. The Worker releases with a doubling ``retry_after_ms`` hint and
    logs it as an error (sdk.md §6.4: ``engine``)."""

    code = "realization_failed"


class ProgramError(_Portable, Exception):
    """A program defect found by the SDK, not an API error: a local check failed (legality, or a
    C9 check of a Standard Program, sdk.md §4.5) or the Engine refused the execution. Nothing
    was sent, or nothing was applied. A refusal (sdk.md §6.4): the Worker takes the refusal path,
    the program's refusal transition if one applies, else it releases with the longest hint and
    reports the executor stuck (worker.md §4.6)."""

    code = "program_error"


# ---- failure classes (sdk.md §6.4, SDK-05) ---------------------------------------------------------
#
# What a program raises, or the SDK raises for it, decides only **when the Worker stops computing
# and releases** and with which ``retry_after_ms`` hint. None of them changes state: the one state
# change a failure can lead to is a refusal transition the program declares (``refused``), taken
# like any other C9 transition, where its guard allows.


class RetryLater(_Portable, Exception):
    """Nothing is wrong, just not now: the program knows when (a ``Retry-After``, a resource not
    ready). The Worker releases with the hint ``after_ms`` (capped at ``max_error_retry_ms``), logs
    at info, and counts nothing."""

    code = "retry_later"

    def __init__(self, after_ms: int, reason: str = "") -> None:
        super().__init__(reason or f"retry after {after_ms} ms")
        self.after_ms = int(after_ms)
        self.reason = reason


class Transient(_Portable, Exception):
    """An external failure expected to pass (a timeout before anything was sent, a 429, a 503). The
    Worker releases with a transient backoff per executor (1 s doubling to 60 s, with jitter) or
    ``after_ms``. It is never counted as a failure and never becomes a refusal, however long it
    lasts: the executor is reported ``degraded`` instead."""

    code = "transient"

    def __init__(self, reason: str = "", after_ms: int | None = None) -> None:
        super().__init__(reason or "a transient failure")
        self.reason = reason
        self.after_ms = after_ms


class Refusal(_Portable, Exception):
    """This state on this view cannot progress by retrying. The Worker takes the refusal path: the
    program's declared refusal transition, if one applies; otherwise the executor is released with
    the longest hint and reported ``stuck``. ``code`` is a stable code, never a traceback."""

    code = "refused"

    def __init__(self, reason: str = "", code: str | None = None) -> None:
        super().__init__(reason or "refused")
        self.reason = reason
        if code is not None:
            self.code = code


class BudgetExceeded(Refusal):
    """A commit over a per-commit bound (``steps``, ``messages``, ``bytes``): it was never sent
    (sdk.md §6.3). It depends only on the view and the state, so it is a refusal."""

    code = "budget_exceeded"

    def __init__(self, bound: str, used: int, limit: int) -> None:
        super().__init__(f"the commit's {bound} ({used}) over its budget ({limit})")
        self.bound, self.used, self.limit = bound, used, limit


class EffectUncertain(_Portable, Exception):
    """An external effect whose outcome is not known: a non-repeatable call that timed out or lost
    its answer, or one reserved under an earlier right that may have run (sdk.md §6.5). The SDK
    never starts it again; the program decides, in a committed state, what an uncertain effect
    means (for example, answering ``uncertain``). Escaping the program, it is a refusal on that
    view (``effect_uncertain``): only a state change ends it."""

    code = "effect_uncertain"

    def __init__(self, key: str | None, reason: str) -> None:
        super().__init__(f"effect {key!r}: {reason}" if key is not None else reason)
        self.key = key
        self.reason = reason


class StopWorker(_Portable, Exception):
    """Raised by a program or ``Worker.on_activation``: this Worker must host nothing more (for
    example, the system's data are of a format its code does not read). The activation is over, the
    Worker acquires nothing more, and ``run`` returns with this error in ``Worker.stopped_by``. It is
    not a failure of the executor, and not the Worker's own (``WorkerFatal``): starting the same
    Worker again would end the same way."""


class ActivationOver(_Portable, Exception):
    """The activation cannot continue: its right ended (revoked, expired, restored, or ended by
    ``term``), it was reclaimed, a commit's outcome made continuing unsafe, or the Worker is
    stopping. The runtime stops the program and releases the right if it is still held."""

    code = "activation_over"


class CommitApplied(ActivationOver):
    """A commit whose answer was lost was applied (worker.md §4.2), but the Worker cannot continue
    the activation: the execution used names other than the canonical ones, so its view after the
    commit is not known. The runtime has released the right. A program that must act after its
    commits (outputs, K4) derives those actions from its state in a later activation."""


class BudgetSpent(ActivationOver):
    """The activation has used up an activation budget (``commits``, ``activation_messages``,
    ``activation_bytes``, ``quantum_ms``): it yields. Raised by ``commit`` and by the effect gate
    once the budget was spent at the previous commit; a program should check
    ``Activation.should_yield`` before building a commit, and return."""
