"""Exceptions named after the API error codes (api.md §2.1, engine.md §17)."""

from __future__ import annotations

from typing import Any


class EnteliaError(Exception):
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


class RepresentationLimit(Exception):
    """Not a program defect: a legal execution whose result exceeds a limit of the representation
    (a count above ``2^64 − 1``, engine.md §4), found by the local check or answered
    ``limit_exceeded``. ``index`` is the step (1-based), ``limit`` the limit's code. Nothing was
    sent, or nothing was applied; the Worker releases with a ``retry_after_ms`` hint."""

    def __init__(self, index: int, limit: str) -> None:
        super().__init__(f"step {index}: the {limit} limit of the representation")
        self.index = index
        self.limit = limit


class EngineDefect(Exception):
    """Not a program defect: the Engine reported one of its own (``realization_failed``) for an
    execution that is not applied. The Worker releases with a ``retry_after_ms`` hint and logs it
    as an error."""


class ProgramError(Exception):
    """A program defect found by the SDK, not an API error: a local check failed (legality, or a
    C9 check of a Standard Program, sdk.md §4.5) or the Engine refused the execution. Nothing
    was sent, or nothing was applied; the Worker releases with a ``retry_after_ms`` hint
    (worker.md §4.6)."""
