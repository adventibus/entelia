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


class BadPrefix(EnteliaError):
    code = "bad_prefix"


class UnknownAlias(EnteliaError):
    code = "unknown_alias"


class UnknownInput(EnteliaError):
    code = "unknown_input"


class AliasInUse(EnteliaError):
    code = "alias_in_use"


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
        IllegalStepError, BadPrefix, UnknownAlias, UnknownInput, AliasInUse, RealizationFailed,
        RightsExhausted, Unavailable, OutcomeUnknown,
    ]
}


class ProgramError(Exception):
    """A program defect found by the SDK, not an API error: a local check failed (legality, or a
    C9 check of a Standard Program, sdk.md §4.5) or the Engine refused the execution. Nothing
    was sent, or nothing was applied; the Worker releases with a ``retry_after_ms`` hint
    (worker.md §4.6)."""
