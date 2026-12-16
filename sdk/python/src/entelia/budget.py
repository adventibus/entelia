"""Budgets of an activation (sdk.md §6.3, SDK-02): what one commit and one activation may use.

A ``Budget`` is declared per program and set by the operator per Worker and per executor type. It
only decides **when the Worker stops computing and releases**, never what a commit means: a commit
over a per-commit bound is never sent (a refusal, nothing was applied), and an activation that has
used up an activation bound **yields** between commits (it releases, hint 0, and is offered again).

Five kinds of time are kept apart, because they answer different questions:

- ``compute_ms``: the computation of one commit outside external calls (handlers, guards, codecs,
  fragment construction). Past it the activation is reclaimed as a defect (an endless
  computation). ``None``: bounded by ``stall_ms`` only.
- ``quantum_ms``: the scheduling budget of an activation, checked **only between commits**. It
  never interrupts a computation or an external call in progress: a model call longer than the
  quantum finishes, its commit is sent, and the activation yields after it.
- ``effect_timeout_ms``: the default timeout of an external call made under the effect protocol
  (``entelia.effects``). ``None``: the time left before the stall bound. A call that ignores its
  timeout by more than ``kill_grace_ms`` is reclaimed, and its effect is reported uncertain.
- ``deadline_ms``: a hard deadline on an activation's whole age. ``None``: none.
- ``stall_ms``: the time an activation may go without a commit (formerly ``activation_limit_ms``).
  Past it the activation is reclaimed. ``None``: no stall bound.

What happens to an external call in progress when its activation is reclaimed is the effect
protocol's recovery policy, not a time: a repeatable call is simply discarded, a non-repeatable
one is ``uncertain`` and is never started again by the SDK.
"""

from __future__ import annotations

import dataclasses
import json
from typing import Any

from .errors import BudgetExceeded
from .wire import Read, Write

SERVER_BODY_LIMIT = 16 * 1024 * 1024  # the server's request bound (api.md: 413 above 16 MiB)


class _Unset:
    def __repr__(self) -> str:
        return "UNSET"

    def __reduce__(self) -> str:
        return "UNSET"


UNSET: Any = _Unset()
"""A field a budget does not set: the next layer's value applies (defaults, program, operator)."""

_OPTIONAL = ("compute_ms", "effect_timeout_ms", "deadline_ms", "stall_ms")  # None: no bound


@dataclasses.dataclass(frozen=True)
class Budget:
    """Bounds of one commit and of one activation. Every field is ``UNSET`` unless given; the
    effective budget of a type is ``DEFAULT_BUDGET`` with the program's fields over it, lowered by
    the Worker's ceiling, then the operator's per-type override (``Worker(budgets=…)``)."""

    # one commit: exceeded -> BudgetExceeded before anything is sent (a refusal)
    steps: Any = UNSET  # local steps of one commit
    messages: Any = UNSET  # messages read or written by one commit (read and write steps)
    bytes: Any = UNSET  # the commit request body, as sent
    compute_ms: Any = UNSET  # computation of one commit outside external calls -> reclaim
    # one activation: used up -> yield between commits
    commits: Any = UNSET
    activation_messages: Any = UNSET
    activation_bytes: Any = UNSET
    quantum_ms: Any = UNSET  # wall time since acquire, checked between commits only
    # reclaim (SDK-03)
    stall_ms: Any = UNSET  # time without a commit
    deadline_ms: Any = UNSET  # hard bound on the activation's age
    effect_timeout_ms: Any = UNSET  # default timeout of an external call under the effect protocol
    stop_grace_ms: Any = UNSET  # how long a stopping Worker lets activations finish
    kill_grace_ms: Any = UNSET  # SIGTERM to SIGKILL for a reclaimed process slot

    def over(self, base: Budget) -> Budget:
        """This budget's set fields over ``base``."""
        return Budget(**{f.name: (v if (v := getattr(self, f.name)) is not UNSET else getattr(base, f.name))
                         for f in dataclasses.fields(self)})

    def capped(self, ceiling: Budget) -> Budget:
        """Each field lowered to the ceiling's, where the ceiling sets one (``None`` there: no cap)."""
        out = {}
        for f in dataclasses.fields(self):
            v, c = getattr(self, f.name), getattr(ceiling, f.name)
            if c is UNSET or c is None:
                out[f.name] = v
            elif v is UNSET or v is None:
                out[f.name] = c
            else:
                out[f.name] = min(v, c)
        return Budget(**out)

    def check(self, where: str = "budget") -> Budget:
        """Refuses a budget that could never be kept: a value that is not a positive integer, a
        per-commit bound above its activation bound (so a commit within the per-commit budget always
        fits in a fresh activation), or ``bytes`` at or above the server's request bound."""
        for f in dataclasses.fields(self):
            v = getattr(self, f.name)
            if v is UNSET or (v is None and f.name in _OPTIONAL):
                continue
            if type(v) is not int or v <= 0:
                raise ValueError(f"{where}: {f.name} must be a positive integer" +
                                 (" or None (no bound)" if f.name in _OPTIONAL else "") + f", not {v!r}")
        pairs = [("messages", "activation_messages"), ("bytes", "activation_bytes")]
        for one, total in pairs:
            a, b = getattr(self, one), getattr(self, total)
            if isinstance(a, int) and isinstance(b, int) and a > b:
                raise ValueError(f"{where}: {one} ({a}) above {total} ({b}): a commit could never fit an activation")
        if isinstance(self.bytes, int) and self.bytes >= SERVER_BODY_LIMIT:
            raise ValueError(f"{where}: bytes ({self.bytes}) must be below the server's bound ({SERVER_BODY_LIMIT})")
        return self

    def to_json(self) -> dict[str, Any]:
        return {f.name: getattr(self, f.name) for f in dataclasses.fields(self) if getattr(self, f.name) is not UNSET}


DEFAULT_BUDGET = Budget(
    steps=10_000,
    messages=1_000,
    bytes=8 * 1024 * 1024,
    compute_ms=None,
    commits=64,
    activation_messages=10_000,
    activation_bytes=64 * 1024 * 1024,
    quantum_ms=60_000,
    stall_ms=600_000,
    deadline_ms=None,
    effect_timeout_ms=None,
    stop_grace_ms=30_000,
    kill_grace_ms=5_000,
).check("DEFAULT_BUDGET")
"""The SDK's defaults (decided 2026-12-16): 10 000 steps, 1 000 messages and 8 MiB per commit; 64
commits, 10 000 messages, 64 MiB and a 60 s quantum per activation; 600 s stall; 30 s stop grace;
5 s kill grace."""


def effective(program_budget: Budget | None, ceiling: Budget | None, override: Budget | None,
              where: str = "budget") -> Budget:
    """The budget an activation of a type runs under: the defaults, the program's declaration over
    them, lowered by the Worker's ceiling, then the operator's per-type override over that. Checked."""
    b = (program_budget or Budget()).over(DEFAULT_BUDGET)
    if ceiling is not None:
        b = b.capped(ceiling)
    if override is not None:
        b = override.over(b)
    return b.check(where)


class Meter:
    """What one commit under construction uses so far: steps, messages (read and write steps) and
    the bytes of the steps as encoded for the request (``encoded``, kept and sent). ``limit`` stops
    the construction at the first step over a per-commit bound, before the commit is built."""

    __slots__ = ("steps", "messages", "bytes", "encoded", "budget", "intake")

    def __init__(self, budget: Budget | None = None) -> None:
        self.steps = 0
        self.messages = 0
        self.bytes = 0
        self.encoded: list[str] = []
        self.budget = budget
        self.intake = False  # set by translate while it reads: intake stops at half of each bound

    def add(self, step: Any) -> None:
        text = json.dumps(step.to_json(), separators=(",", ":"))
        self.encoded.append(text)
        self.steps += 1
        self.messages += isinstance(step, (Read, Write))
        self.bytes += len(text) + 1
        b = self.budget
        if b is None:
            return
        for name in ("steps", "messages", "bytes"):
            bound = getattr(b, name)
            if isinstance(bound, int) and getattr(self, name) > bound:
                raise BudgetExceeded(name, getattr(self, name), bound)

    def truncate(self, count: int) -> None:
        """Forgets the steps after the first ``count`` (a helper's steps undone together)."""
        while len(self.encoded) > count:
            text = self.encoded.pop()
            self.steps -= 1
            self.bytes -= len(text) + 1
            self.messages -= text.startswith(('{"op":"read"', '{"op":"write"'))

    def room(self, fraction: float) -> bool:
        """Whether every per-commit measure is still within ``fraction`` of its bound."""
        b = self.budget
        if b is None:
            return True
        return all(not isinstance(getattr(b, n), int) or getattr(self, n) < getattr(b, n) * fraction
                   for n in ("steps", "messages", "bytes"))
