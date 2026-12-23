"""Level 1: local executions with local legality (sdk.md §3, engine.md §4, D3).

``check(view, n, steps)`` is the Engine's ``LExec_n`` algorithm, with its premise names in its
order: the SDK refuses before sending what the Engine would refuse. ``Execution`` builds a legal
local execution one step at a time; each method is one local step (or exactly the listed steps for
a helper) and adds no rule of its own. The Engine checks everything again.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from .errors import RepresentationLimit, _Portable
from .wire import (
    Alloc,
    ChannelName,
    Close,
    Comp,
    Dup,
    Endpoint,
    Payload,
    Read,
    Sign,
    Spawn,
    Step,
    Term,
    View,
    Write,
    Xfer,
    minus,
    plus,
)


class IllegalStep(_Portable, Exception):
    """A local step whose premise fails: ``index`` is 1-based, ``premise`` one of engine.md §4."""

    code = "illegal_step"

    def __init__(self, index: int, premise: str, detail: str = "") -> None:
        super().__init__(f"step {index}: {premise}" + (f" ({detail})" if detail else ""))
        self.index = index
        self.premise = premise


def _sum_is(a: Payload, b: Payload, total: Payload) -> bool:
    return (a + b) == total


def _apply(view: View, step: Step) -> View:
    """One step other than ``term`` on the view reached so far: its premise, then its effect.
    Raises ``ValueError(premise)`` when the premise fails. Counts are unbounded here, as in D3."""
    endpoints = dict(view.endpoints)
    match step:
        case Comp(data):
            return View(data, endpoints)
        case Write(p, rest, value):
            if p not in endpoints:
                raise ValueError("endpoint_not_owned")
            if not _sum_is(rest, value, view.data):
                raise ValueError("data_mismatch")
            if p.dual in endpoints:
                endpoints[p.dual] = endpoints[p.dual] + value
            return View(rest, endpoints)
        case Read(p, rest, value):
            if p not in endpoints:
                raise ValueError("endpoint_not_owned")
            if not _sum_is(rest, value, endpoints[p]):
                raise ValueError("payload_mismatch")
            endpoints[p] = rest
            return View(view.data + value, endpoints)
        case Spawn(init, chan, sign):
            if not init <= view.data:
                raise ValueError("not_contained")
            if view.names(chan):
                raise ValueError("name_in_use")
            endpoints[Endpoint(chan, sign)] = Payload.zero
            return View(view.data, endpoints)
        case Dup(via, chan, sign):
            if via not in endpoints:
                raise ValueError("endpoint_not_owned")
            if view.names(chan):
                raise ValueError("name_in_use")
            endpoints[Endpoint(chan, sign)] = Payload.zero
            if via.dual in endpoints:
                endpoints[Endpoint(chan, sign).dual] = Payload.zero
            return View(view.data, endpoints)
        case Xfer(p, via):
            if p not in endpoints or via not in endpoints:
                raise ValueError("endpoint_not_owned")
            if via.dual not in endpoints:
                del endpoints[p]
            return View(view.data, endpoints)
        case Close(chan):
            if plus(chan) not in endpoints or minus(chan) not in endpoints:
                raise ValueError("endpoint_not_owned")
            if endpoints[plus(chan)] or endpoints[minus(chan)]:
                raise ValueError("close_nonempty")
            del endpoints[plus(chan)]
            del endpoints[minus(chan)]
            return View(view.data, endpoints)
    raise TypeError(f"not a local step: {step!r}")


def _step(observed: View, n: int, local: View | None, step: Step, index: int) -> View | None:
    """One step at position ``index`` on the view reached so far (``None`` after ``term``), with
    ``observed`` the view at observation: the view after it, or ``None`` after ``term``."""
    if local is None:
        raise IllegalStep(index, "step_after_term")
    if isinstance(step, Term):
        if local.endpoints:
            raise IllegalStep(index, "term_not_empty")
        if n != 0:
            raise IllegalStep(index, "term_not_first_commit")
        if not observed.closed():
            raise IllegalStep(index, "term_view_not_closed")
        return None
    try:
        return _apply(local, step)
    except ValueError as e:
        raise IllegalStep(index, str(e)) from None


def check(view: View, n: int, steps: Sequence[Step]) -> View | None:
    """``LExec_n``: the view after the steps, or ``None`` after ``term``; raises ``IllegalStep``.
    Counts are unbounded, as in D3, so every step is checked. A legal execution that reaches a
    view with a count above ``2^64 − 1`` raises ``RepresentationLimit`` at the first step that
    does. Every payload a step carries is part of that view or of the one before it, so no
    payload sent is beyond the range.
    At least one step (D3, ``m ≥ 1``): ``[]`` is the empty commit, not an execution."""
    if not steps:
        raise IllegalStep(0, "empty_execution")
    local: View | None = view
    beyond: int | None = None  # the first step after which a count is beyond the representation
    for i, step in enumerate(steps, start=1):
        local = _step(view, n, local, step, i)
        if beyond is None and local is not None and not _fits(local):
            beyond = i
    if beyond is not None:
        raise RepresentationLimit(beyond, "count")
    return local


def _fits(view: View) -> bool:
    return view.data.fits() and all(h.fits() for h in view.endpoints.values())


class Execution:
    """A local execution under the right ``(x, n)`` on ``view``, built step by step.

    ``view`` is the view reached so far (``None`` after ``term``), ``steps`` the steps, which only
    its methods change: what is committed is what was built and checked. Each method checks its
    premise on the current view (raising ``IllegalStep`` with the position the step would take) and
    appends the step.
    """

    def __init__(self, view: View, x: int, n: int, meter: Any = None) -> None:
        self.observed = view
        self.view: View | None = view
        self._x, self._n = x, n
        self._steps: list[Step] = []
        self._read: tuple[Step, ...] | None = ()  # ``steps`` as last given out; None once they changed
        # ``budget.Meter``: measures each step as it is added; with a budget, the first step over a
        # per-commit bound raises ``BudgetExceeded``. It measures only: a commit is encoded from its steps.
        self.meter = meter

    @property
    def x(self) -> int:
        """The right this execution is built under: it is committed only under it."""
        return self._x

    @property
    def n(self) -> int:
        """The commit this execution is built as: it is committed only as it."""
        return self._n

    def next_name(self, after: int = 0) -> Alloc:
        """``alloc(x, n, i)`` for the position ``i`` of the next step, or of the step ``after``
        steps later: the name the Engine gives the channel a spawn or dup there allocates (K3.2)."""
        return Alloc(self.x, self.n, len(self._steps) + 1 + after)

    @property
    def steps(self) -> tuple[Step, ...]:
        if self._read is None:
            self._read = tuple(self._steps)
        return self._read

    def add(self, step: Step) -> None:
        """Appends any step after checking it on the current view (the premises of ``check``)."""
        view = _step(self.observed, self.n, self.view, step, len(self._steps) + 1)
        if self.meter is not None:
            self.meter.add(step)
        self.view = view
        self._steps.append(step)
        self._read = None

    def undo(self, count: int, view: View | None) -> None:
        """Back to the first ``count`` steps and ``view`` (a helper's steps, undone together)."""
        self.view, self._steps[count:], self._read = view, [], None
        if self.meter is not None:
            self.meter.truncate(count)

    def _current(self) -> View:
        if self.view is None:
            raise IllegalStep(len(self._steps) + 1, "step_after_term")
        return self.view

    # ---- one method per local step (D3) ----------------------------------------------------------

    def compute(self, data: Payload) -> None:
        self.add(Comp(data))

    def write(self, ep: Endpoint, value: Payload) -> None:
        """``write(p, d − value, value)``: the only decomposition the premise allows."""
        view = self._current()
        if ep not in view.endpoints:
            raise IllegalStep(len(self._steps) + 1, "endpoint_not_owned")
        data = view.data
        if not value <= data:
            raise IllegalStep(len(self._steps) + 1, "data_mismatch", "the value is not part of the data")
        self.add(Write(ep, data - value, value))

    def read(self, ep: Endpoint, value: Payload) -> None:
        """``read(p, h(p) − value, value)``."""
        view = self._current()
        if ep not in view.endpoints:
            raise IllegalStep(len(self._steps) + 1, "endpoint_not_owned")
        incoming = view.endpoints[ep]
        if not value <= incoming:
            raise IllegalStep(len(self._steps) + 1, "payload_mismatch", "the value has not arrived")
        self.add(Read(ep, incoming - value, value))

    def spawn(self, init: Payload, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint:
        """A new executor with data ``init`` (a part of the data, which is kept); returns the
        parent's end of the new channel (canonical name unless ``chan`` is given)."""
        chan = self.next_name() if chan is None else chan
        self.add(Spawn(init, chan, sign))
        return Endpoint(chan, sign)

    def duplicate(self, via: Endpoint, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint:
        chan = self.next_name() if chan is None else chan
        self.add(Dup(via, chan, sign))
        return Endpoint(chan, sign)

    def transfer(self, ep: Endpoint, via: Endpoint) -> None:
        self.add(Xfer(ep, via))

    def close(self, chan: ChannelName) -> None:
        self.add(Close(chan))

    def terminate(self) -> None:
        self.add(Term())

    def spawn_data(self, v: Payload, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint:
        """``comp(d + v); spawn(v, chan, sign)`` for a typed initial state ``v`` built elsewhere (an
        initialization descriptor, worker-package.md §5): both steps or neither. That ``v`` is an
        initial state is for its maker to see to (``StandardExecutor.initial``, a descriptor)."""
        if chan is None:
            chan = self.next_name(after=1)
        view, count = self.view, len(self._steps)
        try:
            self.compute(self._current().data + v)
            return self.spawn(v, sign, chan)
        except BaseException:  # an illegal step, a budget, anything: neither step stays
            self.undo(count, view)
            raise

    # ---- helpers, each exactly the listed steps --------------------------------------------------

    def send(self, ep: Endpoint, value: Payload) -> None:
        """``comp(d + value); write(ep, value)``: both steps or, when either fails (an illegal step, a budget),
        neither."""
        view, count = self.view, len(self._steps)
        try:
            self.compute(self._current().data + value)
            self.write(ep, value)
        except BaseException:
            self.undo(count, view)
            raise
