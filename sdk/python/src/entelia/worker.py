"""The Worker runtime (sdk.md §6): the K3 loop over the Engine API, as worker.md specifies it.

A ``Worker`` runs up to ``max_activations`` activations at once, one slot each. Each slot asks for
work with a long-poll acquire, decodes the executor's type from its data, runs the program for
that type on an ``Activation`` and releases. A heartbeat thread renews the leases of every running
activation every ``lease_ms / 3`` and supervises them.

**Isolation** (sdk.md §6.2). ``isolation="process"`` (the default, for production) runs each
slot's programs in a long-lived child process (``entelia.isolation``): a hung or runaway activation
is stopped by killing the child's process group, and the slot gets a new child. Only the parent
talks to the Engine. ``isolation="thread"`` runs programs on the slot threads: for executor
development, tests and embedded use, an explicit choice. A thread cannot be stopped, so a
reclaimed thread is detached as a fenced **zombie** and its slot gets a new thread; past
``max_zombies`` the Worker gives up (sdk.md §6.2). Neither mode is a security sandbox.

**Budgets** (sdk.md §6.3): per commit, a commit over its bound is never sent (a refusal); per
activation, the activation yields between commits; time without a commit, a hard deadline and the
stop grace reclaim it.

**Failures** (sdk.md §6.4, ``entelia.failures``): retry-later, transient, refusal, defect; a
refusal (or a defect repeated on the same view) takes the program's declared refusal transition,
or reports the executor ``stuck``. The SDK never changes a state on its own.

**Effects** (sdk.md §6.5, ``entelia.effects``): external calls run only under the effect protocol.

Failures of the Engine are handled as worker.md §4 says: a lost or uncertain commit response is
settled by the outcome query before anything is resent; unavailability is retried with backoff;
an uncertain acquire is settled by releasing every right the Worker does not know of; a right it
never learns of is never renewed, so it ends by its lease (the Worker always acquires with one).

Nothing a Worker keeps between activations is program state: every activation starts from the
view the Engine gives it (P-7). Failure counts are a per-Worker retry policy, not a global limit.
"""

from __future__ import annotations

import contextvars
import ctypes
import dataclasses
import hashlib
import json
import logging
import os
import random
import signal
import socket
import threading
import time
import warnings
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Protocol

from . import codec, effects, errors
from .budget import UNSET, Budget, Meter, effective
from .client import EngineClient
from .errors import (  # noqa: F401 — ActivationOver, CommitApplied and BudgetSpent are part of this module's API
    ActivationOver,
    BudgetSpent,
    CommitApplied,
    EngineDefect,
    ProgramError,
    RepresentationLimit,
    StopWorker,
)
from .execution import Execution, IllegalStep, check
from .failures import DEFECT, ENGINE, LONGEST, OVER, REFUSAL, RETRY_LATER, TRANSIENT, Failure, classify, default_classify
from .program import StandardProgram, run_standard, translate_refusal
from .wire import Alloc, Dup, Input, Payload, Read, Right, Spawn, Step, View, Write

log = logging.getLogger("entelia.worker")


class Reclaimed(ActivationOver):
    """Raised, best effort, in a thread-mode program whose activation was reclaimed."""


class WorkerFatal(Exception):
    """The Worker cannot go on (``max_zombies`` reached). A supervised Worker exits with status 75
    (``EX_TEMPFAIL``) so that its supervisor restarts it; an embedded one reports this to its host
    (``on_fatal``, and ``run`` raises it), never exiting the host process."""


class Program(Protocol):
    """A Level 1 program: ``run`` commits zero or more times on the activation and returns."""

    type: str

    def run(self, act: Activation) -> None: ...


@dataclass
class Backoff:
    """Exponential backoff with jitter (worker.md §4.5)."""

    initial: float = 0.1
    cap: float = 10.0

    def delays(self):
        delay = self.initial
        while True:
            yield delay * random.uniform(0.5, 1.0)
            delay = min(delay * 2, self.cap)


class ActivationContext:
    """The running activation (sdk.md §6.1): what the Worker knows about it, and what it asks or is
    told for it. Programs and hooks use it through ``current()``; nothing here can change the
    activation. It is the same in a thread and in a process slot: code running in an activation
    reaches the Engine and the Worker only through it, never through the ``Worker`` object, of
    which a process slot has a copy."""

    def __init__(self, act: Any) -> None:
        self._act = act

    @property
    def executor(self) -> str:
        return self._act.right.executor

    @property
    def worker(self) -> str:
        return self._act.right.worker

    @property
    def right(self) -> int:
        """The right's identity ``x``: activations under different rights never share it."""
        return self._act.right.x

    @property
    def n(self) -> int:
        """The number of the next commit under this right."""
        return self._act.right.n

    @property
    def ended(self) -> bool:
        return self._act.ended

    @property
    def stopping(self) -> bool:
        return self._act.stopping

    @property
    def lease_ms(self) -> int:
        """The lease the Worker acquires and renews with."""
        return self._act.lease_ms

    @property
    def lease_left_ms(self) -> float:
        """A lower bound on the time the right's lease has left at the Engine: the lease counted
        from the send time of the last acquire or renewal that succeeded (worker.md §3), on this
        host's monotonic clock. The Engine's lease ends no earlier, up to the two clocks' rates.
        Negative once that bound has passed."""
        a = self._act
        return a.lease_ms - (time.monotonic() - a.renewed) * 1000

    @property
    def budget(self) -> Budget:
        """The activation's effective budget (sdk.md §6.3)."""
        return self._act.budget

    @property
    def budget_left(self) -> dict[str, Any]:
        """What is left of each activation bound: ``commits``, ``activation_messages``,
        ``activation_bytes``, ``quantum_ms``."""
        return self._act.budget_left

    @property
    def should_yield(self) -> bool:
        """The activation has used up its budget: commit nothing more and return (it yields)."""
        return self._act.should_yield

    @property
    def deadline_left_ms(self) -> float | None:
        """The time left before the activation is reclaimed for its stall or hard deadline
        (``None``: no such bound). ``entelia.deadline_timeout`` turns it into a request timeout."""
        return self._act.deadline_left_ms

    def check_live(self) -> None:
        """Raises ``ActivationOver`` if the activation can no longer act (its right is lost, it was
        reclaimed, or the Worker is stopping): a backend calls it before starting an external call."""
        self._act.check_live()

    def outcome(self, x: int, n: int) -> wire.Outcome:
        """What the Engine knows of the commit ``(x, n)``; raises the client's errors."""
        return self._act.outcome(x, n)

    def report(self, part: str, trouble: dict[str, Any] | None) -> None:
        """Says in the Worker's health report that ``part`` has this ``trouble``, or (``None``) none
        (``Worker.report``)."""
        self._act.report(part, trouble)


_current: contextvars.ContextVar[ActivationContext | None] = contextvars.ContextVar("entelia_activation", default=None)


def current() -> ActivationContext | None:
    """The activation the calling code runs in (a program's callbacks, ``on_activation``,
    ``on_activation_end``), else ``None``."""
    return _current.get()


def _running() -> Any:
    """The internal activation (``Activation`` or a process slot's proxy) of the calling code."""
    ctx = _current.get()
    return ctx._act if ctx is not None else None


def _messages(steps: Sequence[Step]) -> int:
    return sum(isinstance(s, (Read, Write)) for s in steps)


def prepare_commit(act: Any, steps: Sequence[Step] | Execution, encoded: list[str] | None,
                   checks: bool) -> tuple[list[Step], list[str]]:
    """The local checks of a commit before it is sent: legality (``check``) and the per-commit
    ``steps`` and ``messages`` bounds; the steps' encoding, made once and sent as it is."""
    if isinstance(steps, Execution):
        meter = steps.meter
        steps = steps.steps
        if encoded is None and meter is not None and len(meter.encoded) == len(steps):
            encoded = meter.encoded
    steps = list(steps)
    if steps and checks:
        try:
            check(act.view, act.right.n, steps)
        except IllegalStep as e:
            raise ProgramError(f"refused locally: {e}") from None
    b = act.budget
    if b is not None:
        if isinstance(b.steps, int) and len(steps) > b.steps:
            raise errors.BudgetExceeded("steps", len(steps), b.steps)
        m = _messages(steps)
        if isinstance(b.messages, int) and m > b.messages:
            raise errors.BudgetExceeded("messages", m, b.messages)
    if encoded is None or len(encoded) != len(steps):
        encoded = [json.dumps(s.to_json(), separators=(",", ":")) for s in steps]
    return steps, list(encoded)


class Activation:
    """One right, as a program sees it (sdk.md §6)."""

    def __init__(self, worker: Worker, right: Right, since: float, budget: Budget | None = None) -> None:
        self._worker = worker
        self.right = right
        self.budget = budget if budget is not None else effective(None, None, None)
        self._ended = False
        # Set when the right is lost: reported ended by a heartbeat, not renewed for a whole lease,
        # or reclaimed. Nothing is sent under it afterwards.
        self.lost = threading.Event()
        self.renewed = since  # monotonic send time of the last acquire or renewal that succeeded
        self.unrenewed = False  # a renewal including this activation has failed since ``renewed``
        now = time.monotonic()
        self.started = now  # the right was granted
        self.progress = now  # the activation's start or its last commit (stall_ms)
        self.compute_since = now  # the computation of the current commit, outside effects (compute_ms)
        self.effect_now: tuple[Any, bool, float, float] | None = None  # (key, repeatable, since, timeout s)
        self.effects_run: list[list[Any]] = []  # [key, repeatable, status] since the last applied commit
        self.started_keys: set[Any] = set()  # non-repeatable effects started under this right
        self.commits = self.messages = self.bytes = 0
        self.spent = False  # an activation bound was used up at the last commit: yield
        self.yielded = False
        self.reclaimed: str | None = None  # why, once reclaimed
        self.waiting_engine = False  # a commit waits for the Engine (unavailable): not a program stall
        self.thread: threading.Thread | None = None
        self.program_type: str | None = None
        self.lost_at = 0.0

    def lose(self) -> None:
        """The right is lost (reported ended, or perhaps expired): nothing more is sent under it."""
        if not self.lost.is_set():
            self.lost_at = time.monotonic()
            self.lost.set()

    # ---- what a program reads ----------------------------------------------------------------------

    @property
    def ended(self) -> bool:
        """The activation is over: its term was committed, or its right was lost (sdk.md §6)."""
        return self._ended or self.lost.is_set()

    @ended.setter
    def ended(self, value: bool) -> None:
        self._ended = value

    @property
    def view(self) -> View:
        """The current view: the acquired one, then the result of this activation's own commits."""
        return self.right.view

    @property
    def stopping(self) -> bool:
        """The Worker is stopping: a program should finish (commit or return) soon."""
        return self._worker._stopping.is_set()

    @property
    def state(self) -> tuple[str, codec.Value] | None:
        return codec.decode_typed(self.view.data)

    @property
    def lease_ms(self) -> int:
        return self._worker.lease_ms

    @property
    def budget_left(self) -> dict[str, Any]:
        b = self.budget
        q = None if b.quantum_ms is None else b.quantum_ms - (time.monotonic() - self.started) * 1000
        return {"commits": b.commits - self.commits, "activation_messages": b.activation_messages - self.messages,
                "activation_bytes": b.activation_bytes - self.bytes, "quantum_ms": q}

    @property
    def should_yield(self) -> bool:
        """An activation bound is used up: commit nothing more (sdk.md §6.3). Checked before
        building a commit; a commit built before it became true is still sent."""
        b = self.budget
        return self.spent or (b.quantum_ms is not None and (time.monotonic() - self.started) * 1000 >= b.quantum_ms)

    def _deadline_at(self) -> tuple[float | None, float | None]:
        b = self.budget
        stall = None if b.stall_ms is None else self.progress + b.stall_ms / 1000
        hard = None if b.deadline_ms is None else self.started + b.deadline_ms / 1000
        return stall, hard

    @property
    def deadline_left_ms(self) -> float | None:
        ats = [a for a in self._deadline_at() if a is not None]
        return (min(ats) - time.monotonic()) * 1000 if ats else None

    def check_live(self) -> None:
        if self.reclaimed is not None:
            raise ActivationOver(f"reclaimed ({self.reclaimed})")
        if self.ended:
            raise ActivationOver("the right has ended")
        if self.stopping:
            raise ActivationOver("the Worker is stopping")

    def outcome(self, x: int, n: int) -> wire.Outcome:
        return self._worker.client.outcome(x, n)

    def report(self, part: str, trouble: dict[str, Any] | None) -> None:
        self._worker.report(part, trouble)

    def snapshot(self) -> dict[str, Any]:
        """What a process slot's proxy reads without a round trip (sdk.md §6.2)."""
        stall, hard = self._deadline_at()
        b = self.budget
        return {"ended": self.ended, "stopping": self.stopping, "spent": self.spent, "lease_ms": self.lease_ms,
                "renewed": self.renewed, "stall_at": stall, "deadline_at": hard,
                "quantum_at": None if b.quantum_ms is None else self.started + b.quantum_ms / 1000,
                "budget_left": self.budget_left}

    def execution(self) -> Execution:
        """A builder on the current view under ``(x, n)``, measured against the commit's budget."""
        return Execution(self.view, self.right.x, self.right.n, Meter(self.budget))

    # ---- what a program does -----------------------------------------------------------------------

    def commit(self, steps: Sequence[Step] | Execution, inputs: Sequence[int] = (), *,
               encoded: list[str] | None = None, checked: bool = False, refusal: bool = False) -> None:
        """Commits a local execution (or ``[]``, the rest). Checked locally first: a refused one
        raises ``ProgramError``; a legal one beyond the representation raises
        ``RepresentationLimit`` (not a ``ProgramError``); one over the commit's budget raises
        ``BudgetExceeded`` and is never sent; a lost right or an unsettled outcome raises
        ``ActivationOver``; a spent activation budget raises ``BudgetSpent``."""
        if self.ended:
            raise ActivationOver("the right has ended")
        if self.spent and not refusal:
            raise BudgetSpent("the activation's budget is spent: it yields")
        if checked:
            steps = list(steps.steps if isinstance(steps, Execution) else steps)
            if encoded is None or len(encoded) != len(steps):
                encoded = [json.dumps(s.to_json(), separators=(",", ":")) for s in steps]
        else:
            steps, encoded = prepare_commit(self, steps, encoded, self._worker.checks)
        inputs = list(inputs)
        body = EngineClient.encode_commit(self.right, encoded, inputs)
        bound = self.budget.bytes
        if isinstance(bound, int) and len(body) > bound:
            raise errors.BudgetExceeded("bytes", len(body), bound)
        self._worker._commit(self, steps, inputs, body)

    def rest(self) -> None:
        """The empty commit: nothing to do on this view (E12.3). Never for an exposed executor that
        waits for input (K4): release instead."""
        self.commit([])

    def inputs(self) -> list[Input]:
        """Pending external inputs of this (exposed) executor, oldest first."""
        return self._held(lambda: self._worker.client.pending_inputs(self.right))

    def output(self, key: str, body: bytes) -> None:
        """Posts an output; only after the commit that produced it was applied (K4). Repeating a
        post is safe: the first output per key is kept."""
        self._held(lambda: self._worker.client.post_output(self.right, key, body))

    def effect(self, fn: Callable[..., Any], *args: Any, key: str | None = None, repeatable: bool = True,
               reserved: int | None = None, timeout_ms: int | None = None, **kwargs: Any) -> Any:
        """``fn(*args, **kwargs)`` under the effect protocol (sdk.md §6.5). A non-repeatable effect
        needs ``key`` and ``reserved``, the right its committed reservation names."""
        return effects.run(self, fn, args, kwargs, key=key, repeatable=repeatable, reserved=reserved,
                           timeout_ms=timeout_ms)

    def _held(self, f: Callable[[], Any]) -> Any:
        """``f`` under the right, which must still be held: nothing is sent under an ended right."""
        def under_the_right() -> Any:  # checked before each attempt: nothing sent once lost
            if self.ended:
                raise ActivationOver("the right has ended")
            return f()

        try:
            return self._worker._retry(under_the_right, idempotent=True)
        except errors.StaleRight:
            self.ended = True
            raise ActivationOver("stale right") from None

    # ---- the runtime's side ------------------------------------------------------------------------

    def _applied(self, messages: int, nbytes: int) -> None:
        """A commit of this activation was applied: progress, budgets, effects settled."""
        now = time.monotonic()
        self.progress = self.compute_since = now
        self.commits += 1
        self.messages += messages
        self.bytes += nbytes
        self.effects_run.clear()
        b = self.budget
        self.spent = (self.commits >= b.commits or b.activation_messages - self.messages < b.messages
                      or b.activation_bytes - self.bytes < b.bytes
                      or (b.quantum_ms is not None and (now - self.started) * 1000 >= b.quantum_ms))

    def _effect_begin(self, key: Any, repeatable: bool, reserved: Any, timeout_ms: Any) -> float:
        """The effect gate (sdk.md §6.5): checks, then records the call as started; returns its
        timeout in seconds."""
        self.check_live()
        if self.spent:
            raise BudgetSpent("the activation's budget is spent: no new external call")
        if not repeatable:
            if key is None:
                raise ProgramError("a non-repeatable effect needs a key")
            if reserved is None:
                raise ProgramError(f"a non-repeatable effect {key!r} without a committed reservation")
            if reserved != self.right.x:
                raise errors.EffectUncertain(key, f"reserved under an earlier right ({reserved}): it may have run")
            if key in self.started_keys:
                raise errors.EffectUncertain(key, "already started under this right")
        left = self.deadline_left_ms
        if left is not None and left <= 0:
            raise ActivationOver("no time left before the activation is reclaimed")
        t = timeout_ms if timeout_ms is not None else self.budget.effect_timeout_ms
        if t is None:
            t = left if left is not None else 3_600_000
        if left is not None:
            t = min(t, left)
        now = time.monotonic()
        self.effect_now = (key, repeatable, now, t / 1000)
        if not repeatable:
            self.started_keys.add(key)
        self.effects_run.append([key, repeatable, "running"])
        return t / 1000

    def _effect_end(self, key: Any, repeatable: bool, status: str) -> None:
        self.effect_now = None
        self.compute_since = time.monotonic()
        for e in reversed(self.effects_run):
            if e[0] == key and e[2] == "running":
                if status == effects.NOT_STARTED:
                    self.effects_run.remove(e)
                    self.started_keys.discard(key)
                else:
                    e[2] = status
                break


@dataclass
class Outcome:
    """How an activation's program ended (``_execute``): ``done``, ``idle`` (nothing to do),
    ``yield``, ``over``, ``failed`` (with ``hint``), ``refused`` (the refusal transition was
    committed), ``stuck`` (the refusal path found none) or ``stopped`` (``StopWorker``). ``notes`` are log lines for the parent."""

    kind: str = "done"
    hint: int | None = None
    failure: Failure | None = None
    notes: list[tuple[int, str]] = dataclasses.field(default_factory=list)
    failure_exc: BaseException | None = None  # a failure found by the parent (a child that exited)
    stop: StopWorker | None = None  # the Worker must host nothing more


def view_digest(view: View) -> str:
    """A short, stable digest of a view: failures are counted per view, and logged with it, so a
    repeated failure is traceable across Workers and restarts."""
    text = json.dumps(view.to_json(), sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def _execute(host: Any, program: Any, act: Any, decide: Callable[[Failure, str], tuple[str, int | None]]) -> Outcome:
    """Runs one activation's program with its hooks (on the slot thread, or in a process slot's
    child) and classifies how it ended. A failure is decided by ``decide`` (the Worker's counts);
    on the refusal path, the program's refusal transition is built and committed here."""
    out = Outcome()
    executor = act.right.executor
    token = _current.set(ActivationContext(act))
    try:
        try:
            host.on_activation(program, act.view.data)
            if isinstance(program, StandardProgram):
                if run_standard(program, act, host.hosted, checks=host.checks):
                    out.kind = "idle"
            elif program.run(act) == "idle":  # nothing committed, not done either: not at once again
                out.kind = "idle"
            if act.yielded or (not act.ended and act.spent):
                out.kind = "yield"
        except StopWorker as e:
            out.kind, out.stop = "stopped", e
        except Exception as e:  # noqa: BLE001 — every failure is classified
            f = classify(e, host.classify)
            if isinstance(e, BudgetSpent):
                out.kind = "yield"
            elif f.kind == OVER:
                out.kind = "over"
                out.notes.append((logging.INFO, f"activation of {executor} over: {e}"))
            else:
                _fail(host, program, act, f, decide, out)
    finally:
        try:
            host.on_activation_end()
        except Exception as e:  # noqa: BLE001 — cleanup never keeps the right
            out.notes.append((logging.WARNING, f"on_activation_end for {executor} failed: {e!r}"))
        _current.reset(token)
    return out


def _fail(host: Any, program: Any, act: Any, f: Failure, decide: Callable, out: Outcome) -> None:
    action, hint = decide(f, view_digest(act.view))
    out.kind, out.failure, out.hint = "failed", f, hint
    if action != "refuse":
        return
    out.kind = "stuck"
    if not isinstance(program, StandardProgram) or act.ended:
        return
    try:
        commit = translate_refusal(program, act.view, act.right.x, act.right.n, f, hosted=host.hosted,
                                   checks=host.checks, meter=Meter(act.budget))
        if commit is None:
            return
        act.commit(commit.steps, encoded=commit.encoded, refusal=True)
        out.kind, out.hint = "refused", None
        out.notes.append((logging.WARNING, f"{program.type} on {act.right.executor}: refusal transition "
                                           f"{commit.rules[-1]!r} committed for {f.kind} {f.code}"))
    except Exception as e:  # noqa: BLE001 — no refusal: the executor is stuck
        out.notes.append((logging.ERROR, f"{program.type} on {act.right.executor}: the refusal transition "
                                         f"could not be committed: {type(e).__name__}: {e}"))


@dataclass
class _Record:
    """What a Worker remembers of one executor's failures (in memory: a per-Worker retry policy)."""

    digest: str | None = None
    defects: int = 0  # consecutive defects on ``digest``
    transients: int = 0
    engine: int = 0
    logged: set = dataclasses.field(default_factory=set)  # (digest, code) refusals already logged
    last_warned: float = 0.0


class Worker:
    """Runs programs on the executors the Engine offers (sdk.md §6, worker.md)."""

    def __init__(
        self,
        engine: str,
        programs: Sequence[Any],
        *,
        token: str | None = None,
        worker_id: str | None = None,
        max_activations: int = 8,
        lease_ms: int = 30_000,
        wait_ms: int = 30_000,
        unknown_type_retry_ms: int = 60_000,
        error_retry_ms: int = 5_000,
        idle_retry_ms: int = 1_000,
        max_error_retry_ms: int = 300_000,
        transient_retry_ms: int = 1_000,
        max_transient_retry_ms: int = 60_000,
        defect_attempts: int = 3,
        backoff: Backoff | None = None,
        checks: bool = True,
        heartbeat_ms: int | None = None,
        isolation: str = "process",
        supervised: bool = False,
        budget: Budget | None = None,
        budgets: Mapping[str, Budget] | None = None,
        stall_ms: Any = UNSET,
        activation_limit_ms: Any = UNSET,
        max_zombies: int | None = None,
        child_max_activations: int = 1_000,
        health_file: str | os.PathLike | None = None,
        on_fatal: Callable[[WorkerFatal], None] | None = None,
        require_failure_contracts: bool = False,
        client: EngineClient | None = None,
        offer_types: bool = True,
    ) -> None:
        self.programs: dict[str, Any] = {}
        for p in programs:
            program = p() if isinstance(p, type) else p
            if program.type in self.programs:
                raise ValueError(f"two programs for the type {program.type!r}")
            self.programs[program.type] = program
        # The Standard Programs this Worker hosts: their spawns are checked to copy initial states.
        self.hosted = {t: p for t, p in self.programs.items() if isinstance(p, StandardProgram)}
        # Offers of these types only (api.md §3.1): a Worker is not offered executors it cannot run.
        self.offer_types = sorted(self.programs) if offer_types and self.programs else None
        self.worker_id = worker_id or f"{socket.gethostname()}/{os.getpid()}/{random.getrandbits(32):08x}"
        self.client = client or EngineClient(engine, token, timeout=max(60.0, wait_ms / 1000 + 10))
        self.max_activations = max_activations
        if type(lease_ms) is not int or lease_ms <= 0:
            raise ValueError("lease_ms: the Worker always acquires with a finite lease (worker.md §3)")
        if isolation not in ("process", "thread"):
            raise ValueError(f"isolation: 'process' or 'thread', not {isolation!r}")
        if isolation == "process" and not hasattr(os, "fork"):
            raise ValueError("isolation='process' needs fork(); use isolation='thread' here")
        # stall_ms, and its deprecated name activation_limit_ms: the Worker's ceiling on it
        if activation_limit_ms is not UNSET:
            if stall_ms is not UNSET:
                raise ValueError("give stall_ms, not also its deprecated name activation_limit_ms")
            warnings.warn("activation_limit_ms is deprecated: use stall_ms", DeprecationWarning, stacklevel=2)
            stall_ms = activation_limit_ms
        if stall_ms is not UNSET and stall_ms is not None and (type(stall_ms) is not int or stall_ms <= 0):
            raise ValueError("stall_ms: a positive time, or None for no limit")
        ceiling = budget or Budget()
        if stall_ms is not UNSET:
            ceiling = dataclasses.replace(ceiling, stall_ms=stall_ms)
        self.ceiling = ceiling.check("Worker budget")
        # stall_ms=None at the Worker: no stall bound at all (the former activation_limit_ms=None)
        self._no_stall = stall_ms is None
        self.overrides = {t: b.check(f"budgets[{t!r}]") for t, b in (budgets or {}).items()}
        self.budgets: dict[str, Budget] = {t: self._effective(t) for t in self.programs}
        self.default_budget = self._effective(None)
        self.stall_ms = self.default_budget.stall_ms
        self.activation_limit_ms = self.stall_ms  # deprecated name, read-only
        self.lease_ms = lease_ms
        self.wait_ms = wait_ms
        self.unknown_type_retry_ms = unknown_type_retry_ms
        self.error_retry_ms = error_retry_ms
        self.idle_retry_ms = idle_retry_ms
        self.max_error_retry_ms = max_error_retry_ms
        self.transient_retry_ms = transient_retry_ms
        self.max_transient_retry_ms = max_transient_retry_ms
        if type(defect_attempts) is not int or defect_attempts < 1:
            raise ValueError("defect_attempts: a positive integer")
        self.defect_attempts = defect_attempts
        self.backoff = backoff or Backoff()
        self.checks = checks
        self.heartbeat_ms = heartbeat_ms or max(1, lease_ms // 3)
        if self.heartbeat_ms <= 0 or self.heartbeat_ms >= lease_ms:
            raise ValueError("heartbeat_ms must be shorter than lease_ms (worker.md §3: every lease_ms / 3)")
        self.isolation = isolation
        self.supervised = supervised
        self.max_zombies = max_activations if max_zombies is None else max_zombies
        self.child_max_activations = child_max_activations
        self.health_file = Path(health_file) if health_file is not None else None
        self.on_fatal = on_fatal
        from .lint import failure_contract_problems  # noqa: PLC0415

        problems = failure_contract_problems(self.programs.values())
        if problems and require_failure_contracts:
            raise ValueError("programs without a failure contract: " + "; ".join(problems))
        for p in problems if supervised else ():
            log.warning("%s", p)
        self._stopping = threading.Event()
        self._stop_time: float | None = None
        self._done = threading.Event()  # every slot has returned
        self._lock = threading.Condition()
        self._active: dict[int, Activation] = {}  # x -> running activation
        self._acquiring = 0  # acquires in flight
        self._settlers = 0  # uncertain acquires being settled: no new acquires meanwhile
        self._known: set[int] = set()
        self._slot_state = threading.local()  # rights this Worker holds and knows of (worker.md §4.2a)
        self._records: dict[str, _Record] = {}  # executor -> its failures, in this Worker's memory
        self._slots: list[threading.Thread] = []
        self._zombies: list[threading.Thread] = []
        self.fatal: WorkerFatal | None = None
        self.stopped_by: StopWorker | None = None  # what an activation stopped this Worker with
        self.reports: dict[str, dict[str, Any] | None] = {}  # part -> its trouble, or None (``report``)
        self.stuck: dict[str, dict[str, Any]] = {}
        self.degraded: dict[str, dict[str, Any]] = {}
        self.uncertain: list[dict[str, Any]] = []
        self.counters = {k: 0 for k in ("activations", "commits", "yields", "reclaims", "refusals", "stuck",
                                        "defects", "transient", "retry_later", "engine", "effects_uncertain",
                                        "effects_discarded", "zombies")}
        self.previous = self._previous_health()
        self.running = 0  # activations running now (for observation)
        self.peak = 0

    def _effective(self, type_: str | None) -> Budget:
        program = self.programs.get(type_) if type_ is not None else None
        b = effective(getattr(program, "budget", None), self.ceiling, self.overrides.get(type_) if type_ else None,
                      f"budget of {type_ or 'the Worker'}")
        if self._no_stall:
            b = dataclasses.replace(b, stall_ms=None)
        return b

    # ---- lifecycle ------------------------------------------------------------------------------

    def run(self) -> None:
        """Runs until ``stop()`` (or SIGINT/SIGTERM when called from the main thread). Raises
        ``WorkerFatal`` if the Worker gave up (an embedded Worker); a supervised one exits with
        status 75 instead."""
        if threading.current_thread() is threading.main_thread():
            for sig in (signal.SIGINT, signal.SIGTERM):
                signal.signal(sig, lambda *_: self.stop())
        beat = threading.Thread(target=self._heartbeats, name="heartbeat", daemon=True)
        with self._lock:
            for i in range(self.max_activations):
                self._start_slot(i)
        beat.start()
        while True:
            with self._lock:
                alive = [t for t in self._slots if t.is_alive() and t not in self._zombies]
            if not alive:
                break
            for t in alive:
                t.join(0.2)
        self._done.set()
        beat.join()
        self._write_health()
        if self.fatal is not None:
            if self.supervised:
                log.critical("worker %s gives up: %s; exiting with status 75 for its supervisor", self.worker_id,
                             self.fatal)
                logging.shutdown()
                os._exit(75)
            if self.on_fatal is not None:
                try:
                    self.on_fatal(self.fatal)
                except Exception as e:  # noqa: BLE001 — the host's callback
                    log.error("on_fatal: %r", e)
            raise self.fatal

    def stop(self) -> None:
        """No new acquires; running activations finish (or release) within ``stop_grace_ms``, then
        ``run`` returns."""
        self._stop_acquiring()

    def _stop_acquiring(self) -> None:
        if self._stop_time is None:
            self._stop_time = time.monotonic()
        self._stopping.set()

    def start(self) -> threading.Thread:
        """Runs in a background thread (for tests and embedding). A fatal error is kept in
        ``fatal`` and given to ``on_fatal``."""
        def run() -> None:
            try:
                self.run()
            except WorkerFatal:
                pass

        t = threading.Thread(target=run, name=f"worker-{self.worker_id}", daemon=True)
        t.start()
        return t

    def _start_slot(self, index: int) -> threading.Thread:
        t = threading.Thread(target=self._slot, args=(index,), name=f"slot-{index}", daemon=True)
        self._slots.append(t)
        t.start()
        return t

    # ---- health (sdk.md §6.4) -----------------------------------------------------------------

    def health(self) -> dict[str, Any]:
        """The Worker's report: its slots, zombies, the executors it found ``stuck`` (refusal path
        without a refusal transition), ``degraded`` (transient failures in a row) and the effects
        it reported ``uncertain``; counters; and ``previous``, the report a former run of this
        Worker left in ``health_file`` (failure counts reset on restart; this keeps them traceable)."""
        with self._lock:
            zombies = sum(t.is_alive() for t in self._zombies)
            return {
                "worker": self.worker_id, "isolation": self.isolation, "supervised": self.supervised,
                "time": time.time(), "running": self.running, "slots": self.max_activations, "zombies": zombies,
                "stopping": self._stopping.is_set(), "fatal": str(self.fatal) if self.fatal else None,
                "stopped_by": str(self.stopped_by) if self.stopped_by else None, "reports": dict(self.reports),
                "stuck": sorted(self.stuck.values(), key=lambda s: s["executor"]),
                "degraded": sorted(self.degraded.values(), key=lambda s: s["executor"]),
                "uncertain": list(self.uncertain[-100:]),
                "counters": dict(self.counters),
                "previous": self.previous,
            }

    def report(self, part: str, trouble: dict[str, Any] | None) -> None:
        """Records in ``health()["reports"]`` that ``part`` (something the Worker's programs depend
        on: a backend, a file) has this ``trouble``, a JSON map, or (``None``) none. Programs and
        hooks call ``current().report``; it runs here, in the Worker's own process, whatever the
        isolation. A subclass may override it to tell someone else as well."""
        with self._lock:
            changed = part not in self.reports or self.reports[part] != trouble
            self.reports[part] = trouble
        if changed and trouble is not None:
            log.error("worker %s: %s: %s", self.worker_id, part, trouble)

    def _previous_health(self) -> dict[str, Any] | None:
        if self.health_file is None or not self.health_file.exists():
            return None
        try:
            old = json.loads(self.health_file.read_text())
        except (OSError, ValueError):
            return None
        return {k: old.get(k) for k in ("worker", "time", "stuck", "degraded", "uncertain", "counters")}

    def _write_health(self) -> None:
        if self.health_file is None:
            return
        try:
            tmp = self.health_file.with_name(self.health_file.name + ".tmp")
            tmp.write_text(json.dumps(self.health(), default=str))
            tmp.replace(self.health_file)
        except OSError as e:
            log.warning("health file %s: %s", self.health_file, e)

    # ---- the K3 loop ----------------------------------------------------------------------------

    def _slot(self, index: int) -> None:
        me = threading.current_thread()
        slot = None
        if self.isolation == "process":
            from .isolation import ProcessSlot  # noqa: PLC0415

            slot = ProcessSlot(self, index)
        delays = self.backoff.delays()
        try:
            while not self._stopping.is_set():
                right = self._acquire(delays)
                if self._answered:
                    delays = self.backoff.delays()  # an answer (a right or 204): the backoff starts again
                if right is None:
                    continue
                if self._stopping.is_set():
                    self._release(right)
                    self._forget(right.x)
                    continue
                self._activate(right, slot)
                if me in self._zombies:
                    return  # reclaimed in thread mode: a replacement slot runs on
        finally:
            if slot is not None:
                slot.close()

    def _acquire(self, delays) -> Right | None:
        with self._lock:
            while self._settlers and not self._stopping.is_set():
                self._lock.wait(0.2)
            if self._stopping.is_set():
                return None
            self._acquiring += 1
        right = None
        self._slot_state.answered = False
        self._slot_state.sent = time.monotonic()
        try:
            right = self.client.acquire(self.worker_id, lease_ms=self.lease_ms, wait_ms=self.wait_ms,
                                        types=self.offer_types)
            self._slot_state.answered = True
        except errors.OutcomeUnknown:
            with self._lock:  # leave the count first: settlers wait for the others to return
                self._acquiring -= 1
                self._settlers += 1
                self._lock.notify_all()
            try:
                self._settle_acquires()
            except Exception as e:  # noqa: BLE001 — unseen rights then end by their leases
                log.error("settling an uncertain acquire failed: %r", e)
                self._sleep(next(delays))
            finally:
                with self._lock:
                    self._settlers -= 1
                    self._lock.notify_all()
            return None
        except (errors.Unavailable, errors.RightsExhausted) as e:
            self._left()
            log.warning("acquire: %s", e)
            self._sleep(next(delays))
            return None
        except Exception as e:  # noqa: BLE001 — a refusal (token, request) or a garbled answer: keep trying, loudly
            self._left()
            log.error("acquire failed: %r", e)
            self._sleep(next(delays))
            return None
        with self._lock:  # known in the same step as leaving the count (no settler sees it unknown)
            self._acquiring -= 1
            if right is not None:
                self._known.add(right.x)
            self._lock.notify_all()
        return right

    @property
    def _answered(self) -> bool:
        return getattr(self._slot_state, "answered", False)

    def _left(self) -> None:
        with self._lock:
            self._acquiring -= 1
            self._lock.notify_all()

    def _forget(self, x: int) -> None:
        with self._lock:
            self._known.discard(x)

    def _settle_acquires(self) -> None:
        """worker.md §4.2a: once the other acquires have returned, release every right of this
        Worker it does not know of."""
        with self._lock:
            while self._acquiring > 0 and not self._stopping.is_set():
                self._lock.wait(0.2)
        with self._lock:  # before the listing: a right forgotten meanwhile is not released twice
            known = set(self._known)
        held = None
        for delay in self.backoff.delays():
            try:
                held = self.client.rights(self.worker_id)
                break
            except (errors.Unavailable, errors.OutcomeUnknown):
                if self._sleep(delay):
                    return  # stopping: unseen rights end by their leases
        for r in held or []:
            if r.x not in known:
                unknown = Right(r.executor, self.worker_id, r.x, r.n, View(Payload.zero), 0)
                log.info("releasing right %s of %s from an uncertain acquire", r.x, r.executor)
                self._release(unknown)

    # ---- lifecycle hooks (sdk.md §6.1): override in a subclass; ``current()`` is set in both ----

    def on_activation(self, program: Any, data: Payload) -> None:
        """Called before ``program`` runs under a new right, with the acquired view's data. An
        exception is the activation's failure: the program does not run, and the right is released
        as for a failing program. In a process slot it runs in the child, like the program."""

    def on_activation_end(self) -> None:
        """Called once every activation is over (whatever its outcome), before its right is
        released; for cleaning up what was kept for that right. Exceptions are logged."""

    def classify(self, exc: BaseException) -> Failure | None:
        """The class of an exception the SDK does not know (a backend's): ``Failure`` or ``None``
        (a defect). Default: ``failures.default_classify`` (network failures are transient)."""
        return default_classify(exc)

    def _activate(self, right: Right, slot: Any = None) -> None:
        decoded = codec.decode_typed(right.view.data)
        program = self.programs.get(decoded[0]) if decoded else None
        budget = self.budgets.get(decoded[0]) if program is not None else self.default_budget
        act = Activation(self, right, getattr(self._slot_state, "sent", time.monotonic()), budget)
        act.thread = threading.current_thread()
        act.program_type = decoded[0] if decoded else None
        with self._lock:
            self._active[right.x] = act
            self.running += 1
            self.peak = max(self.peak, self.running)
            self.counters["activations"] += 1
        out: Outcome | None = None
        try:
            if program is None:
                log.info("no program for %s (type %r)", right.executor, decoded and decoded[0])
                out = Outcome("over", hint=self.unknown_type_retry_ms)
            elif slot is not None:
                out = slot.run(act, program.type)
                if out is not None and out.failure_exc is not None:
                    f = classify(out.failure_exc, None)
                    out.kind, out.failure = "failed", f
                    action, out.hint = self._decide(act, f, view_digest(act.view))
                    if action == "refuse":
                        out.kind = "stuck"
            else:
                out = _execute(self, program, act, lambda f, d: self._decide(act, f, d))
        finally:
            if act.reclaimed is None:  # a reclaimed activation was concluded when it was reclaimed
                with self._lock:
                    self._active.pop(right.x, None)
                    self.running -= 1
                self._conclude(act, out)
            self._forget(right.x)

    def _conclude(self, act: Activation, out: Outcome | None) -> None:
        """Logs, counts and releases an activation that ended (not reclaimed)."""
        executor = act.right.executor
        out = out or Outcome("failed", hint=self._hint_defect(1))
        for level, message in out.notes:
            log.log(level, "%s", message)
        self._report_effects(act)
        hint = out.hint
        if out.stop is not None:
            hint = self.unknown_type_retry_ms  # for a Worker that can host it
            with self._lock:
                first, self.stopped_by = self.stopped_by is None, self.stopped_by or out.stop
            if first:
                log.error("worker %s stops, asked by an activation of %s: %s", self.worker_id, executor, out.stop)
            self._stop_acquiring()
        if out.kind == "idle":
            hint = self.idle_retry_ms
        elif out.kind == "yield":
            hint = 0
            self._count("yields")
        if out.kind in ("done", "idle", "yield", "refused") or (
                out.kind == "over" and not act.lost.is_set() and act.program_type in self.programs):
            with self._lock:  # progress: the failures of this executor are over
                self._records.pop(executor, None)
                self.degraded.pop(executor, None)
                self.stuck.pop(executor, None)
        if out.kind == "refused":
            self._count("refusals")
        elif out.kind == "stuck":
            self._stuck(act, out.failure)
        if not act.ended:
            self._release(act.right, hint)

    def _report_effects(self, act: Activation) -> None:
        """Effects that ran since the activation's last applied commit: their result is not
        committed. Never silent: a non-repeatable one is uncertain, a repeatable one discarded."""
        for key, repeatable, status in act.effects_run:
            if repeatable:
                self._count("effects_discarded")
                log.warning("effect %r of %s (%s): its commit was not applied; result discarded (repeatable)",
                            key, act.right.executor, status)
            else:
                self._count("effects_uncertain")
                entry = {"executor": act.right.executor, "type": act.program_type, "key": key, "right": act.right.x,
                         "status": status, "since": time.time()}
                with self._lock:
                    self.uncertain.append(entry)
                log.error("effect %r of %s under right %s is uncertain (%s): its commit was not applied; "
                          "the SDK never starts it again", key, act.right.executor, act.right.x, status)
        act.effects_run.clear()

    def _count(self, name: str, k: int = 1) -> None:
        with self._lock:
            self.counters[name] += k

    def _stuck(self, act: Activation, f: Failure | None) -> None:
        executor = act.right.executor
        self._count("stuck")
        with self._lock:
            entry = self.stuck.get(executor)
            if entry is None:
                prev = next((s for s in (self.previous or {}).get("stuck") or [] if s.get("executor") == executor), None)
                entry = {"executor": executor, "type": act.program_type, "since": prev["since"] if prev else time.time(),
                         "restarts": (prev.get("restarts", 0) + 1) if prev else 0, "attempts": 0}
                self.stuck[executor] = entry
            entry.update({"class": f.kind if f else DEFECT, "code": f.code if f else "unknown",
                          "message": (f.message if f else "")[:300], "view": view_digest(act.view),
                          "attempts": entry["attempts"] + 1, "last": time.time()})

    def _hint_defect(self, k: int) -> int:
        return min(self.error_retry_ms * 2 ** (k - 1), self.max_error_retry_ms)

    def _decide(self, act: Activation, f: Failure, digest: str) -> tuple[str, int | None]:
        """What a failure of ``act`` leads to (sdk.md §6.4): ``("release", hint)`` or
        ``("refuse", hint)``, the refusal path. Logs it as what it is."""
        executor, ptype = act.right.executor, act.program_type
        where = f"{ptype} on {executor} (view {digest}, worker {self.worker_id})"
        with self._lock:
            rec = self._records.setdefault(executor, _Record())
        if f.kind == RETRY_LATER:
            self._count("retry_later")
            hint = self.max_error_retry_ms if f.after_ms in (None, LONGEST) else min(f.after_ms, self.max_error_retry_ms)
            if f.code == "limit_exceeded" or f.code == "rights_exhausted":
                log.warning("%s: a limit of the implementation: %s", where, f.message)
            else:
                log.info("%s: retry later in %d ms: %s", where, hint, f.message)
            return "release", hint
        if f.kind == TRANSIENT:
            self._count("transient")
            with self._lock:
                rec.transients += 1
                k = rec.transients
            if f.after_ms is not None:
                hint = min(f.after_ms, self.max_error_retry_ms)
            else:
                base = min(self.transient_retry_ms * 2 ** min(k - 1, 30), self.max_transient_retry_ms)
                hint = int(base * random.uniform(0.5, 1.0))
            now = time.time()
            with self._lock:
                d = self.degraded.setdefault(executor, {"executor": executor, "type": ptype, "since": now})
                d.update({"code": f.code, "message": f.message[:300], "in_a_row": k, "next_ms": hint, "last": now})
                warn = k == 1 or (k & (k - 1)) == 0 or now - rec.last_warned >= 60
                if warn:
                    rec.last_warned = now
            if warn:  # rate-limited: the first, then at powers of two or once a minute
                log.warning("%s: transient (%s, %d in a row), retried in %d ms: %s", where, f.code, k, hint, f.message)
            return "release", hint
        if f.kind == ENGINE:
            self._count("engine")
            with self._lock:
                rec.engine += 1
                k = rec.engine
            log.error("%s: an Engine defect: %s", where, f.message)
            return "release", self._hint_defect(k)
        if f.kind == REFUSAL:
            with self._lock:
                first = (digest, f.code) not in rec.logged
                rec.logged.add((digest, f.code))
            if first:
                log.error("%s: refused (%s): %s; the refusal path", where, f.code, f.message)
            return "refuse", self.max_error_retry_ms
        # a defect: counted on its view
        self._count("defects")
        with self._lock:
            if rec.digest == digest:
                rec.defects += 1
            else:
                rec.digest, rec.defects = digest, 1
            k = rec.defects
        if k >= self.defect_attempts:
            log.error("program %s failed on %s %d times on view %s (worker %s): %s; the refusal path", ptype, executor,
                      k, digest, self.worker_id, f.message)
            return "refuse", self.max_error_retry_ms
        log.warning("program %s failed on %s (attempt %d on view %s, worker %s): %s", ptype, executor, k, digest,
                    self.worker_id, f.message)
        return "release", self._hint_defect(k)

    def _release(self, right: Right, hint: int | None = None) -> None:
        def release() -> None:
            try:
                self.client.release(right, retry_after_ms=hint)
            except errors.StaleRight:
                pass  # already gone: the same result

        try:
            self._retry(release, idempotent=True)
        except errors.EnteliaError as e:
            log.warning("release of %s: %s", right.executor, e)

    # ---- commits and their failures (worker.md §4.1, §4.2) ----------------------------------------

    def _commit(self, act: Activation, steps: list[Step], inputs: list[int], body: bytes) -> None:
        right = act.right
        delays = self.backoff.delays()
        uncertain = False  # an earlier attempt of this (right, n) may have been applied
        messages = _messages(steps)
        try:
            while True:
                if act.lost.is_set():
                    raise ActivationOver("the right ended while committing")
                try:
                    result = self.client.commit_body(right, body)
                except errors.Unavailable:
                    act.waiting_engine = True
                    if self._sleep(next(delays)):
                        raise ActivationOver("stopping") from None  # not applied: still held, released
                    continue
                except errors.StaleRight:
                    if uncertain:  # worker.md §4.1: perhaps our own earlier attempt; settle it
                        self._settled(act, steps, self._settle_commit(right), messages, len(body))
                        return
                    act.ended = True
                    raise ActivationOver("stale right") from None
                except errors.IllegalStepError as e:
                    raise ProgramError(f"the Engine refused step {e.index}: {e.premise}") from None
                except errors.LimitExceeded as e:
                    raise RepresentationLimit(e.index, e.limit) from None
                except (errors.OutcomeUnknown, errors.RealizationFailed) as e:  # unknown: §4.2
                    uncertain = True
                    if isinstance(e, errors.RealizationFailed):  # logged whatever the outcome says
                        log.error("the Engine reported a defect on %s: %s", right.executor, e)
                    act.waiting_engine = True
                    outcome = self._settle_commit(right)
                    if outcome == "resend":
                        if isinstance(e, errors.RealizationFailed):  # an Engine fault; it would repeat
                            raise EngineDefect(f"the Engine could not realize the commit: {e}") from None
                        if self._sleep(next(delays)):
                            raise ActivationOver("stopping") from None  # not applied: still held, released
                        continue
                    self._settled(act, steps, outcome, messages, len(body))
                    return
                if result.ended:
                    act.ended = True
                else:
                    act.right = result.right
                act._applied(messages, len(body))
                self._count("commits")
                return
        finally:
            act.waiting_engine = False

    def _settled(self, act: Activation, steps: list[Step], outcome: str, messages: int, nbytes: int) -> None:
        """The outcome of a commit whose answer was lost (worker.md §4.2). Applied: with canonical
        names the view is the locally computed one, and the activation continues at ``n + 1``;
        otherwise the right is released and ``CommitApplied`` raised. Anything else ends it."""
        right = act.right
        if outcome == "resend":  # a 409 after a lost answer, yet not applied: give the right back
            raise ActivationOver("commit refused after a lost answer, not applied")
        if outcome == "unknown":  # stopping before the outcome was known: release (safe to repeat)
            raise ActivationOver("stopping with the commit's outcome unknown")
        if outcome != "applied":
            act.ended = True
            raise ActivationOver(f"commit outcome: {outcome}")
        canonical = all(s.chan == Alloc(right.x, right.n, i)
                        for i, s in enumerate(steps, start=1) if isinstance(s, (Spawn, Dup)))
        if canonical:
            after = check(right.view, right.n, steps) if steps else right.view
            if after is None:
                act.ended = True  # the commit ended the executor
            else:
                act.right = replace(right, n=right.n + 1, view=after)
            act._applied(messages, nbytes)
            self._count("commits")
            return
        act.ended = True
        act.effects_run.clear()  # applied: the effects' results are committed
        self._release(right)
        raise CommitApplied("the commit was applied; its view is not known")

    def _settle_commit(self, right: Right) -> str:
        """Asks the outcome of ``(x, n)`` until it is known: ``applied``, ``rolled_back``, ``over``
        (never applied, never will be), ``beyond_retention`` (forgotten, not answerable: the
        activation ends, the commit is never resent) or ``resend`` (not applied, the right still
        held); or ``unknown`` when the Worker stops first."""
        for delay in self.backoff.delays():
            try:
                o = self.client.outcome(right.x, right.n)
            except (errors.Unavailable, errors.OutcomeUnknown):
                if self._sleep(delay):
                    return "unknown"
                continue
            if o.status == "not_applied":
                return "resend" if o.possible else "over"
            return o.status
        raise AssertionError("unreachable")

    def _retry(self, f: Callable[[], Any], *, idempotent: bool) -> Any:
        """Retries ``f`` on unavailability; on an uncertain outcome too when it is idempotent."""
        retry = (errors.Unavailable, errors.OutcomeUnknown) if idempotent else (errors.Unavailable,)
        for delay in self.backoff.delays():
            try:
                return f()
            except retry:
                if self._sleep(delay):
                    raise
        raise AssertionError("unreachable")

    # ---- leases and supervision (worker.md §3, §4.6; sdk.md §6.2) -----------------------------------

    def _heartbeats(self) -> None:
        """Renews every running activation's lease each ``heartbeat_ms``; a failed renewal is
        tried again sooner, and no renewal waits longer than one period. Supervises the
        activations (``_supervise``) and writes the health file."""
        period = self.heartbeat_ms / 1000
        wait = period
        while not self._done.wait(wait):
            wait = period
            self._supervise()
            self._write_health()
            with self._lock:
                acts = [a for a in self._active.values() if not a.lost.is_set()]
            if not acts:
                continue
            sent = time.monotonic()
            try:
                ended = self.client.heartbeat(self.worker_id, [a.right for a in acts], self.lease_ms,
                                              timeout=period)
            except errors.EnteliaError as e:
                log.warning("heartbeat: %s", e)
                for a in acts:
                    a.unrenewed = True
                wait = min(period, 1.0) / 2
                continue
            gone = {r.x for r in ended}
            for a in acts:
                if a.right.x in gone:
                    log.info("right %s of %s ended", a.right.x, a.right.executor)
                    a.lose()
                else:
                    a.renewed = max(a.renewed, sent)
                    a.unrenewed = False

    def _supervise(self) -> None:
        """Reclaims the activations that must stop (sdk.md §6.2): a right that may have expired (a
        renewal including it failed, none succeeded for a whole lease); no commit for ``stall_ms``;
        an age past ``deadline_ms``; a computation outside effects past ``compute_ms``; an effect
        past its timeout by more than ``kill_grace_ms``; the Worker stopping for ``stop_grace_ms``."""
        now = time.monotonic()
        with self._lock:
            acts = [a for a in self._active.values() if a.reclaimed is None]
        for a in acts:
            b = a.budget
            if a.lost.is_set():
                # Its program learns it at its next SDK call; one that does not return within the
                # kill grace is reclaimed (its slot freed, its computation stopped).
                if now - a.lost_at >= b.kill_grace_ms / 1000:
                    self._reclaim(a, "lost")
            elif a.unrenewed and now - a.renewed >= self.lease_ms / 1000:
                log.warning("right %s of %s not renewed for a whole lease: assumed lost", a.right.x, a.right.executor)
                a.lose()
            elif self._stop_time is not None and now - self._stop_time >= b.stop_grace_ms / 1000:
                log.warning("activation of %s still running %d ms after stop: reclaimed", a.right.executor,
                            b.stop_grace_ms)
                self._reclaim(a, "stopping")
            elif b.stall_ms is not None and now - a.progress >= b.stall_ms / 1000:
                if a.waiting_engine:
                    f = Failure(TRANSIENT, "engine_unavailable", f"the Engine unavailable for {b.stall_ms} ms")
                elif a.effect_now is not None:
                    f = Failure(TRANSIENT, "effect_stalled", f"an external call ({a.effect_now[0]!r}) running "
                                                             f"with no commit for {b.stall_ms} ms")
                else:
                    f = Failure(DEFECT, "stall", f"committed nothing for {b.stall_ms} ms")
                log.warning("activation of %s committed nothing for %d ms: reclaimed", a.right.executor, b.stall_ms)
                self._reclaim(a, "stall", f)
            elif b.deadline_ms is not None and now - a.started >= b.deadline_ms / 1000:
                log.warning("activation of %s past its deadline of %d ms: reclaimed", a.right.executor, b.deadline_ms)
                self._reclaim(a, "deadline", Failure(DEFECT, "deadline", f"running past {b.deadline_ms} ms"))
            elif a.effect_now is not None and now - a.effect_now[2] >= a.effect_now[3] + b.kill_grace_ms / 1000:
                key = a.effect_now[0]
                log.warning("external call %r of %s past its timeout: reclaimed", key, a.right.executor)
                self._reclaim(a, "effect_timeout", Failure(TRANSIENT, "effect_timeout",
                                                           f"an external call ({key!r}) ignored its timeout"))
            elif (b.compute_ms is not None and a.effect_now is None and not a.waiting_engine
                  and now - a.compute_since >= b.compute_ms / 1000):
                log.warning("activation of %s computed for %d ms outside external calls: reclaimed",
                            a.right.executor, b.compute_ms)
                self._reclaim(a, "compute", Failure(DEFECT, "compute", f"computing for {b.compute_ms} ms"))

    def _reclaim(self, act: Activation, reason: str, failure: Failure | None = None) -> None:
        """sdk.md §6.2: (1) nothing more is sent under the right; (2) it is released with the hint
        of its class, from a side thread (if that fails, its lease ends it); (3) the slot is freed;
        (4) the computation is stopped: the process slot's child is killed, or the thread is left
        as a fenced zombie."""
        with self._lock:
            if act.reclaimed is not None or self._active.get(act.right.x) is not act:
                act.lost.set()
                return
            act.reclaimed = reason
            act.lost.set()  # (1)
            self._active.pop(act.right.x, None)
            self.running -= 1
            self.counters["reclaims"] += 1
        hint: int | None = None
        if failure is not None:
            action, hint = self._decide(act, failure, view_digest(act.view))
            if action == "refuse":
                self._stuck(act, failure)
        if act.effect_now is not None:
            log.warning("external call %r of %s in progress at reclaim", act.effect_now[0], act.right.executor)
        self._report_effects(act)
        if reason != "lost" and not act._ended:  # (2)
            threading.Thread(target=self._give_up, args=(act.right, hint), daemon=True).start()
        if self.isolation == "thread":  # (3), (4); in process mode the slot thread kills its child
            self._zombify(act)

    def _zombify(self, act: Activation) -> None:
        t = act.thread
        if t is None or t is threading.current_thread() or not t.is_alive():
            return
        with self._lock:
            self._zombies.append(t)
            self.counters["zombies"] += 1
            stopping = self._stopping.is_set()
            if not stopping:
                index = int(t.name.rsplit("-", 1)[-1]) if t.name.startswith("slot-") else len(self._slots)
                self._start_slot(index)
        try:  # best effort: stops a busy loop, never a thread blocked in a C call
            ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(t.ident), ctypes.py_object(Reclaimed))
        except Exception:  # noqa: BLE001
            pass
        alive = sum(z.is_alive() for z in self._zombies)
        log.warning("activation of %s reclaimed; its thread is a zombie (%d of at most %d)", act.right.executor,
                    alive, self.max_zombies)
        if alive > self.max_zombies:
            self._give_up_worker(WorkerFatal(f"{alive} zombie threads, above max_zombies={self.max_zombies}"))

    def _give_up_worker(self, error: WorkerFatal) -> None:
        """Past the zombie cap: no new acquires, every held right released, then ``run`` ends
        (status 75 when supervised; ``WorkerFatal`` to an embedded host)."""
        with self._lock:
            if self.fatal is not None:
                return
            self.fatal = error
            acts = list(self._active.values())
        log.error("worker %s: %s", self.worker_id, error)
        self._stop_acquiring()
        for a in acts:
            self._reclaim(a, "stopping")

    def _give_up(self, right: Right, hint: int | None) -> None:
        try:
            self.client.release(right, retry_after_ms=hint, timeout=self.heartbeat_ms / 1000)
        except errors.StaleRight:
            pass
        except errors.EnteliaError as e:
            log.info("release of %s: %s; it ends by its lease", right.executor, e)

    def _sleep(self, seconds: float) -> bool:
        """Sleeps unless stopping; ``True`` if the Worker is stopping."""
        return self._stopping.wait(seconds)
