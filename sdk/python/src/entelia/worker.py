"""The Worker runtime (sdk.md §6): the K3 loop over the Engine API, as worker.md specifies it.

A ``Worker`` runs up to ``max_activations`` activations at once, one thread each. Each slot asks
for work with a long-poll acquire, decodes the executor's type from its data, runs the program for
that type on an ``Activation`` and releases. A heartbeat thread renews the leases of every running
activation every ``lease_ms / 3``; an activation whose leases could not be renewed for ``lease_ms``,
or that commits nothing for ``activation_limit_ms``, is abandoned and its right given up (worker.md
§3, §4.6). Failures are handled as worker.md §4 says: a lost or uncertain
commit response is settled by the outcome query before anything is resent; unavailability is
retried with backoff; a program that fails is released with a ``retry_after_ms`` hint; an
uncertain acquire is settled by releasing every right the Worker does not know of; a right it
never learns of is never renewed, so it ends by its lease (the Worker always acquires with one).

Nothing a Worker keeps between activations is program state: every activation starts from the
view the Engine gives it (P-7).
"""

from __future__ import annotations

import contextvars
import logging
import os
import random
import signal
import socket
import threading
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from typing import Any, Protocol

from . import codec, errors
from .client import EngineClient
from .errors import EngineDefect, ProgramError, RepresentationLimit
from .execution import Execution, IllegalStep, check
from .program import StandardProgram, run_standard
from .wire import Alloc, Dup, Input, Payload, Right, Spawn, Step, View

log = logging.getLogger("entelia.worker")


class ActivationOver(Exception):
    """The activation cannot continue: its right ended (revoked, expired, restored, or ended by
    ``term``), a commit's outcome made continuing unsafe, or the Worker is stopping. The runtime
    stops the program and releases the right if it is still held."""


class CommitApplied(ActivationOver):
    """A commit whose answer was lost was applied (worker.md §4.2), but the Worker cannot continue
    the activation: the execution used names other than the canonical ones, so its view after the
    commit is not known. The runtime has released the right. A program that must act after its
    commits (outputs, K4) derives those actions from its state in a later activation."""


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
    """The running activation, read-only (sdk.md §6.1): what the Worker already knows about it.
    Programs and hooks read it through ``current()``; nothing here can change the activation."""

    def __init__(self, act: Activation) -> None:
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
        return self._act._worker.lease_ms

    @property
    def lease_left_ms(self) -> float:
        """A lower bound on the time the right's lease has left at the Engine: the lease counted
        from the send time of the last acquire or renewal that succeeded (worker.md §3), on this
        host's monotonic clock. The Engine's lease ends no earlier, up to the two clocks' rates.
        Negative once that bound has passed."""
        a = self._act
        return a._worker.lease_ms - (time.monotonic() - a.renewed) * 1000


_current: contextvars.ContextVar[ActivationContext | None] = contextvars.ContextVar("entelia_activation", default=None)


def current() -> ActivationContext | None:
    """The activation the calling code runs in (a program's callbacks, ``on_activation``,
    ``on_activation_end``), else ``None``."""
    return _current.get()


class Activation:
    """One right, as a program sees it (sdk.md §6)."""

    def __init__(self, worker: Worker, right: Right, since: float) -> None:
        self._worker = worker
        self.right = right
        self._ended = False
        # Set when the right is lost: reported ended by a heartbeat, not renewed for a whole lease,
        # or given up after the activation's time limit. Nothing is sent under it afterwards.
        self.lost = threading.Event()
        self.renewed = since  # monotonic send time of the last acquire or renewal that succeeded
        self.unrenewed = False  # a renewal including this activation has failed since ``renewed``
        self.progress = since  # monotonic time of the activation's start or its last commit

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

    def execution(self) -> Execution:
        """A builder on the current view under ``(x, n)``."""
        return Execution(self.view, self.right.x, self.right.n)

    def commit(self, steps: Sequence[Step] | Execution, inputs: Sequence[int] = ()) -> None:
        """Commits a local execution (or ``[]``, the rest). Checked locally first; a refused one
        raises ``ProgramError``; a legal one beyond the representation raises
        ``RepresentationLimit`` (not a ``ProgramError``); a lost right or an unsettled outcome
        raises ``ActivationOver``."""
        if isinstance(steps, Execution):
            steps = steps.steps
        steps = list(steps)
        if self.ended:
            raise ActivationOver("the right has ended")
        if steps and self._worker.checks:
            try:
                check(self.view, self.right.n, steps)
            except IllegalStep as e:
                raise ProgramError(f"refused locally: {e}") from None
        self._worker._commit(self, steps, list(inputs))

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
        backoff: Backoff | None = None,
        checks: bool = True,
        heartbeat_ms: int | None = None,
        activation_limit_ms: int | None = 600_000,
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
        if activation_limit_ms is not None and activation_limit_ms <= 0:
            raise ValueError("activation_limit_ms: a positive time, or None for no limit")
        self.lease_ms = lease_ms
        self.activation_limit_ms = activation_limit_ms
        self.wait_ms = wait_ms
        self.unknown_type_retry_ms = unknown_type_retry_ms
        self.error_retry_ms = error_retry_ms
        self.idle_retry_ms = idle_retry_ms
        self.max_error_retry_ms = max_error_retry_ms
        self.backoff = backoff or Backoff()
        self.checks = checks
        self.heartbeat_ms = heartbeat_ms or max(1, lease_ms // 3)
        if self.heartbeat_ms <= 0 or self.heartbeat_ms >= lease_ms:
            raise ValueError("heartbeat_ms must be shorter than lease_ms (worker.md §3: every lease_ms / 3)")
        self._stopping = threading.Event()
        self._done = threading.Event()  # every slot has returned
        self._lock = threading.Condition()
        self._active: dict[int, Activation] = {}  # x -> running activation
        self._acquiring = 0  # acquires in flight
        self._settlers = 0  # uncertain acquires being settled: no new acquires meanwhile
        self._known: set[int] = set()
        self._slot_state = threading.local()  # rights this Worker holds and knows of (worker.md §4.2a)
        self._failures: dict[str, int] = {}  # executor -> consecutive program failures
        self.running = 0  # activations running now (for observation)
        self.peak = 0

    # ---- lifecycle ------------------------------------------------------------------------------

    def run(self) -> None:
        """Runs until ``stop()`` (or SIGINT/SIGTERM when called from the main thread)."""
        if threading.current_thread() is threading.main_thread():
            for sig in (signal.SIGINT, signal.SIGTERM):
                signal.signal(sig, lambda *_: self.stop())
        slots = [threading.Thread(target=self._slot, name=f"slot-{i}", daemon=True) for i in range(self.max_activations)]
        beat = threading.Thread(target=self._heartbeats, name="heartbeat", daemon=True)
        for t in [*slots, beat]:
            t.start()
        for t in slots:
            while t.is_alive():
                t.join(0.2)
        self._done.set()
        beat.join()

    def stop(self) -> None:
        """No new acquires; running activations finish (or release), then ``run`` returns."""
        self._stopping.set()

    def start(self) -> threading.Thread:
        """Runs in a background thread (for tests and embedding)."""
        t = threading.Thread(target=self.run, name=f"worker-{self.worker_id}", daemon=True)
        t.start()
        return t

    # ---- the K3 loop ----------------------------------------------------------------------------

    def _slot(self) -> None:
        delays = self.backoff.delays()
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
            self._activate(right)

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
        with the growing failure hint, like a failing program."""

    def on_activation_end(self) -> None:
        """Called once every activation is over (whatever its outcome), before its right is
        released; for cleaning up what was kept for that right. Exceptions are logged."""

    def _activate(self, right: Right) -> None:
        act = Activation(self, right, getattr(self._slot_state, "sent", time.monotonic()))
        with self._lock:
            self._active[right.x] = act
            self.running += 1
            self.peak = max(self.peak, self.running)
        hint: int | None = None
        token = _current.set(ActivationContext(act))
        try:
            decoded = codec.decode_typed(right.view.data)
            program = self.programs.get(decoded[0]) if decoded else None
            if program is None:
                log.info("no program for %s (type %r)", right.executor, decoded and decoded[0])
                hint = self.unknown_type_retry_ms
            else:
                try:
                    self.on_activation(program, right.view.data)
                    if isinstance(program, StandardProgram):
                        if run_standard(program, act, self.hosted, checks=self.checks):
                            hint = self.idle_retry_ms  # nothing to do: a waiting executor
                    else:
                        program.run(act)
                    if not act.lost.is_set():  # a given-up activation keeps its failure count
                        with self._lock:
                            self._failures.pop(right.executor, None)
                except ActivationOver as e:  # whoever raised it marked the right ended if it is
                    log.info("activation of %s over: %s", right.executor, e)
                except Exception as e:  # noqa: BLE001 — every failure releases with a growing hint
                    with self._lock:
                        failures = self._failures.get(right.executor, 0) + 1
                        self._failures[right.executor] = failures
                    hint = min(self.error_retry_ms * 2 ** (failures - 1), self.max_error_retry_ms)
                    if isinstance(e, RepresentationLimit | errors.RightsExhausted):
                        # The program is right; the implementation cannot hold the result (or has
                        # used up a resource). Retrying later helps only if the state changes.
                        log.warning("%s on %s: a limit of the implementation: %s", program.type, right.executor, e)
                    elif isinstance(e, EngineDefect):
                        log.error("%s on %s: an Engine defect: %s", program.type, right.executor, e)
                    else:
                        log.warning("program %s failed on %s: %s", program.type, right.executor, e)
        finally:
            try:
                self.on_activation_end()
            except Exception as e:  # noqa: BLE001 — cleanup never keeps the right
                log.warning("on_activation_end for %s failed: %r", right.executor, e)
            _current.reset(token)
            with self._lock:
                self._active.pop(right.x, None)
                self.running -= 1
            if not act.ended:
                self._release(act.right, hint)
            self._forget(right.x)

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

    def _commit(self, act: Activation, steps: list[Step], inputs: list[int]) -> None:
        right = act.right
        delays = self.backoff.delays()
        uncertain = False  # an earlier attempt of this (right, n) may have been applied
        while True:
            if act.lost.is_set():
                raise ActivationOver("the right ended while committing")
            try:
                result = self.client.commit(right, steps, inputs)
            except errors.Unavailable:
                if self._sleep(next(delays)):
                    raise ActivationOver("stopping") from None  # not applied: still held, released
                continue
            except errors.StaleRight:
                if uncertain:  # worker.md §4.1: perhaps our own earlier attempt; settle it
                    self._settled(act, steps, self._settle_commit(right))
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
                outcome = self._settle_commit(right)
                if outcome == "resend":
                    if isinstance(e, errors.RealizationFailed):  # an Engine fault; it would repeat
                        raise EngineDefect(f"the Engine could not realize the commit: {e}") from None
                    if self._sleep(next(delays)):
                        raise ActivationOver("stopping") from None  # not applied: still held, released
                    continue
                self._settled(act, steps, outcome)
                return
            act.progress = time.monotonic()
            if result.ended:
                act.ended = True
            else:
                act.right = result.right
            return

    def _settled(self, act: Activation, steps: list[Step], outcome: str) -> None:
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
            act.progress = time.monotonic()
            if after is None:
                act.ended = True  # the commit ended the executor
            else:
                act.right = replace(right, n=right.n + 1, view=after)
            return
        act.ended = True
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

    # ---- leases (worker.md §3) --------------------------------------------------------------------

    def _heartbeats(self) -> None:
        """Renews every running activation's lease each ``heartbeat_ms``; a failed renewal is
        tried again sooner, and no renewal waits longer than one period. An activation is lost
        (worker.md §3, §4.6) when the Engine reports its right ended; when its lease may have run
        out, no renewal having succeeded for ``lease_ms`` (a partition); or when it has committed
        nothing for ``activation_limit_ms`` (a hung program: its right is released, and the
        program, which cannot be stopped, can send nothing more)."""
        period = self.heartbeat_ms / 1000
        wait = period
        while not self._done.wait(wait):
            wait = period
            self._supervise()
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
                    a.lost.set()
                else:
                    a.renewed = max(a.renewed, sent)
                    a.unrenewed = False

    def _supervise(self) -> None:
        """Gives up the activations whose right may have expired or whose program makes no progress.
        A right counts as possibly expired only once a renewal including it has failed: a right
        from a long-poll acquire is judged after its first renewal is tried, never before."""
        now = time.monotonic()
        with self._lock:
            acts = [a for a in self._active.values() if not a.lost.is_set()]
        for a in acts:
            if a.unrenewed and now - a.renewed >= self.lease_ms / 1000:
                log.warning("right %s of %s not renewed for a whole lease: assumed lost", a.right.x, a.right.executor)
                a.lost.set()
            elif self.activation_limit_ms is not None and now - a.progress >= self.activation_limit_ms / 1000:
                with self._lock:
                    failures = self._failures.get(a.right.executor, 0) + 1
                    self._failures[a.right.executor] = failures
                hint = min(self.error_retry_ms * 2 ** (failures - 1), self.max_error_retry_ms)
                log.warning("activation of %s committed nothing for %d ms: right released", a.right.executor,
                            self.activation_limit_ms)
                a.lost.set()
                # Once, from its own thread: the renewals of the others must not wait for it; if it
                # fails, the right, no longer renewed, ends by its lease.
                threading.Thread(target=self._give_up, args=(a.right, hint), daemon=True).start()

    def _give_up(self, right: Right, hint: int) -> None:
        try:
            self.client.release(right, retry_after_ms=hint, timeout=self.heartbeat_ms / 1000)
        except errors.EnteliaError as e:
            log.info("release of %s: %s; it ends by its lease", right.executor, e)

    def _sleep(self, seconds: float) -> bool:
        """Sleeps unless stopping; ``True`` if the Worker is stopping."""
        return self._stopping.wait(seconds)
