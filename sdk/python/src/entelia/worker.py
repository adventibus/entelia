"""The Worker runtime (sdk.md §6): the K3 loop over the Engine API, as worker.md specifies it.

A ``Worker`` runs up to ``max_activations`` activations at once, one thread each. Each slot asks
for work with a long-poll acquire, decodes the executor's type from its data, runs the program for
that type on an ``Activation`` and releases. A heartbeat thread renews the leases of every running
activation every ``lease_ms / 3``. Failures are handled as worker.md §4 says: a lost or uncertain
commit response is settled by the outcome query before anything is resent; unavailability is
retried with backoff; a program that fails is released with a ``retry_after_ms`` hint; an
uncertain acquire is settled by releasing every right the Worker does not know of.

Nothing a Worker keeps between activations is program state: every activation starts from the
view the Engine gives it (P-7).
"""

from __future__ import annotations

import logging
import os
import random
import signal
import socket
import threading
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Any, Protocol

from . import codec, errors
from .client import EngineClient
from .execution import Execution, IllegalStep, check
from .wire import Input, Payload, Right, Step, View

log = logging.getLogger("entelia.worker")


class ActivationOver(Exception):
    """The activation cannot continue: its right ended (revoked, expired, restored, or ended by
    ``term``), or a commit's outcome made continuing unsafe. The runtime stops the program and
    does not release."""


class ProgramError(Exception):
    """A local check failed or the Engine refused the execution: a program defect. The runtime
    releases with a ``retry_after_ms`` hint (worker.md §4.6)."""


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


class Activation:
    """One right, as a program sees it (sdk.md §6)."""

    def __init__(self, worker: Worker, right: Right) -> None:
        self._worker = worker
        self.right = right
        self.ended = False
        self.lost = threading.Event()  # set by the heartbeat when the Engine reports the right ended

    @property
    def view(self) -> View:
        """The current view: the acquired one, then the result of this activation's own commits."""
        return self.right.view

    @property
    def state(self) -> tuple[str, codec.Value] | None:
        return codec.decode_typed(self.view.data)

    def execution(self) -> Execution:
        """A builder on the current view under ``(x, n)``."""
        return Execution(self.view, self.right.x, self.right.n)

    def commit(self, steps: Sequence[Step] | Execution, inputs: Sequence[int] = ()) -> None:
        """Commits a local execution (or ``[]``, the rest). Checked locally first; a refused one
        raises ``ProgramError``; a lost right or an unsettled outcome raises ``ActivationOver``."""
        if isinstance(steps, Execution):
            steps = steps.steps
        steps = list(steps)
        if self.ended or self.lost.is_set():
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
        return self._worker._retry(lambda: self._worker.client.pending_inputs(self.right), idempotent=True)

    def output(self, key: str, body: bytes) -> None:
        """Posts an output; only after the commit that produced it was applied (K4). Repeating a
        post is safe: the first output per key is kept."""
        self._worker._retry(lambda: self._worker.client.post_output(self.right, key, body), idempotent=True)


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
        max_error_retry_ms: int = 300_000,
        backoff: Backoff | None = None,
        checks: bool = True,
        client: EngineClient | None = None,
    ) -> None:
        self.programs: dict[str, Any] = {}
        for p in programs:
            program = p() if isinstance(p, type) else p
            self.programs[program.type] = program
        self.worker_id = worker_id or f"{socket.gethostname()}/{os.getpid()}/{random.getrandbits(32):08x}"
        self.client = client or EngineClient(engine, token, timeout=max(60.0, wait_ms / 1000 + 10))
        self.max_activations = max_activations
        self.lease_ms = lease_ms
        self.wait_ms = wait_ms
        self.unknown_type_retry_ms = unknown_type_retry_ms
        self.error_retry_ms = error_retry_ms
        self.max_error_retry_ms = max_error_retry_ms
        self.backoff = backoff or Backoff()
        self.checks = checks
        self._stopping = threading.Event()
        self._done = threading.Event()  # every slot has returned
        self._lock = threading.Condition()
        self._active: dict[int, Activation] = {}  # x -> running activation
        self._acquiring = 0  # acquires in flight
        self._settling = False  # an uncertain acquire is being settled: no new acquires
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
        while not self._stopping.is_set():
            right = self._acquire()
            if right is None:
                continue
            if self._stopping.is_set():
                self._release(right)
                continue
            self._activate(right)

    def _acquire(self) -> Right | None:
        with self._lock:
            while self._settling and not self._stopping.is_set():
                self._lock.wait(0.2)
            self._acquiring += 1
        try:
            return self.client.acquire(self.worker_id, lease_ms=self.lease_ms, wait_ms=self.wait_ms)
        except errors.OutcomeUnknown:
            self._settle_acquires()
            return None
        except (errors.Unavailable, errors.RightsExhausted) as e:
            log.warning("acquire: %s", e)
            self._sleep(next(self.backoff.delays()))
            return None
        finally:
            with self._lock:
                self._acquiring -= 1
                self._lock.notify_all()

    def _settle_acquires(self) -> None:
        """worker.md §4.2a: once the other acquires have returned, release every right of this
        Worker it does not know of."""
        with self._lock:
            self._settling = True
            while self._acquiring > 1:
                self._lock.wait(0.2)
        try:
            for delay in self.backoff.delays():
                try:
                    held = self.client.rights(self.worker_id)
                    break
                except (errors.Unavailable, errors.OutcomeUnknown):
                    if self._sleep(delay):
                        return
            with self._lock:
                known = set(self._active)
            for r in held:
                if r.x not in known:
                    unknown = Right(r.executor, self.worker_id, r.x, r.n, View(Payload.zero), 0)
                    log.info("releasing right %s of %s from an uncertain acquire", r.x, r.executor)
                    self._release(unknown)
        finally:
            with self._lock:
                self._settling = False
                self._lock.notify_all()

    def _activate(self, right: Right) -> None:
        act = Activation(self, right)
        with self._lock:
            self._active[right.x] = act
            self.running += 1
            self.peak = max(self.peak, self.running)
        hint: int | None = None
        try:
            decoded = codec.decode_typed(right.view.data)
            program = self.programs.get(decoded[0]) if decoded else None
            if program is None:
                log.info("no program for %s (type %r)", right.executor, decoded and decoded[0])
                hint = self.unknown_type_retry_ms
            else:
                try:
                    program.run(act)
                    self._failures.pop(right.executor, None)
                except ActivationOver as e:
                    log.info("activation of %s over: %s", right.executor, e)
                    act.ended = True
                except Exception as e:  # noqa: BLE001 — any program failure releases with a hint
                    failures = self._failures.get(right.executor, 0) + 1
                    self._failures[right.executor] = failures
                    hint = min(self.error_retry_ms * 2 ** (failures - 1), self.max_error_retry_ms)
                    log.warning("program %s failed on %s: %s", program.type, right.executor, e)
        finally:
            with self._lock:
                self._active.pop(right.x, None)
                self.running -= 1
            if not act.ended and not act.lost.is_set():
                self._release(act.right, hint)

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
        while True:
            if act.lost.is_set():
                raise ActivationOver("the right ended while committing")
            try:
                result = self.client.commit(right, steps, inputs)
            except errors.Unavailable:
                if self._sleep(next(delays)):
                    raise ActivationOver("stopping") from None
                continue
            except errors.StaleRight:
                act.ended = True
                raise ActivationOver("stale right") from None
            except errors.IllegalStepError as e:
                raise ProgramError(f"the Engine refused step {e.index}: {e.premise}") from None
            except errors.OutcomeUnknown:
                outcome = self._settle_commit(right)
                if outcome == "resend":
                    continue
                # Applied: release and acquire again, which needs no knowledge of the renaming
                # (worker.md §4.2). Otherwise the right is over.
                act.ended = True
                if outcome == "applied":
                    self._release(right)
                raise ActivationOver(f"commit outcome: {outcome}") from None
            if result.ended:
                act.ended = True
            else:
                act.right = result.right
            return

    def _settle_commit(self, right: Right) -> str:
        """Asks the outcome of ``(x, n)`` until it is known: ``applied``, ``rolled_back``, ``over``
        (never applied, never will be) or ``resend`` (not applied, the right still held)."""
        for delay in self.backoff.delays():
            try:
                o = self.client.outcome(right.x, right.n)
            except (errors.Unavailable, errors.OutcomeUnknown):
                if self._sleep(delay):
                    return "over"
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
        period = self.lease_ms / 3000
        while not self._done.wait(period):
            with self._lock:
                acts = list(self._active.values())
            if not acts:
                continue
            try:
                ended = self.client.heartbeat(self.worker_id, [a.right for a in acts], self.lease_ms)
            except errors.EnteliaError as e:
                log.warning("heartbeat: %s", e)
                continue
            gone = {r.x for r in ended}
            for a in acts:
                if a.right.x in gone:
                    log.info("right %s of %s ended", a.right.x, a.right.executor)
                    a.lost.set()

    def _sleep(self, seconds: float) -> bool:
        """Sleeps unless stopping; ``True`` if the Worker is stopping."""
        return self._stopping.wait(seconds)
