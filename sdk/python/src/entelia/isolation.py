"""Process slots (sdk.md §6.2, SDK-03): a Worker slot whose programs run in a long-lived child
process, so that a hung or runaway activation can be stopped and its slot reused.

One child per slot, reused across activations and recycled after ``child_max_activations``. The
child runs the program, its hooks and its effects; **only the parent talks to the Engine**. The
child's ``RemoteActivation`` is a proxy over a pipe for ``commit``, ``inputs``, ``output``, the
effect gate and the failure decision; every answer carries the parent's view of the activation
(ended, stopping, budget spent, deadlines), so the program reads them without a round trip.

Reclaiming an activation kills the child's process group (``SIGTERM``, then ``SIGKILL`` after
``kill_grace_ms``): subprocesses it started go with it. The slot gets a new child at once.

The child is forked from the Worker process. It runs only the SDK's child loop and the program's
code; it never uses the parent's Engine client, locks or threads. A child that is wedged anyway
(for example by a lock some other thread of the parent held at the fork) is reclaimed by the stall
bound like any hung program. Process isolation is not a security sandbox: the child runs with the
Worker's user, files, network and credentials.
"""

from __future__ import annotations

import logging
import os
import signal
import threading
import time
import warnings
from multiprocessing.connection import Connection, Pipe
from typing import Any

from . import errors

log = logging.getLogger("entelia.worker")


class ChildExited(Exception):
    """The slot's child process ended during an activation (a crash, ``os._exit``, a kill by the
    system): a defect of the program on that view."""

    code = "child_exited"


def _no_parent_death_orphans() -> None:
    """Linux: the child gets ``SIGKILL`` when its parent dies (``PR_SET_PDEATHSIG``)."""
    try:
        import ctypes  # noqa: PLC0415

        libc = ctypes.CDLL(None, use_errno=True)
        libc.prctl(1, signal.SIGKILL, 0, 0, 0)
    except Exception:  # noqa: BLE001 — elsewhere the child ends on the pipe's EOF
        pass


class ProcessSlot:
    """The parent's side of one slot's child."""

    def __init__(self, worker: Any, index: int) -> None:
        self.worker = worker
        self.index = index
        self.pid: int | None = None
        self.conn: Connection | None = None
        self.served = 0

    # ---- the child's life -----------------------------------------------------------------------

    def ensure(self) -> None:
        if self.pid is not None and self.served >= self.worker.child_max_activations:
            self.close()
        if self.pid is None:
            self._fork()

    def _fork(self) -> None:
        parent, child = Pipe(duplex=True)
        with warnings.catch_warnings():
            # Python warns on fork() in a threaded process; the child only runs the child loop
            # (see the module's docstring), so the warning does not apply as stated.
            warnings.simplefilter("ignore", DeprecationWarning)
            pid = os.fork()
        if pid == 0:  # the child
            code = 70
            try:
                parent.close()
                os.setpgid(0, 0)
                _no_parent_death_orphans()
                signal.signal(signal.SIGINT, signal.SIG_IGN)  # the parent stops its children
                signal.signal(signal.SIGTERM, signal.SIG_DFL)
                _child_main(self.worker, child)
                code = 0
            except BaseException:  # noqa: BLE001 — never return into the parent's stack
                code = 70
            finally:
                os._exit(code)
        child.close()
        try:
            os.setpgid(pid, pid)  # also from here, so that a kill never races the child's own call
        except OSError:
            pass
        self.pid, self.conn, self.served = pid, parent, 0

    def close(self) -> None:
        """Ends the child after its activation (recycling, or the Worker's end)."""
        pid, conn = self.pid, self.conn
        self.pid = self.conn = None
        if pid is None:
            return
        try:
            conn.send(("exit",))
        except (OSError, ValueError):
            pass
        threading.Thread(target=_reap, args=(pid, conn, 2.0), name=f"reap-{pid}", daemon=True).start()

    def kill(self, grace_ms: int) -> None:
        """Stops the child's process group: ``SIGTERM``, then ``SIGKILL`` after ``grace_ms``; the
        slot gets a new child at its next activation."""
        pid, conn = self.pid, self.conn
        self.pid = self.conn = None
        if pid is None:
            return
        try:
            os.killpg(pid, signal.SIGTERM)
        except OSError:
            pass
        threading.Thread(target=_reap, args=(pid, conn, grace_ms / 1000), name=f"kill-{pid}", daemon=True).start()

    def alive(self) -> bool:
        if self.pid is None:
            return False
        try:
            done, _ = os.waitpid(self.pid, os.WNOHANG)
        except ChildProcessError:
            return False
        return done == 0

    # ---- one activation ------------------------------------------------------------------------

    def run(self, act: Any, program_type: str) -> Any:
        """Runs the activation in the child: serves its requests until it is done (its
        ``Outcome``), the child dies (``ChildExited``), or the activation is reclaimed (``None``;
        the child is killed)."""
        from .worker import Outcome  # noqa: PLC0415

        self.ensure()
        self.served += 1
        conn = self.conn
        try:
            conn.send(("run", program_type, act.right, act.budget, act.snapshot()))
        except (OSError, ValueError):
            self.kill(0)
            return Outcome("failed", failure_exc=ChildExited("the slot's child is gone"))
        while True:
            if act.reclaimed is not None:
                self.kill(act.budget.kill_grace_ms)
                return None
            try:
                ready = conn.poll(0.05)
            except (OSError, EOFError):
                ready = True
            if not ready:
                if not self.alive():
                    self.kill(0)
                    return Outcome("failed", failure_exc=ChildExited("the slot's child exited"))
                continue
            try:
                msg = conn.recv()
            except (EOFError, OSError):
                self.kill(0)
                return Outcome("failed", failure_exc=ChildExited("the slot's child exited"))
            op = msg[0]
            if op == "done":
                return msg[1]
            try:
                result = self._serve(act, op, msg[1:])
                reply = ("ok", result, act.snapshot())
            except BaseException as e:  # noqa: BLE001 — every error goes back to the program
                reply = ("err", _portable(e), act.snapshot())
            try:
                conn.send(reply)
            except (OSError, ValueError):
                self.kill(0)
                return Outcome("failed", failure_exc=ChildExited("the slot's child is gone"))

    def _serve(self, act: Any, op: str, args: tuple) -> Any:
        if op == "commit":
            steps, inputs, encoded, refusal = args
            act.commit(steps, inputs, encoded=encoded, checked=True, refusal=refusal)
            return act.right, act.ended
        if op == "inputs":
            return act.inputs()
        if op == "output":
            act.output(*args)
            return None
        if op == "effect_begin":
            return act._effect_begin(*args)
        if op == "effect_end":
            act._effect_end(*args)
            return None
        if op == "live":
            act.check_live()
            return None
        if op == "outcome":
            return act.outcome(*args)
        if op == "report":
            act.report(*args)
            return None
        if op == "decide":
            return self.worker._decide(act, *args)
        raise ValueError(f"unknown request {op!r}")


def _portable(e: BaseException) -> BaseException:
    import pickle  # noqa: PLC0415

    try:
        pickle.dumps(e)
        return e
    except Exception:  # noqa: BLE001
        return errors.ActivationOver(f"{type(e).__name__}: {e}")


def _reap(pid: int, conn: Connection | None, grace_s: float) -> None:
    deadline = time.monotonic() + grace_s
    while time.monotonic() < deadline:
        try:
            done, _ = os.waitpid(pid, os.WNOHANG)
        except ChildProcessError:
            done = pid
        if done:
            break
        time.sleep(0.02)
    else:
        try:
            os.killpg(pid, signal.SIGKILL)
        except OSError:
            pass
        try:
            os.waitpid(pid, 0)
        except ChildProcessError:
            pass
    # the group may outlive its leader (a subprocess it started): end it too
    try:
        os.killpg(pid, signal.SIGKILL)
    except OSError:
        pass
    if conn is not None:
        try:
            conn.close()
        except OSError:
            pass


# ---- the child's side ------------------------------------------------------------------------------


class RemoteActivation:
    """The program's ``Activation`` in a process slot: the same surface, served by the parent."""

    def __init__(self, conn: Connection, worker: Any, right: Any, budget: Any, snap: dict[str, Any]) -> None:
        self._conn = conn
        self._worker = worker
        self.right = right
        self.budget = budget
        self._snap = snap
        self._ended = False
        self.yielded = False

    # requests to the parent
    def _call(self, op: str, *args: Any) -> Any:
        self._conn.send((op, *args))
        kind, value, snap = self._conn.recv()
        self._snap = snap
        if kind == "err":
            raise value
        return value

    # what a program reads
    @property
    def view(self) -> Any:
        return self.right.view

    @property
    def state(self) -> Any:
        from . import codec  # noqa: PLC0415

        return codec.decode_typed(self.view.data)

    @property
    def ended(self) -> bool:
        return self._ended or self._snap["ended"]

    @ended.setter
    def ended(self, value: bool) -> None:
        self._ended = value

    @property
    def stopping(self) -> bool:
        return self._snap["stopping"]

    @property
    def spent(self) -> bool:
        return self._snap["spent"]

    @property
    def lease_ms(self) -> int:
        return self._snap["lease_ms"]

    @property
    def renewed(self) -> float:
        return self._snap["renewed"]

    @property
    def should_yield(self) -> bool:
        q = self._snap["quantum_at"]
        return self._snap["spent"] or (q is not None and time.monotonic() >= q)

    @property
    def budget_left(self) -> dict[str, Any]:
        return self._snap["budget_left"]

    @property
    def deadline_left_ms(self) -> float | None:
        ats = [a for a in (self._snap["stall_at"], self._snap["deadline_at"]) if a is not None]
        return (min(ats) - time.monotonic()) * 1000 if ats else None

    def execution(self) -> Any:
        from .budget import Meter  # noqa: PLC0415
        from .execution import Execution  # noqa: PLC0415

        return Execution(self.view, self.right.x, self.right.n, Meter(self.budget))

    def commit(self, steps: Any, inputs: Any = (), *, encoded: list[str] | None = None, refusal: bool = False) -> None:
        from .worker import prepare_commit  # noqa: PLC0415

        if self.ended:
            raise errors.ActivationOver("the right has ended")
        if self.spent and not refusal:
            raise errors.BudgetSpent("the activation's budget is spent")
        steps, encoded = prepare_commit(self, steps, encoded, self._worker.checks)
        self.right, ended = self._call("commit", steps, list(inputs), encoded, refusal)
        if ended:
            self._ended = True

    def rest(self) -> None:
        self.commit([])

    def inputs(self) -> list[Any]:
        return self._call("inputs")

    def output(self, key: str, body: bytes) -> None:
        self._call("output", key, body)

    def check_live(self) -> None:
        self._call("live")

    def outcome(self, x: int, n: int) -> Any:
        return self._call("outcome", x, n)

    def report(self, part: str, trouble: dict[str, Any] | None) -> None:
        self._call("report", part, trouble)

    def effect(self, fn: Any, *args: Any, key: str | None = None, repeatable: bool = True,
               reserved: int | None = None, timeout_ms: int | None = None, **kwargs: Any) -> Any:
        from . import effects  # noqa: PLC0415

        return effects.run(self, fn, args, kwargs, key=key, repeatable=repeatable, reserved=reserved,
                           timeout_ms=timeout_ms)

    def _effect_begin(self, key: Any, repeatable: bool, reserved: Any, timeout_ms: Any) -> float:
        return self._call("effect_begin", key, repeatable, reserved, timeout_ms)

    def _effect_end(self, key: Any, repeatable: bool, status: str) -> None:
        self._call("effect_end", key, repeatable, status)

    def decide(self, failure: Any, digest: str) -> tuple[str, int | None]:
        return self._call("decide", failure, digest)


class _ParentOnly:
    """What only the Worker's own process may use, in a slot's copy of the ``Worker``: using it fails,
    where it would otherwise share a connection with the parent, or change only the copy."""

    def __init__(self, name: str, instead: str) -> None:
        self.__dict__["_message"] = f"Worker.{name} in a process slot: use {instead} (sdk.md §6.1)"

    def __call__(self, *_: Any, **__: Any) -> Any:
        raise errors.ProgramError(self._message)

    def __getattr__(self, _: str) -> Any:
        raise errors.ProgramError(self._message)


def _child_main(worker: Any, conn: Connection) -> None:
    from .worker import _execute  # noqa: PLC0415

    worker.client = _ParentOnly("client", "current()")
    worker.stop = _ParentOnly("stop", "raise StopWorker")
    worker.report = _ParentOnly("report", "current().report")
    while True:
        try:
            msg = conn.recv()
        except (EOFError, OSError):
            return
        if msg[0] == "exit":
            return
        _, program_type, right, budget, snap = msg
        act = RemoteActivation(conn, worker, right, budget, snap)
        program = worker.programs[program_type]
        outcome = _execute(worker, program, act, act.decide)
        conn.send(("done", outcome))
