"""Process slots (sdk.md §6.2, SDK-03): a Worker slot whose programs run in a long-lived child
process, so that a hung or runaway activation can be stopped and its slot reused.

One child per slot, reused across activations and recycled after ``child_max_activations``. The
child runs the program, its hooks and its external calls; **only the parent talks to the Engine**. The
child's ``RemoteActivation`` is a proxy over a pipe for ``commit``, ``inputs``, ``output`` and
the failure decision; every answer carries the parent's view of the activation
(ended, stopping, budget spent, deadlines), so the program reads them without a round trip.

Reclaiming an activation kills the child's process group (``SIGTERM``, then ``SIGKILL`` after
``kill_grace_ms``): subprocesses it started go with it. The slot gets a new child at once.

The child is never forked from the Worker's own process: that has threads, and a lock one of them
holds at the fork (the log's, an HTTP client's) stays locked in the child for ever. It is forked from
the ``Template``, a copy of the Worker made before its threads start, which has one thread and does
nothing but start, stop and reap children. A child runs only the SDK's child loop and the program's
code; it never uses the parent's Engine client. Process isolation is not a security sandbox: the child
runs with the Worker's user, files, network and credentials.
"""

from __future__ import annotations

import logging
import os
import select
import signal
import socket
import struct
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


class TemplateGone(Exception):
    """The process the children are forked from has ended: this Worker can start no more of them."""


class Template:
    """The single-threaded process every slot's child is forked from (see the module's docstring). Made
    before the Worker starts a thread; it ends, and every child with it, when the Worker's process does.

    One request at a time over a socket: start a child on the pipe end sent along (its pid, or minus the
    ``errno``), whether a child lives, end one within a grace."""

    _ASK, _ANSWER = struct.Struct("!cqd"), struct.Struct("!q")

    def __init__(self, worker: Any) -> None:
        self._lock = threading.Lock()
        self._sock, theirs = socket.socketpair()
        with warnings.catch_warnings():
            # a Worker embedded in a program that has threads already: this one fork is all they can affect
            warnings.simplefilter("ignore", DeprecationWarning)
            self.pid = os.fork()
        if self.pid == 0:
            try:
                self._sock.close()
                os.setpgid(0, 0)
                for sig in (signal.SIGINT, signal.SIGTERM):  # the Worker's to answer; this ends with it
                    signal.signal(sig, signal.SIG_IGN)
                _template_main(worker, theirs)
            finally:
                os._exit(0)
        theirs.close()

    def _ask(self, op: bytes, pid: int = 0, grace_s: float = 0.0, fds: tuple[int, ...] = ()) -> int:
        with self._lock:
            try:
                socket.send_fds(self._sock, [self._ASK.pack(op, pid, grace_s)], fds)
                answer = self._sock.recv(self._ANSWER.size, socket.MSG_WAITALL)
            except OSError as e:
                raise TemplateGone(str(e)) from None
        if len(answer) < self._ANSWER.size:
            raise TemplateGone("it has ended")
        return self._ANSWER.unpack(answer)[0]

    def fork(self) -> tuple[int, Connection]:
        ours, child = Pipe(duplex=True)
        try:
            pid = self._ask(b"f", fds=(child.fileno(),))
        except BaseException:
            ours.close()
            raise
        finally:
            child.close()
        if pid < 0:
            ours.close()
            raise OSError(-pid, os.strerror(-pid))
        return pid, ours

    def alive(self, pid: int) -> bool:
        return self._ask(b"a", pid) == 1

    def end(self, pid: int, grace_s: float, *, term: bool) -> None:
        """The child's process group is gone within ``grace_s``; with ``term``, it gets ``SIGTERM`` now."""
        self._ask(b"t" if term else b"e", pid, grace_s)

    def close(self) -> None:
        """After the last slot: returns when every child has ended."""
        self._sock.close()
        try:
            os.waitpid(self.pid, 0)
        except ChildProcessError:
            pass


def _template_main(worker: Any, sock: socket.socket) -> None:
    children: dict[int, float | None] = {}  # pid → when its group is killed; None: it may go on

    def kill(pid: int, sig: int) -> None:
        try:
            os.killpg(pid, sig)
        except OSError:
            pass

    def reap() -> None:
        now = time.monotonic()
        for pid, until in list(children.items()):
            if until is not None and now >= until:
                kill(pid, signal.SIGKILL)
                os.waitpid(pid, 0)
            elif not os.waitpid(pid, os.WNOHANG)[0]:
                continue
            kill(pid, signal.SIGKILL)  # the group may outlive its leader (a subprocess it started)
            del children[pid]

    def start(end: int) -> int:
        try:
            pid = os.fork()
        except OSError as e:
            return -(e.errno or 1)
        if pid == 0:
            code = 70
            try:
                sock.close()
                os.setpgid(0, 0)
                _no_parent_death_orphans()
                signal.signal(signal.SIGTERM, signal.SIG_DFL)
                _child_main(worker, Connection(end))
                code = 0
            finally:
                os._exit(code)  # never back into this loop
        try:
            os.setpgid(pid, pid)  # also from here, so that a kill never races the child's own call
        except OSError:
            pass
        children[pid] = None
        return pid

    while True:
        if not select.select([sock], [], [], 0.02 if any(t is not None for t in children.values()) else None)[0]:
            reap()
            continue
        ask, fds, _, _ = socket.recv_fds(sock, Template._ASK.size, 1, socket.MSG_WAITALL)
        if len(ask) < Template._ASK.size:
            break
        op, pid, grace_s = Template._ASK.unpack(ask)
        reap()
        answer = 0
        if op == b"f":
            answer = start(fds[0])
            os.close(fds[0])
        elif op == b"a":
            answer = int(pid in children)
        elif pid in children:
            children[pid] = time.monotonic() + grace_s
            if op == b"t":
                kill(pid, signal.SIGTERM)
        sock.sendall(Template._ANSWER.pack(answer))
    # the Worker has ended: those it ended itself have their grace, any other is killed now
    children = {pid: 0.0 if t is None else t for pid, t in children.items()}
    while children:
        reap()
        time.sleep(0.01)


class ProcessSlot:
    """The parent's side of one slot's child."""

    def __init__(self, worker: Any, index: int, template: Template) -> None:
        self.worker = worker
        self.index = index
        self.template = template
        self.pid: int | None = None
        self.conn: Connection | None = None
        self.served = 0

    # ---- the child's life -----------------------------------------------------------------------

    def ensure(self) -> None:
        if self.pid is not None and self.served >= self.worker.child_max_activations:
            self.close()
        if self.pid is None:
            self.pid, self.conn = self.template.fork()
            self.served = 0

    def close(self) -> None:
        """Ends the child after its activation (recycling, or the Worker's end)."""
        self._end(2.0, term=False)

    def kill(self, grace_ms: int) -> None:
        """Stops the child's process group: ``SIGTERM``, then ``SIGKILL`` after ``grace_ms``; the
        slot gets a new child at its next activation."""
        self._end(grace_ms / 1000, term=True)

    def _end(self, grace_s: float, *, term: bool) -> None:
        pid, conn = self.pid, self.conn
        self.pid = self.conn = None
        if pid is None or conn is None:
            return
        try:
            if not term:
                conn.send(("exit",))
        except (OSError, ValueError):
            pass
        try:
            self.template.end(pid, grace_s, term=term)
        except TemplateGone:
            pass  # its children went with it
        conn.close()

    def alive(self) -> bool:
        try:
            return self.pid is not None and self.template.alive(self.pid)
        except TemplateGone:
            return False

    # ---- one activation ------------------------------------------------------------------------

    def run(self, act: Any, program_type: str) -> Any:
        """Runs the activation in the child: serves its requests until it is done (its
        ``Outcome``), the child dies (``ChildExited``), or the activation is reclaimed (``None``;
        the child is killed)."""
        from .worker import Outcome, WorkerFatal  # noqa: PLC0415

        try:
            self.ensure()
        except TemplateGone as e:
            self.worker._give_up_worker(WorkerFatal(f"no child for a slot: the process they are forked from: {e}"))
            return Outcome("failed", failure_exc=ChildExited("no child for the slot"))
        self.served += 1
        conn = self.conn
        assert conn is not None  # ensure() made it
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
            act._commit_taken(steps, encoded, inputs, refusal)  # taken once, in the child
            return act.right, act.ended
        if op == "inputs":
            return act.inputs()
        if op == "output":
            act.output(*args)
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
        self.idle = False  # the standard model's hint for the release (``Activation.idle``)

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

    def commit(self, steps: Any, inputs: Any = (), *, refusal: bool = False) -> None:
        from .worker import prepare_commit  # noqa: PLC0415

        if self.ended:
            raise errors.ActivationOver("the right has ended")
        if self.spent and not refusal:
            raise errors.BudgetSpent("the activation's budget is spent")
        steps, encoded = prepare_commit(self, steps)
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
