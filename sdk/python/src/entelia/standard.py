"""Level 2, ``entelia.standard``: Formal's Standard Program Model as natural Python
(docs/plans/sdk-interface.md §4).

``StandardExecutor`` is a stateless implementation of ``raw.Executor``. It runs one control state per
activation, allows explicit commits in between, and goes on only from committed state.

    class Counter(StandardExecutor[CounterState]):
        type = "counter"

        @handle(Add)
        def add(self, ctx, message):
            ctx.state.total += message.n
"""

from __future__ import annotations

import typing
from collections.abc import Callable
from typing import Any, ClassVar, Generic, TypeGuard, TypeVar, overload

from . import codec, errors, raw
from .errors import ProgramError, RetryLater
from .schema import NOT_DECODED, Message, State, to_payload
from .wire import ChannelName, Endpoint, Payload, Sign, View

__all__ = ["HandlerContext", "IllegalTermination", "Message", "RetryLater", "StandardExecutor", "State", "TransitionContext",
           "Unhandled", "handle", "on_input", "on_refusal", "state"]

S = TypeVar("S", bound=State)
DEFAULT = "default"  # the key of ``@handle()``
INTAKE = 1 / 3  # of a commit, for what the handlers accept; one message alone may take more


class IllegalTermination(ProgramError):
    """``terminate`` where Formal does not allow it: not in the activation's first commit, the observed
    view not closed, or an endpoint still owned. Nothing of it is committed and nothing is put off."""


# ---- entry points --------------------------------------------------------------------------------


F = TypeVar("F", bound=Callable[..., Any])


def _mark(kind: str, key: Any) -> Callable[[F], F]:
    """Marks an entry point; the function itself is returned, its signature unchanged."""
    def deco(fn: F) -> F:
        setattr(fn, "_entry", (kind, key))
        return fn
    return deco


def handle(message: type[Message] | None = None) -> Callable[[F], F]:
    """The handler of one message type; without one, of every message no typed handler is for."""
    if message is not None and not (isinstance(message, type) and issubclass(message, Message)):
        raise TypeError("@handle takes a Message class, or nothing: @handle()")
    return _mark("handle", message or DEFAULT)


def on_input(input_: type[Message] | None = None) -> Callable[[F], F]:
    """The handler of an external input: of one ``Message`` type, or of its raw bytes."""
    return _mark("input", input_ or DEFAULT)


@overload
def state(control: F) -> F: ...
@overload
def state(control: Any = None) -> Callable[[F], F]: ...
def state(control: Any = None) -> Any:
    """The computation of the control state ``control``; bare ``@state``: of a program without."""
    if callable(control) and not isinstance(control, type):
        return _mark("state", DEFAULT)(control)
    return _mark("state", DEFAULT if control is None else control)


def on_refusal(fn: F) -> F:
    """Called once, as a state function on the last committed state, when a commit cannot succeed by
    retrying (too large). It gets the error as its second argument."""
    return _mark("refusal", DEFAULT)(fn)


def _entries(cls: type) -> dict[tuple[str, Any], str]:
    """(kind, key) → method name, by ordinary inheritance; anything ambiguous is an error."""
    where: dict[str, list[type]] = {}
    for c in cls.__mro__:
        for name in vars(c):
            where.setdefault(name, []).append(c)
    found: dict[tuple[str, Any], list[tuple[type, str]]] = {}
    for name, classes in where.items():
        marks = [(c, getattr(vars(c)[name], "_entry", None)) for c in classes]
        if not any(m for _, m in marks):
            continue
        top, mark = marks[0]
        for c, m in marks[1:]:
            if m is None:
                continue
            if not issubclass(top, c):
                raise TypeError(f"{cls.__name__}: {top.__name__} and {c.__name__} both have an entry point named {name!r}; "
                                f"define it in {cls.__name__}")
            if mark is None:
                raise TypeError(f"{top.__name__}.{name} hides the entry point of {c.__name__}; decorate it too")
            if mark != m:
                raise TypeError(f"{top.__name__}.{name} is for something else than {c.__name__}.{name}; use another name")
        if mark is not None:
            found.setdefault(mark, []).append((top, name))
    table = {}
    for (kind, key), ways in found.items():
        last = [(c, n) for c, n in ways if not any(o is not c and issubclass(o, c) for o, _ in ways)]
        if len(last) > 1:
            names = ", ".join(f"{c.__name__}.{n}" for c, n in last)
            raise TypeError(f"{cls.__name__}: more than one {kind} entry point for {getattr(key, '__name__', key)}: {names}")
        table[kind, key] = last[0][1]
    return table


# ---- what a program is given -----------------------------------------------------------------------


class Unhandled:
    """What ``@handle()`` gets: a message of a type without a handler, of an unknown type, or malformed."""

    def __init__(self, payload: bytes, value: Any) -> None:
        self.payload, self._value = payload, value

    def tag(self, key: str = "type") -> str | None:
        t = self._value.get(key) if isinstance(self._value, dict) else None
        return t if isinstance(t, str) else None

    def decode(self, message: type[Message]) -> Any:
        """The message as ``message``, or ``None``."""
        x = message.from_value(self._value)
        return None if x is NOT_DECODED else x


class _View:
    """The local view as a program reads it: nothing here consumes anything."""

    def __init__(self, view: View) -> None:
        self._view = view

    @property
    def endpoints(self) -> list[Endpoint]:
        return list(self._view.endpoints)

    @property
    def closed(self) -> bool:
        """No other executor owns the other end of any channel here."""
        return self._view.closed()

    def unread(self, endpoint: Endpoint) -> int:
        """How many messages wait on ``endpoint``."""
        return len(self._view.endpoints.get(endpoint, ()))

    def messages(self, endpoint: Endpoint | None = None, type: type[Message] | None = None) -> list[Any]:
        """The unread messages: decoded as ``type`` (others left out), else raw."""
        ends = self._view.endpoints if endpoint is None else {endpoint: self._view.endpoints.get(endpoint, Payload())}
        raws = [m for p in ends.values() for m, count in p.items() for _ in range(count)]
        return raws if type is None else [x for m in raws if (x := type.from_bytes(m)) is not NOT_DECODED]

    def has_message(self, type: type[Message]) -> bool:
        return bool(self.messages(type=type))


class _Context(Generic[S]):
    def __init__(self, run: _Run) -> None:
        self._run = run
        self._end: tuple | None = None  # how the function ended: ("enter", S) | ("defer",) | ("terminate",)
        self._returned = False
        self._final: Any = None  # the state, encoded, when the function ended it by ``enter`` or ``terminate``

    def _open(self) -> _Run:
        if self._end is not None or self._returned:
            raise ProgramError(f"ctx is used after {f'ctx.{self._end[0]}()' if self._end else 'its function returned'}")
        return self._run

    def _finish(self, *end: Any) -> None:
        self._final, self._end = self._run.state.to_value(), end

    def _close(self) -> None:
        """The function has returned: its context is over, and after ``enter`` or ``terminate`` the state
        had to stay as it was (a change there would be committed, or lost, unnoticed)."""
        self._returned = True
        if self._end is not None and self._final is not None and self._run.state.to_value() != self._final:
            raise ProgramError(f"the state was changed after ctx.{self._end[0]}()")

    @property
    def state(self) -> S:
        return self._open().state

    @property
    def control(self) -> Any:
        """The control state, or ``None`` for a program without one."""
        return self._open().control

    @property
    def view(self) -> _View:
        return _View(self._open().view)

    def owns(self, endpoint: Endpoint | None) -> TypeGuard[Endpoint]:
        return endpoint is not None and endpoint in self._open().view.endpoints

    def enter(self, control: Any) -> None:
        """Ends the computation here: what it did is committed with ``control`` as the control state,
        and the activation ends. Entering the present one is the same as returning: with nothing done
        there is nothing to commit, and the executor rests until something changes."""
        self._open().set_control(control)
        self._finish("enter", control)


class HandlerContext(_Context[S]):
    """A handler changes the state; it has no channel operation. Returning accepts the message."""

    def __init__(self, run: _Run, via: Endpoint | None, input_id: int | None) -> None:
        super().__init__(run)
        self.via = via  # the end a message came through; None for an external input
        self.input_id = input_id

    def defer(self) -> None:
        """Not now: the message stays unread and the handler's changes are dropped."""
        self._open()
        self._end = ("defer",)


class TransitionContext(_Context[S]):
    """What a state function works with: its state, and the operations on channels. All of it is
    applied together at the next commit, or not at all."""

    def send(self, endpoint: Endpoint, message: Any) -> None:
        self._open().ex.send(endpoint, to_payload(message))

    def spawn(self, program: Any, state: Any = None, *, sign: Sign = "+", **fields: Any) -> Endpoint:
        """A new executor, and this executor's end of a channel to it. ``state`` is its initial
        state, or a function from its own end of that channel to the state; or give its fields.
        ``program`` is a class, or a type name with its initialization parameters as ``state``."""
        ex = self._open().ex
        if isinstance(program, str):
            from .packages import initial_payload

            mine = Endpoint(ex.next_name(after=1), sign)
            params = state(mine.dual) if callable(state) else state if state is not None else fields
            return ex.spawn_data(initial_payload(program, params), sign)
        mine = Endpoint(ex.next_name(after=1), sign)
        child = state(mine.dual) if callable(state) else state if state is not None else program.State(**fields)
        return ex.spawn_data(program.initial(child), sign)

    def duplicate(self, endpoint: Endpoint, sign: Sign = "+") -> Endpoint:
        """A new channel to the owner of the other end of ``endpoint``: this executor's end of it."""
        return self._open().ex.duplicate(endpoint, sign)

    def transfer(self, endpoint: Endpoint, via: Endpoint) -> None:
        """Gives ``endpoint`` to the owner of the other end of ``via``."""
        self._open().ex.transfer(endpoint, via)

    def close(self, channel: ChannelName | Endpoint) -> None:
        self._open().ex.close(channel.chan if isinstance(channel, Endpoint) else channel)

    def commit(self) -> None:
        """Everything so far, atomically; returns once it is applied. Then the computation goes on.
        It may not return: after a failure the function starts again at its first line."""
        self._open().commit()

    def terminate(self) -> None:
        """Ends this executor, in the same commit as what was done before in this function."""
        run = self._open()
        try:
            run.ex.terminate()
        except raw.IllegalStep as e:
            raise IllegalTermination(f"terminate: {e.premise}") from None
        self._finish("terminate")


# ---- one activation --------------------------------------------------------------------------------


class _Run:
    """The translation of one activation into commits, each ``H₁ … H_k · T · F``."""

    def __init__(self, program: StandardExecutor, activation: raw.Activation) -> None:
        self.program, self.activation = program, activation
        found = codec.decode_typed(activation.view.data)
        state = program.State.from_value(found[1]) if found is not None else NOT_DECODED
        if found is None or state is NOT_DECODED:
            raise ProgramError(f"{program.type}: the data is not a state of this program")
        self.state: Any = self._bound(state)
        self.value = found[1]  # the state as encoded at the last step
        self.version = 0  # raised whenever the local view changes
        self.deferred_at: list[int] = []  # for each message left, the version it was deferred on
        self.all_offered = True
        self._begin()

    def _bound(self, state: Any) -> Any:
        """``state``, bound to this program's control field: only ``ctx.enter`` changes it."""
        if self.program.control_field is not None:
            object.__setattr__(state, "_control_field", self.program.control_field)
        return state

    def _begin(self) -> None:
        self.ex = raw.Execution(self.activation)
        self.handled = False  # a handler step is in this execution
        self.base = 0  # the steps of the handlers
        self.inputs: list[int] = []

    @property
    def view(self) -> View:
        assert self.ex.view is not None  # terminate ends the function, and its context with it
        return self.ex.view

    @property
    def control(self) -> Any:
        f = self.program.control_field
        return None if f is None else getattr(self.state, f)

    def set_control(self, control: Any) -> None:
        f = self.program.control_field
        if f is None:
            raise ProgramError(f"{self.program.type} has no control_field")
        self.state._control_open = True
        try:
            setattr(self.state, f, control)
        finally:
            del self.state._control_open

    def checked(self) -> Any:
        """The state as it is now, encoded; the program's own check of the change."""
        value = self.state.to_value()
        if value != self.value and not self.program.check(self.program.State.from_value(self.value), self.state):
            raise ProgramError(f"{self.program.type}: check refused this change of the state")
        return value

    # ---- handlers ------------------------------------------------------------------------------------

    def offer(self, fn: Callable, message: Any, *, via: Endpoint | None = None, payload: bytes | None = None,
              input_id: int | None = None) -> str:
        """One handler on one event: ``accepted``, ``deferred``, ``entered`` or ``full``."""
        before, steps, value = self.ex.view, len(self.ex.steps), self.value
        ctx: HandlerContext = HandlerContext(self, via, input_id)
        if fn(ctx, message) is not None:
            raise ProgramError(f"{fn.__qualname__} returned a value; a handler returns nothing, or ctx.defer(), ctx.enter(...)")
        ctx._close()
        end = ctx._end
        if end == ("defer",):
            self.deferred_at.append(self.version)
            if self.state.to_value() != value:
                self.state = self._bound(self.program.State.from_value(value))
            return "deferred"
        new = self.checked()
        try:
            if payload is not None and via is not None:
                self.ex.read(via, Payload([payload]))
            self.ex.compute(codec.typed(self.program.type, new))
            probe = len(self.ex.steps), self.ex.view
            self.ex.compute(codec.typed(self.program.type, new))  # room for F, the commit's final compute
            self.ex.undo(*probe)
            fits = steps == 0 or self.ex.meter.room(INTAKE)
        except errors.BudgetExceeded:
            if steps == 0:
                raise  # this one message alone does not fit
            fits = False
        if not fits:
            self.ex.undo(steps, before)
            self.state = self._bound(self.program.State.from_value(value))
            return "full"
        self.value, self.handled, self.base = new, True, len(self.ex.steps)
        self.version += 1
        if input_id is not None:
            self.inputs.append(input_id)
        return "entered" if end is not None else "accepted"

    # ---- commits ---------------------------------------------------------------------------------------

    def changed(self) -> bool:
        """The state function did something since the last commit."""
        return len(self.ex.steps) > self.base or self.state.to_value() != self.value

    def commit(self) -> None:
        """``H₁ … H_k · T · F``: the steps so far, then F, the final state, unless the steps ended with
        terminate; nothing if there is neither a handler step nor a change."""
        moved = self.changed()
        if not moved and not self.handled:
            return
        if self.ex.view is not None:  # F, even when only handlers ran
            self.value = self.checked()
            self.ex.compute(codec.typed(self.program.type, self.value))
        self.version += moved
        ex, inputs = self.ex, self.inputs
        self.activation.commit(ex, inputs)
        self._begin()

    def done_here(self) -> None:
        """The empty commit: nothing to do until the context changes."""
        self.activation.commit(self.ex)


class StandardExecutor(raw.Executor, Generic[S]):
    State: type[S]  # the program's state class: from ``StandardExecutor[S]``, or given
    control_field: ClassVar[str | None] = None
    _table: ClassVar[dict[tuple[str, Any], str]] = {}
    _tags: ClassVar[dict[tuple[str, str], type[Message]]] = {}

    def __init_subclass__(cls, **kw: Any) -> None:
        super().__init_subclass__(**kw)
        for base in () if "State" in cls.__dict__ else cls.__dict__.get("__orig_bases__", ()):
            for a in typing.get_args(base):
                if isinstance(a, type) and issubclass(a, State):
                    setattr(cls, "State", a)  # the class given as ``S``, read at run time: what ``type[S]`` names
        if cls.budget is not None:
            cls.budget.check()
        cls._table = _entries(cls)
        for name in cls._table.values():
            if hasattr(StandardExecutor, name):
                raise TypeError(f"{cls.__name__}.{name}: the SDK uses this name itself; give the entry point another")
        cls._tags = {}
        for kind, key in cls._table:
            if kind == "handle" and key is not DEFAULT:
                tag = key._tag_entry()
                if tag in cls._tags:
                    raise TypeError(f"{cls.__name__} handles {key.__name__} and {cls._tags[tag].__name__}, which have the same tag {tag}")
                cls._tags[tag] = key
        if cls.control_field is not None and hasattr(cls, "State"):
            if cls.control_field not in cls.State.__dataclass_fields__:
                raise TypeError(f"{cls.__name__}: {cls.State.__name__} has no field {cls.control_field!r}")

    # ---- what a program may define ------------------------------------------------------------------------

    def check(self, before: Any, after: Any) -> bool:
        """Whether this change of the state is allowed (``before`` is ``None``: an initial state)."""
        return True

    def accepts_input(self, state: Any) -> bool:
        """Whether an external input may be taken in ``state``: the executor then stays executable."""
        return any(kind == "input" for kind, _ in self._table)

    # ---- the template --------------------------------------------------------------------------------------

    def execute(self, activation: raw.Activation) -> None:
        run = _Run(self, activation)
        try:
            entered = self.handle_messages(run)
            clean = self.run_control_state(run) if not entered else False
            run.commit()
        except (errors.BudgetExceeded, errors.TooLarge) as e:
            if e is not activation._refusal:
                raise  # the program's own: from another client it uses, say. It says nothing about this commit
            return self._refused(activation, e)
        self.finish(run, clean)
        if activation.commit_count == 0:  # the model knows: nothing to do on this view (a hint for the release)
            activation._act.idle = True

    def handle_messages(self, run: _Run) -> bool:
        """Each observed message once. ``True``: a handler entered a control state, which ends the
        activation. Deferred messages take no room, so they keep nothing else from being offered; the
        accepted ones may fill a third of a commit, so that the state function can answer them in it. What
        is left then comes first at a later activation."""
        waiting = [(p, m, count) for p, h in run.activation.view.endpoints.items() for m, count in h.items()]
        if waiting:
            at = run.activation.right_id % len(waiting)
            waiting = waiting[at:] + waiting[:at]
        for via, m, count in waiting:
            for _ in range(count):
                if not run.ex.meter.room(INTAKE):
                    run.all_offered = False
                    return False
                did = self._offer(run, via, m)
                if did == "entered":
                    run.all_offered = False
                    return True
                if did == "full":
                    run.all_offered = False
                    return False
                if did == "deferred":
                    break  # its equals would be deferred too
        if self.accepts_input(run.state):
            for i in run.activation.inputs:
                fn, x = self._input(i.body)
                if fn is not None and run.ex.meter.room(INTAKE) and run.offer(fn, x, input_id=i.id) == "entered":
                    return True
        return False

    def _offer(self, run: _Run, via: Endpoint, m: bytes) -> str:
        try:
            value = codec.decode(m)
        except codec.EncodingError:
            value = None
        if isinstance(value, dict):
            for key in {k for k, _ in self._tags}:
                tag = value.get(key)
                message = self._tags.get((key, tag)) if isinstance(tag, str) else None
                if message is not None and (x := message.from_value(value)) is not NOT_DECODED:
                    return run.offer(getattr(self, self._table["handle", message]), x, via=via, payload=m)
        name = self._table.get(("handle", DEFAULT))
        if name is None:  # no default handler: kept
            run.deferred_at.append(run.version)
            return "deferred"
        return run.offer(getattr(self, name), Unhandled(m, value), via=via, payload=m)

    def _input(self, body: bytes) -> tuple[Callable | None, Any]:
        for kind, key in self._table:
            if kind == "input" and key is not DEFAULT and (x := key.from_bytes(body)) is not NOT_DECODED:
                return getattr(self, self._table[kind, key]), x
        name = self._table.get(("input", DEFAULT))
        return (getattr(self, name), body) if name is not None else (None, None)

    def _function(self, run: _Run) -> Callable | None:
        name = self._table.get(("state", DEFAULT if self.control_field is None else run.control))
        return getattr(self, name) if name is not None else None

    def run_control_state(self, run: _Run) -> bool:
        """Once, if the control state has a function. ``True``: it returned having done nothing."""
        fn = self._function(run)
        if fn is None:
            return True
        version = run.version
        ctx: TransitionContext = TransitionContext(run)
        if fn(ctx) is not None:
            raise ProgramError(f"{fn.__qualname__} returned a value; a state function returns nothing, or ctx.enter(...), ctx.terminate()")
        ctx._close()
        return run.version == version and not run.changed()

    def finish(self, run: _Run, clean: bool) -> None:
        """The empty commit if there is nothing to do on this local view (§4.2); else only the release."""
        left = sum(len(h) for h in run.activation.view.endpoints.values())
        seen = left == 0 or run.all_offered and all(v == run.version for v in run.deferred_at)
        if (clean or self._function(run) is None) and seen and not self.accepts_input(run.state):
            run.done_here()

    def _refused(self, activation: raw.Activation, e: Exception) -> None:
        name = self._table.get(("refusal", DEFAULT))
        if name is None:
            raise e
        run, before = _Run(self, activation), activation.commit_count
        fn = getattr(self, name)
        ctx: TransitionContext = TransitionContext(run)
        if fn(ctx, e) is not None:
            raise ProgramError(f"{fn.__qualname__} returned a value; a state function returns nothing, or ctx.enter(...), ctx.terminate()")
        ctx._close()
        if activation.commit_count == before and not run.changed():
            raise e  # it did nothing: the refusal stands
        run.commit()

    # ---- from outside an activation --------------------------------------------------------------------------

    @classmethod
    def initial(cls, state: Any = None, **fields: Any) -> Payload:
        """The private data of a new executor of this type."""
        x = state if state is not None else cls.State(**fields)
        if type(x) is not cls.State or not cls().check(None, x):
            raise ProgramError(f"{cls.type}: not an initial state: {x!r}")
        return codec.typed(cls.type, x.to_value())
