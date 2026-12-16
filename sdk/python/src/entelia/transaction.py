"""Program API, internal: what a guard, a handler and a transition's body get (sdk.md §7.3): the
state and view, and for a transition the ``Transaction`` that builds one commit. See
``entelia.declarative``."""

from __future__ import annotations

import dataclasses
from typing import Any

from . import effects
from .errors import ProgramError
from .execution import Execution
from .schema import to_payload
from .wire import ChannelName, Endpoint, View

__all__ = ["ChildEnds", "Guard", "HandlerContext", "Transaction"]

class Guard:
    """What a guard reads: a copy of the state and the view. Changes are discarded."""

    def __init__(self, state: Any, view: View) -> None:
        self.state, self.view = state, view

    def owns(self, ep: Endpoint | None) -> bool:
        return ep is not None and ep in self.view.endpoints


class HandlerContext(Guard):
    """A handler's context: the state to change, the view before the event (C9.3, ``Λ_{i−1}``), the
    endpoint the message was read through (``None`` for an external input) or the input's id.
    A handler has no channel operation: the SDK reads the message (C9.2)."""

    def __init__(self, state: Any, view: View, via: Endpoint | None, input_id: int | None) -> None:
        super().__init__(state, view)
        self.via, self.input_id = via, input_id


@dataclasses.dataclass(frozen=True)
class ChildEnds:
    """A child's own initial ends, as its state may name them: its end of the spawn channel and
    its ends of the link channels (``Transaction.spawn(links=k)``)."""

    spawn: Endpoint
    links: list[Endpoint]


class Transaction:
    """A transition's local execution under construction (C9.3 ``ô``): the operations of one commit
    and the state it ends in. Nothing is sent until the whole commit is built and checked; the
    Engine checks it again. It is not a transaction over anything outside the commit: an external
    call made in a transition body is not undone if the commit is not applied."""

    def __init__(self, ex: Execution, state: Any, program: Any = None) -> None:
        self._ex, self.state, self._program = ex, state, program

    # ---- external effects (sdk.md §6.5) ----------------------------------------------------------

    def _reservations(self) -> Any:
        field = getattr(self._program, "reservations_field", None)
        if field is None:
            raise ProgramError("effect reservations need 'reservations = \"<field>\"' on the program")
        return getattr(self.state, field)

    def reserve(self, key: str) -> None:
        """Records the intent of a non-repeatable effect ``key`` in the state, under the current
        right. Once this commit is applied the reservation is durable; a later commit of the same
        activation may then run the effect (``effect(…, key=key, repeatable=False)``), at most once.
        Under any later right the reservation is ``uncertain``."""
        from .worker import current  # noqa: PLC0415

        ctx = current()
        if ctx is None:
            raise ProgramError("a reservation needs an activation (its right)")
        self._reservations()[key] = ctx.right

    def settle(self, key: str) -> None:
        """Removes the reservation ``key`` (its effect's result, or its uncertainty, is recorded)."""
        self._reservations().pop(key, None)

    def effect(self, fn: Any, *args: Any, key: str | None = None, repeatable: bool = True,
               timeout_ms: int | None = None, **kwargs: Any) -> Any:
        """``fn(*args, **kwargs)``, an external call, under the effect protocol (sdk.md §6.5):
        checked before it starts (activation live, budget not spent, the steps built so far within
        the commit's budget, time left), with a timeout (``entelia.deadline_timeout``). A
        non-repeatable effect (``repeatable=False``) needs ``key`` reserved in the committed state
        under the current right; its lost answer raises ``EffectUncertain``. The result is part of
        this commit: if the commit is not applied, the runtime reports the effect (uncertain, or
        discarded if repeatable)."""
        from .program import NOT_DECODED  # noqa: PLC0415
        from .worker import _running  # noqa: PLC0415

        act = _running()
        reserved = None
        if not repeatable and act is not None and self._program is not None:
            x0 = self._program.state_of(act.view.data)
            if x0 is not NOT_DECODED:
                reserved = self._program.reservations(x0).get(key)
        return effects.run(act, fn, args, kwargs, key=key, repeatable=repeatable, reserved=reserved,
                           timeout_ms=timeout_ms, meter=self._ex.meter)

    @property
    def view(self) -> View:
        """The view reached so far (after the intake and the operations already built)."""
        return self._ex.view

    def owns(self, ep: Endpoint | None) -> bool:
        return ep is not None and self._ex.view is not None and ep in self._ex.view.endpoints

    def send(self, ep: Endpoint, message: Any) -> None:
        """Writes one message on ``ep`` (Compute adding it to the private data, then write)."""
        self._ex.send(ep, to_payload(message))

    def spawn(self, program: Any, state: Any = None, *, sign: str = "+", links: int = 0,
              **fields: Any) -> Any:
        """Creates an executor of ``program``; returns this executor's end of the new channel, or,
        with ``links=k``, ``(end, [l₁ … l_k])``: ``k`` more channels to the child, made right after
        it (``dup`` across the new channel), this executor holding the ``l``'s.

        The child's initial state is ``state``; or ``state(ends)``, a function of the child's own
        ends (``ends.spawn``, ``ends.links``) for a child whose state names them (SEL6
        ``InitLinked``); or ``program``'s state class built from ``fields``.

        ``program`` may be a type name: then ``state`` (or ``state(ends)``) is the child's
        initialization parameters, encoded field values, and its initial state comes from the type's
        descriptor without its code, or from its implementation if it has none
        (``packages.initial_payload``, worker-package.md §5). The same two steps either way."""
        if isinstance(program, str):
            return self._spawn_named(program, state, sign, links)
        prog = program() if isinstance(program, type) else program
        if state is None:
            state_cls = getattr(prog, "State", None)
            if state_cls is None:
                raise ProgramError(f"{prog.type}: give the child's state")
            state = state_cls(**fields)
        elif fields:
            raise ProgramError("give the child's state or its fields, not both")
        # names of this commit's later allocations (K3.2): comp, spawn, then one dup per link
        child_links = [Endpoint(self._ex.next_name(after=2 + j), "-" if sign == "+" else "+") for j in range(links)]
        build = (lambda e: state(ChildEnds(e.dual, list(child_links)))) if callable(state) else state
        end = self._ex.spawn_typed(prog, build, sign)
        mine = [self._ex.dup(end, sign) for _ in range(links)]
        assert [m.dual for m in mine] == child_links, (mine, child_links)
        return (end, mine) if links else end

    def _spawn_named(self, type_: str, params: Any, sign: str, links: int) -> Any:
        from .packages import initial_payload
        chan = self._ex.next_name(after=1)  # the spawn follows the comp
        child_links = [Endpoint(self._ex.next_name(after=2 + j), "-" if sign == "+" else "+") for j in range(links)]
        if callable(params):
            params = params(ChildEnds(Endpoint(chan, sign).dual, list(child_links)))
        end = self._ex.spawn_data(initial_payload(type_, params or {}), sign, chan)
        mine = [self._ex.dup(end, sign) for _ in range(links)]
        assert [m.dual for m in mine] == child_links, (mine, child_links)
        return (end, mine) if links else end

    def dup(self, via: Endpoint, sign: str = "+") -> Endpoint:
        """A new channel across ``via``: returns this executor's end; the dual goes to the owner of
        ``via``'s dual."""
        return self._ex.dup(via, sign)

    def xfer(self, ep: Endpoint, via: Endpoint) -> None:
        """Transfers ``ep`` over ``via`` to the owner of ``via``'s dual."""
        self._ex.xfer(ep, via)

    def close(self, chan: ChannelName | Endpoint) -> None:
        self._ex.close(chan.chan if isinstance(chan, Endpoint) else chan)

    def terminate(self) -> None:
        """Ends this executor (``term``): the last operation of the commit; no state is written."""
        self._ex.term()
