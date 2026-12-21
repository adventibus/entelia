"""Level 1, ``entelia.raw``: the execution contract of Formal's Concrete Execution Model
(docs/plans/sdk-interface.md §3), with nothing added.

An ``Executor`` is given one ``Activation`` at a time: the local view, and ``commit``. It knows no
control state, no handler and no recovery. The names are those of Formal's TERMINOLOGY.md.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from typing import Any, ClassVar

from . import errors
from .client import EngineClient as Client
from .execution import IllegalStep
from .execution import Execution as _Execution
from .wire import Alloc, ChannelName, Endpoint, Init, Payload, Read, Spawn, Write
from .wire import Close, Input as ExternalInput
from .wire import Comp as Compute
from .wire import Dup as Duplicate
from .wire import Term as Terminate
from .wire import View as LocalView
from .wire import Xfer as Transfer

__all__ = ["Activation", "ActivationEnded", "Alloc", "ChannelName", "Client", "Close", "Compute", "Duplicate", "Endpoint",
           "Execution", "Executor", "ExternalInput", "IllegalStep", "Init", "LocalView", "Payload", "Read", "Spawn",
           "Terminate", "Transfer", "Write"]


class ActivationEnded(BaseException):
    """The activation is over and nothing more can be committed. Not an ``Exception``: a program's
    own ``except Exception`` must not swallow it."""

    def __init__(self, cause: BaseException | None = None) -> None:
        super().__init__(str(cause) if cause is not None else "the activation is over")
        self.cause = cause


class Execution(_Execution):
    """A local execution, built step by step on the local view of ``activation`` and checked as it
    is built; new channels get their canonical names. With no step it is the empty execution."""

    def __init__(self, activation: Activation) -> None:
        self._activation, act = activation, activation._act
        super().__init__(act.view, act.right.x, act.right.n, _meter(act))


    def add(self, step: Any) -> None:
        try:
            super().add(step)
        except errors.BudgetExceeded as e:
            self._activation._refusal = e
            raise


def _meter(act: Any) -> Any:
    from .budget import Meter

    return Meter(act.budget)


class Activation:
    """The period in which this Worker holds one right. ``view`` is the local view: what was
    observed at the acquire, advanced only by the own commits; there is no new observation."""

    def __init__(self, act: Any) -> None:
        self._act = act
        self._inputs: list[ExternalInput] | None = None
        self._refusal: Exception | None = None  # of an execution here, that it is too large: nothing of it is sent

    @property
    def view(self) -> LocalView:
        return self._act.view

    @property
    def right_id(self) -> int:
        """For canonical names and records of libraries: not part of the local view."""
        return self._act.right.x

    @property
    def commit_count(self) -> int:
        """The commits already applied under this right: not part of the local view."""
        return self._act.right.n

    @property
    def inputs(self) -> Sequence[ExternalInput]:
        """The pending external inputs, asked for once. They are the program's nondeterminism, not part of
        the local view."""
        if self._inputs is None:
            self._inputs = list(self._act.inputs())
        return self._inputs

    def output(self, key: str, body: bytes) -> None:
        """Posts an output of this exposed executor (K4 egress, outside the model; api.md §3.7). Post
        only what a commit already applied produced, and keep in the state what is still owed, so a
        Worker that stops in between loses none. The first output per key is kept: posting again is
        harmless. Not for an executor that is not exposed."""
        self._act.output(key, body)

    def commit(self, execution: _Execution, inputs: Sequence[int] = ()) -> None:
        """Returns once the commit is applied. If the Engine's answer is lost, the outcome of
        (right id, commit count) is asked for: applied, the activation goes on; not applied, the same
        request is sent again; not to be known, the activation ends. It is never guessed, and never
        replaced by another execution.

        ``inputs``: the ids of the external inputs this execution takes in, each from ``self.inputs``,
        once, and with at least one step.

        A used-up activation budget ends the activation only here, directly after a commit, and
        not after its first: the next commit of work already begun is always sent."""
        act = self._act
        given = {i.id for i in self._inputs or ()}
        if inputs and (not execution.steps or len(set(inputs)) != len(inputs) or not given.issuperset(inputs)):
            raise errors.ProgramError(f"inputs {list(inputs)}: an empty execution, or not (any more) given to this activation")
        first = act.right.n == 0
        try:
            act.commit(execution, list(inputs), refusal=True)  # the budget is applied below, not before
        except errors.ActivationOver as e:
            raise ActivationEnded(e) from None
        except (errors.BudgetExceeded, errors.TooLarge) as e:
            self._refusal = e
            raise
        if inputs and self._inputs is not None:
            self._inputs = [i for i in self._inputs if i.id not in set(inputs)]
        if act.ended:
            raise ActivationEnded()  # it terminated, or its right is lost
        if not first and act.spent:
            raise ActivationEnded(errors.BudgetSpent("the activation's budget is used up"))


class Executor(ABC):
    """A program: what the executors of ``type`` may commit. An instance is not an executor and
    keeps nothing from one activation to the next. Returning from ``execute`` releases the right."""

    type: ClassVar[str]
    budget: ClassVar[Any] = None  # an ``entelia.Budget``: this type's limits over the defaults

    @abstractmethod
    def execute(self, activation: Activation) -> None: ...

    def _run(self, act: Any) -> None:
        """The Worker's adapter: one activation of the Worker, as ``execute`` sees it. Not part of the
        program's interface."""
        activation = Activation(act)
        try:
            self.execute(activation)
        except ActivationEnded as e:
            if e.cause is not None:
                raise e.cause from None
