"""Core C9.3 written on ``entelia.raw`` alone, for the witnesses: a program is functions of its view and its state, and one
commit is ``H₁ … H_k · T · F``. Test code: what programs are written with is ``entelia.standard``."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from typing import Any

from entelia import codec, raw
from entelia.errors import ProgramError
from entelia.execution import Execution
from entelia.wire import Endpoint, Payload, Read, Step, View

NOT_DECODED = object()  # no state, or no input, of this program


@dataclass(frozen=True)
class ChannelEvent:
    ep: Endpoint
    value: Payload  # one message


@dataclass(frozen=True)
class ExternalEvent:
    input_id: int
    value: Any


@dataclass(frozen=True)
class Transition:
    """The next state, or a function of the execution to it once ``fragment`` has named its channels."""
    state: Any
    fragment: Callable[[Execution], None] = lambda ex: None


@dataclass
class Commit:
    kind: str  # "step", "rest", or "none": nothing to do, and not a rest
    steps: list[Step] = field(default_factory=list)
    inputs: list[int] = field(default_factory=list)
    events: list[Any] = field(default_factory=list)


class Functional(raw.Executor):
    """``handler_graph``: the changes of ``control`` a handler may make; a transition makes none."""

    handler_graph: frozenset | set = frozenset()

    def decode(self, v: Any) -> Any: return v
    def decode_input(self, body: bytes) -> Any: return NOT_DECODED
    def control(self, x: Any) -> Any: return None
    def is_initial(self, x: Any) -> bool: return True
    def invariant(self, x: Any) -> bool: return True
    def handle(self, view: View, x: Any, event: Any) -> Any: raise NotImplementedError
    def transition(self, view: View, x: Any) -> Transition | None: return None
    def rest(self, view: View, x: Any) -> bool: return False

    def written(self, x: Any) -> Payload:
        if not self.invariant(x):
            raise ProgramError(f"{self.type}: the invariant does not hold: {x!r}")
        return codec.typed(self.type, x)

    def initial_data(self, x: Any) -> Payload:
        if not self.is_initial(x):
            raise ProgramError(f"{self.type}: not an initial state: {x!r}")
        return self.written(x)

    def execute(self, activation: raw.Activation) -> None:
        while True:
            c = build(self, activation.view, activation.right_id, activation.commit_count,
                      [(i.id, i.body) for i in activation.inputs])
            if c.kind == "none":
                return
            ex = raw.Execution(activation)
            for s in c.steps:
                ex.add(s)
            activation.commit(ex, c.inputs)
            if c.kind == "rest":
                return


def build(program: Functional, view: View, x: int, n: int, inputs: Sequence[tuple[int, bytes]] = ()) -> Commit:
    """One commit on ``view``, under the right ``x`` after ``n`` commits."""
    decoded = codec.decode_typed(view.data)
    s = program.decode(decoded[1]) if decoded is not None and decoded[0] == program.type else NOT_DECODED
    if s is NOT_DECODED:
        raise ProgramError(f"the data is not a state of {program.type}")
    ex = Execution(view, x, n)
    events: list[Any] = [ChannelEvent(p, Payload([m])) for p, h in view.endpoints.items() for m, k in h.items() for _ in range(k)]
    taken = [(i, v) for i, body in inputs if (v := program.decode_input(body)) is not NOT_DECODED]
    events += [ExternalEvent(i, v) for i, v in taken]
    for e in events:
        new = program.handle(ex.view, s, e)
        change = (program.control(s), program.control(new))
        if change[0] != change[1] and change not in program.handler_graph:
            raise ProgramError(f"{program.type}: a handler may not go {change}")
        if isinstance(e, ChannelEvent):
            ex.read(e.ep, e.value)
        ex.compute(program.written(new))
        s = new
    t = program.transition(ex.view, s)
    final = program.written(s)  # F: x_k, unless a transition is taken
    if t is not None:
        start, before = len(ex.steps), ex.view
        try:
            t.fragment(ex)
        except raw.IllegalStep as e:
            if e.premise != "term_not_first_commit":
                raise
            ex.undo(start, before)  # the next activation's first commit takes it
            if not events:
                return Commit("none")
            t = None
    if t is not None:
        assert not any(isinstance(step, Read) for step in ex.steps[start:]), "what is read is read by handlers"
        if ex.view is not None:
            after = t.state(ex) if callable(t.state) else t.state
            if program.control(after) != program.control(s):
                raise ProgramError(f"{program.type}: a transition does not change the control state")
            final = program.written(after)
    elif not events:
        return Commit("rest" if program.rest(view, s) else "none")
    if ex.view is not None:  # F ends every commit, unless its fragment ended with term
        ex.compute(final)
    return Commit("step", ex.steps, [i for i, _ in taken], events)
