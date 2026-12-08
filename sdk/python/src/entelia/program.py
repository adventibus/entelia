"""Level 2: the Standard Program Model (sdk.md §4, Core C9; Lean
``StandardProgram``, ``Core/StandardProgram.lean``).

A program is written as its parts — states and their codec, control, initial states, typed input,
``admit``, ``handle``, ``transition``, ``rest``, the graphs ``Rh`` and ``Rt``, an optional invariant
and refinement projection — and a replaceable program-level schedule. ``translate`` builds one
commit exactly as C9.3 (``B_τ[P]``): the rest ``[]``, or intake fragments ``[read, comp]`` /
``[comp]`` then at most one transition fragment ``ô`` then the final ``comp`` (none after ``term``),
with at least one handler step or a transition. What can be checked at run time is checked
(sdk.md §4.5); a failed check is a ``ProgramError`` and nothing is sent.
"""

from __future__ import annotations

import copy
from collections.abc import Callable, Hashable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any, ClassVar, Generic, Literal, Protocol, TypeVar

from . import codec
from .errors import ProgramError
from .execution import Execution, IllegalStep
from .wire import Endpoint, Payload, Read, Spawn, Step, View

if TYPE_CHECKING:
    from .worker import Activation

X = TypeVar("X")
Ctl = Hashable


@dataclass(frozen=True)
class ChannelEvent:
    """``(p, m)``: a payload ``m`` read from the observed endpoint ``p``."""

    ep: Endpoint
    value: Payload


@dataclass(frozen=True)
class ExternalEvent:
    """A pending input ``ι`` of an exposed executor, decoded by ``decode_input``; an event is the
    input, identified by its id."""

    input_id: int
    value: Any = field(compare=False, hash=False)


Event = ChannelEvent | ExternalEvent


@dataclass(frozen=True)
class Transition(Generic[X]):
    """One ``(ô, x') ∈ T``: the successor state and the fragment that builds ``ô``.

    ``state`` may also be a function of the ``Execution``, called once after the fragment: for a
    state that names channels the fragment allocates, whose canonical names ``alloc(x, n, i)`` are
    known only there (K3.2). It must depend only on the fragment's steps and add none. Every check
    applies to the state it returns. A fragment may be dropped and run again later (sdk.md §4.3
    step 3), so it must have no effect outside the execution it builds."""

    state: X | Callable[[Execution], X]
    fragment: Callable[[Execution], None] = lambda ex: None


Graph = Callable[[Ctl, Ctl], bool] | AbstractSet[tuple[Ctl, Ctl]]


@dataclass(frozen=True)
class Projection:
    """``π : X → X_base`` with the base relation ``R_base`` on π-images (C9.4 P-2, refinement)."""

    image: Callable[[Any], Hashable]
    base: Graph


def _related(graph: Graph, a: Ctl, b: Ctl) -> bool:
    return graph(a, b) if callable(graph) else (a, b) in graph


class Schedule(Protocol):
    """The program-level schedule (C9.3, "a parameter"); not the Engine's scheduling (sdk.md §4.2).
    ``external`` are the pending inputs not yet taken in this commit, decoded, oldest first."""

    def next_event(self, view: View, x: Any, external: Sequence[ExternalEvent], declined: AbstractSet[Event]) -> Event | None: ...

    def take_transition(self, view: View, x: Any, events_taken: int) -> bool: ...

    def prefer_rest(self, view: View, x: Any) -> bool: ...


class DefaultSchedule:
    """Endpoints in canonical order, each occurrence of their incoming payload in canonical order
    as a one-occurrence event; then external inputs oldest first; a transition after intake; a
    step before a rest."""

    def next_event(self, view: View, x: Any, external: Sequence[ExternalEvent], declined: AbstractSet[Event]) -> Event | None:
        for ep, incoming in view.endpoints.items():
            for m, _ in incoming.items():  # noqa: PERF102 — a Payload, not a dict
                event = ChannelEvent(ep, Payload([m]))
                if event not in declined:
                    return event
        for event in external:
            if event not in declined:
                return event
        return None

    def take_transition(self, view: View, x: Any, events_taken: int) -> bool:
        return True

    def prefer_rest(self, view: View, x: Any) -> bool:
        return False


class StandardProgram(Generic[X]):
    """A Standard Program for the type ``type`` (C9.2). Program objects are stateless: everything
    a program knows between commits is its state ``x``, kept in the executor's data (P-7)."""

    type: ClassVar[str]

    # graphs (C9.2) and optional properties (C9.4 P-2, P-6)
    handler_graph: ClassVar[Graph | None] = None
    transition_graph: ClassVar[Graph | None] = None
    projection: ClassVar[Projection | None] = None
    schedule: ClassVar[Schedule] = DefaultSchedule()

    # state, codec and control (C9.2; Lean dec, enc, control). The defaults suit states that are
    # values of the codec's data model and have no separate control part.
    def encode(self, x: X) -> codec.Value:
        return x

    def decode(self, v: codec.Value) -> X | None:
        return v

    def control(self, x: X) -> Ctl:
        return x

    def is_initial(self, x: X) -> bool:
        return True

    def initial(self, **params: Any) -> X:
        raise NotImplementedError(f"{type(self).__name__} defines no initial-state constructor")

    def decode_input(self, body: bytes) -> Any | None:
        """The typed input ``In``; ``None``: not an input of this program (never offered)."""
        return None

    # events and their policy (C9.2)
    def admit(self, view: View, x: X, event: Event) -> bool:
        """Default: every event, if the program has a handler; none otherwise."""
        return type(self).handle is not StandardProgram.handle

    def handle(self, view: View, x: X, event: Event) -> X:
        raise NotImplementedError(f"{type(self).__name__} handles no event")

    def transition(self, view: View, x: X) -> Transition[X] | None:
        return None

    def rest(self, view: View, x: X) -> bool:
        return False

    def invariant(self, x: X) -> bool:
        return True

    # ---- derived -----------------------------------------------------------------------------

    def typed_state(self, x: X) -> Payload:
        """``{⟨τ, enc(x)⟩}``, the data of an executor in state ``x``."""
        try:
            return codec.typed(self.type, self.encode(x))
        except codec.EncodingError as e:
            raise ProgramError(f"{self.type}: a state outside the data model: {e}") from None

    def state_of(self, data: Payload) -> X | None:
        """``x`` if the data is exactly one typed state of this type that ``decode`` accepts."""
        decoded = codec.decode_typed(data)
        if decoded is None or decoded[0] != self.type:
            return None
        return self.decode(decoded[1])  # None: not a state of this type

    def make_initial(self, **params: Any) -> X:
        """``initial(**params)``, checked to be initial (and to satisfy the invariant)."""
        x = self.initial(**params)
        self.check_initial(x)
        return x

    def check_initial(self, x: X) -> None:
        if x is None:
            raise ProgramError(f"{self.type}: None is not a state")
        if not self.is_initial(x):
            raise ProgramError(f"{self.type}: not an initial state: {x!r}")
        if not self.invariant(x):
            raise ProgramError(f"{self.type}: an initial state violates the invariant: {x!r}")
        self._round_trip(x)

    def _round_trip(self, x: X) -> None:
        """P-1: ``decode(encode(x)) == x`` (Lean ``WellFormed.dec_enc``)."""
        try:
            back = self.decode(codec.decode(codec.encode(self.encode(x))))
        except codec.EncodingError as e:
            raise ProgramError(f"{self.type}: a state outside the data model: {e}") from None
        if x is None or back is None:  # None means "not a state" (state_of)
            raise ProgramError(f"{self.type}: None is not a state (decode(encode(x)) gave {back!r})")
        if back != x:
            raise ProgramError(f"{self.type}: decode(encode(x)) != x for {x!r} (got {back!r})")


# ---- translation of one commit (C9.3) -----------------------------------------------------------


@dataclass
class Commit:
    """One translated commit: ``rest`` (``[]``), ``step`` (``steps``, with the external inputs
    taken), or ``none`` (nothing to commit: release). ``states`` is the expansion ``x0 … x'``."""

    kind: Literal["rest", "step", "none"]
    steps: list[Step] = field(default_factory=list)
    inputs: list[int] = field(default_factory=list)
    states: list[Any] = field(default_factory=list)
    events: list[Event] = field(default_factory=list)


def _edge(program: StandardProgram, graph: Graph | None, kind: str, x: Any, x1: Any) -> None:
    """P-2 (and P-4): an edge keeps ``control`` or follows the declared graph; with a projection,
    keeps ``π`` or follows ``R_base``."""
    declared = program.handler_graph is not None or program.transition_graph is not None
    if declared:
        a, b = program.control(x), program.control(x1)
        if a != b and not (graph is not None and _related(graph, a, b)):
            raise ProgramError(f"{program.type}: a {kind} edge {a!r} -> {b!r} outside the graph")
    if program.projection is not None:
        pa, pb = program.projection.image(x), program.projection.image(x1)
        if pa != pb and not _related(program.projection.base, pa, pb):
            raise ProgramError(f"{program.type}: a {kind} edge {pa!r} -> {pb!r} outside the base relation")


def _state(program: StandardProgram, x: Any, checks: bool) -> None:
    if checks:
        if not program.invariant(x):
            raise ProgramError(f"{program.type}: a state violates the invariant: {x!r}")
        program._round_trip(x)


def check_spawn(init: Payload, hosted: Mapping[str, StandardProgram]) -> None:
    """C9.3 clause 4 (Lean ``WellFormed.spawns_typed``, ``TypedInitialData``): a spawn copies exactly one typed
    state; for a hosted type, one ``decode`` accepts that is initial and satisfies the invariant."""
    decoded = codec.decode_typed(init)
    if decoded is None:
        raise ProgramError("a spawn whose payload is not exactly one typed state")
    child = hosted.get(decoded[0])
    if child is None:
        return  # not hosted here: initiality is the author's obligation (sdk.md §4.4)
    x = child.decode(decoded[1])
    if x is None:
        raise ProgramError(f"a spawn of {decoded[0]} whose state does not decode")
    child.check_initial(x)


def translate(
    program: StandardProgram,
    view: View,
    x: int,
    n: int,
    inputs: Sequence[tuple[int, bytes]] = (),
    *,
    hosted: Mapping[str, StandardProgram] | None = None,
    checks: bool = True,
) -> Commit:
    """One commit of ``B_τ[P]`` on the right's view ``Λ0`` under ``(x, n)``; ``inputs`` are the
    pending external inputs ``(id, body)``, oldest first (sdk.md §4.3)."""
    hosted = {program.type: program, **(hosted or {})}
    x0 = program.state_of(view.data)
    if x0 is None:
        raise ProgramError(f"the data is not one typed state of {program.type}")
    _state(program, x0, checks)
    schedule = program.schedule

    # 1. Rest, when the schedule prefers it.
    if program.rest(view, copy.deepcopy(x0)) and schedule.prefer_rest(view, copy.deepcopy(x0)):
        return Commit("rest", states=[x0])

    # 2. Intake: admit and handle see the same pre-event view Λ_{i−1}.
    ex = Execution(view, x, n)
    external = []
    for id, body in inputs:
        value = program.decode_input(body)
        if value is not None:  # an input that does not decode is never offered
            external.append(ExternalEvent(id, value))
    states, events, taken = [x0], [], []
    declined: set[Event] = set()
    xi = x0
    while True:
        remaining = [e for e in external if e.input_id not in taken]
        event = schedule.next_event(ex.view, copy.deepcopy(xi), remaining, frozenset(declined))
        if event is None:
            break
        before = ex.view
        if isinstance(event, ChannelEvent):
            if event.ep not in before.endpoints or not event.value or not event.value <= before.endpoints[event.ep]:
                raise ProgramError(f"the schedule offered {event!r}, which has not arrived")
        else:
            pending = next((e for e in remaining if e.input_id == getattr(event, "input_id", None)), None)
            if pending is None or pending.value != event.value:
                raise ProgramError(f"the schedule offered {event!r}, not a pending input left")
            event = pending
        if event in declined:
            raise ProgramError(f"the schedule offered a declined event again: {event!r}")
        if not program.admit(before, copy.deepcopy(xi), event):
            declined.add(event)  # deferred admission: the occurrence stays in h(p) (P-3)
            continue
        x1 = program.handle(before, copy.deepcopy(xi), event)
        if checks:
            _edge(program, program.handler_graph, "handler", xi, x1)
        _state(program, x1, checks)
        try:
            if isinstance(event, ChannelEvent):
                ex.read(event.ep, event.value)
            else:
                taken.append(event.input_id)
            ex.comp(program.typed_state(x1))
        except IllegalStep as e:
            raise ProgramError(f"intake: {e}") from None
        xi = x1
        states.append(x1)
        events.append(event)

    # 3. Transition, on the view Λ_k reached by intake.
    t = None
    term_dropped = False
    if schedule.take_transition(ex.view, copy.deepcopy(xi), len(events)):
        t = program.transition(ex.view, copy.deepcopy(xi))
    if t is not None:
        start, before_fragment = len(ex.steps), ex.view
        try:
            t.fragment(ex)
        except IllegalStep as e:
            if e.premise != "term_not_first_commit":
                raise ProgramError(f"transition fragment: {e}") from None
            # A fragment ending in term is taken only by an activation's first commit (K: term
            # needs n = 0): here it is dropped, and the activation's next first commit takes it.
            ex.view, ex.steps[start:] = before_fragment, []
            t, term_dropped = None, True
    if t is not None:
        try:  # x', once the fragment's names are known
            x_t = t.state(ex) if callable(t.state) else t.state
        except IllegalStep as e:
            raise ProgramError(f"transition state: {e}") from None
        fragment = ex.steps[start:]
        for step in fragment:
            if isinstance(step, Read):  # Lean WellFormed.no_read: reads are intake only
                raise ProgramError("a read in a transition fragment")
            if isinstance(step, Spawn):
                check_spawn(step.init, hosted)
        if checks:
            _edge(program, program.transition_graph, "transition", xi, x_t)
            if not program.invariant(x_t):
                raise ProgramError(f"{program.type}: a state violates the invariant: {x_t!r}")
            if ex.view is not None:  # written by the final comp: it must round-trip (P-1)
                program._round_trip(x_t)
        states.append(x_t)

    # 4. The final state: x' when a transition is taken (even a falsy one), else x_k.
    final = x_t if t is not None else xi
    if ex.view is not None:  # unless the fragment ended with term (Lean FinalFragment)
        ex.comp(program.typed_state(final))

    # 5. A step needs a handler step or a transition; otherwise the rest, or nothing.
    if events or t is not None:
        return Commit("step", ex.steps, taken, states, events)
    # Never a rest instead of a dropped ``term``: a rest could leave the executor dormant for good.
    if not term_dropped and program.rest(view, copy.deepcopy(x0)):
        return Commit("rest", states=[x0])
    return Commit("none", states=[x0])


def run_standard(program: StandardProgram, act: Activation, hosted: Mapping[str, StandardProgram] | None = None,
                 *, checks: bool = True) -> bool:
    """A Level 2 activation (sdk.md §4.3, §6): translated commits while each is a step; a rest
    ends it; when a commit would be neither, it returns and the runtime releases. It also returns
    when the Worker is stopping. True when it returns having committed nothing: the runtime then
    releases with a hint, so an executor that waits does not come straight back.

    A rest while a pending input decodes is refused (K4): the input would wait on an executor
    that no longer runs."""
    takes_input = type(program).decode_input is not StandardProgram.decode_input
    idle = True
    while not act.ended and not act.stopping:
        inputs = [(i.id, i.body) for i in act.inputs()] if takes_input else []
        commit = translate(program, act.view, act.right.x, act.right.n, inputs, hosted=hosted, checks=checks)
        if commit.kind == "none":
            return idle
        if commit.kind == "rest":
            if any(program.decode_input(body) is not None for _, body in inputs):
                raise ProgramError(f"{program.type}: a rest with a pending input left (K4)")
            act.rest()
            return False
        act.commit(commit.steps, commit.inputs)
        idle = False
    return False
