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
import enum
from collections.abc import Callable, Hashable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any, ClassVar, Generic, Literal, Protocol, TypeVar

from . import codec
from .budget import Budget, Meter
from .errors import BudgetExceeded, ProgramError
from .execution import Execution, IllegalStep
from .wire import Endpoint, Payload, Read, Spawn, Step, View

if TYPE_CHECKING:
    from .failures import Failure
    from .worker import Activation

X = TypeVar("X")
Ctl = Hashable


class NotDecoded(enum.Enum):
    NOT_DECODED = "NOT_DECODED"

    def __repr__(self) -> str:
        return "NOT_DECODED"


NOT_DECODED = NotDecoded.NOT_DECODED
"""What ``decode`` returns for "not a state of this program" and ``decode_input`` for "not an
input of this program" (Lean ``get : C → Option X``, ``none``). Out of band: ``None`` is a value
like any other, so it can be a state and an input."""


@dataclass(frozen=True)
class ChannelEvent:
    """``(p, m)``: a payload ``m`` read from the observed endpoint ``p``."""

    ep: Endpoint
    value: Payload


@dataclass(frozen=True)
class ExternalEvent:
    """A pending input ``ι`` of an exposed executor, decoded by ``decode_input``; an event is the
    input, identified by its id (never compared by value)."""

    input_id: int
    value: Any = field(compare=False, hash=False)


Event = ChannelEvent | ExternalEvent


@dataclass(frozen=True)
class StateAfter(Generic[X]):
    """``x'`` as a function of the ``Execution``, called once after the fragment: for a state that
    names channels the fragment allocates, whose canonical names ``alloc(x, n, i)`` are known only
    there (K3.2). It must depend only on the fragment's steps and add none."""

    function: Callable[[Execution], X]


@dataclass(frozen=True)
class Transition(Generic[X]):
    """One ``(ô, x') ∈ T``: the successor state and the fragment that builds ``ô``.

    ``state`` is the state value, or ``StateAfter(f)`` for a state computed from the execution
    after the fragment. Any other value is a state, a callable one included. Every check applies to
    the state ``x'``. A fragment may be dropped and run again later (sdk.md §4.3 step 3), so it
    must have no effect outside the execution it builds."""

    state: X | StateAfter[X]
    fragment: Callable[[Execution], None] = lambda ex: None
    rule: str | None = None  # the name of the rule that built it, for traces (sdk.md §7.5)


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

    # the Worker's side (sdk.md §6.3–§6.5): what an activation may use, and what a failure leads to
    budget: ClassVar[Budget | None] = None  # unset fields: the Worker's (DEFAULT_BUDGET, the operator's)
    failure_contract: ClassVar[str | None] = None  # without a refusal transition: what a failure leads to

    def __init_subclass__(cls, **kw: Any) -> None:
        super().__init_subclass__(**kw)
        b = cls.__dict__.get("budget")
        if b is not None:
            if not isinstance(b, Budget):
                raise TypeError(f"{cls.__name__}.budget: a Budget, not {b!r}")
            b.check(f"{cls.__name__}.budget")

    # state, codec and control (C9.2; Lean dec, enc, control). The defaults suit states that are
    # values of the codec's data model and have no separate control part.
    def encode(self, x: X) -> codec.Value:
        return x

    def decode(self, v: codec.Value) -> X | NotDecoded:
        """``dec``; ``NOT_DECODED``: not a state of this program. A program whose states exclude
        ``None`` says so here, and a handler that forgets to return is then refused (P-1)."""
        return v

    def control(self, x: X) -> Ctl:
        return x

    def is_initial(self, x: X) -> bool:
        return True

    def initial(self, **params: Any) -> X:
        raise NotImplementedError(f"{type(self).__name__} defines no initial-state constructor")

    def construct(self, params: dict[str, codec.Value]) -> X:
        """The initial state for initialization parameters given as data-model values (a spawn by
        type name, worker-package.md §5): by default ``initial(**params)``. Deterministic and free
        of external effects; creating an external resource is execution, never initialization."""
        return self.initial(**params)

    def decode_input(self, body: bytes) -> Any:
        """The typed input ``In``; ``NOT_DECODED``: not an input of this program (never offered)."""
        return NOT_DECODED

    # events and their policy (C9.2)
    def admit(self, view: View, x: X, event: Event) -> bool:
        """Default: every event, if the program has a handler; none otherwise."""
        return type(self).handle is not StandardProgram.handle

    def handle(self, view: View, x: X, event: Event) -> X:
        raise NotImplementedError(f"{type(self).__name__} handles no event")

    def transition(self, view: View, x: X) -> Transition[X] | None:
        return None

    def refused(self, view: View, x: X, error: Failure) -> Transition[X] | None:
        """The refusal transition (sdk.md §6.4): a declared edge of ``R_t`` the runtime takes, on
        the same view and under the same ``(x, n)``, when a commit of this state on this view
        cannot progress by retrying (a refusal, or a defect repeated ``defect_attempts`` times).
        ``None``: none applies here (a guard), and the executor is reported stuck. ``error`` is the
        classified failure; record its ``code``, never a traceback. Checked like every transition."""
        return None

    @property
    def declares_refusal(self) -> bool:
        """The program declares a refusal transition (it overrides ``refused``)."""
        return type(self).refused is not StandardProgram.refused

    def reservations(self, x: X) -> Mapping[str, int]:
        """The effect reservations of the committed state ``x``: key -> the right that reserved
        it (sdk.md §6.5). A non-repeatable effect runs only under the right its committed
        reservation names. Default: none, so no non-repeatable effect."""
        return {}

    def handle_traced(self, view: View, x: X, event: Event) -> tuple[X, str | None]:
        """``handle``, with the name of the rule that took the event (for traces; ``None`` if
        unnamed): the one selection the commit uses, never a second one."""
        return self.handle(view, x, event), None

    def rest(self, view: View, x: X) -> bool:
        """Whether the executor may rest (an empty commit: it runs again only when its context
        changes). Never asked while ``exposed(x)``."""
        return False

    def exposed(self, x: X) -> bool:
        """Whether the executor in state ``x`` is exposed (bound to an alias, taking external
        inputs). An exposed executor never rests (K4): an input does not change its context, so a
        rested executor would not run for it. It waits by having nothing to do; the runtime then
        releases with a hint and the executor is offered again. Exposure is the deployment's, per
        executor, so the program says which of its states are exposed."""
        return False

    @property
    def takes_input(self) -> bool:
        """The program decodes external inputs (it overrides ``decode_input``)."""
        return type(self).decode_input is not StandardProgram.decode_input

    def invariant(self, x: X) -> bool:
        return True

    # ---- derived -----------------------------------------------------------------------------

    def typed_state(self, x: X) -> Payload:
        """``{⟨τ, enc(x)⟩}``, the data of an executor in state ``x``."""
        try:
            return codec.typed(self.type, self.encode(x))
        except codec.EncodingError as e:
            raise ProgramError(f"{self.type}: a state outside the data model: {e}") from None

    def state_of(self, data: Payload) -> X | NotDecoded:
        """``x`` if the data is exactly one typed state of this type that ``decode`` accepts, else
        ``NOT_DECODED``."""
        decoded = codec.decode_typed(data)
        if decoded is None or decoded[0] != self.type:
            return NOT_DECODED
        return self.decode(decoded[1])

    def written(self, x: X, checks: bool = True) -> tuple[X, Payload]:
        """The one boundary of every state the SDK writes (sdk.md §4.5): ``b = {⟨τ, enc(x)⟩}``,
        ``x̂ = dec(b)``; with checks, ``enc(x̂)`` gives ``b`` again (byte idempotence) and
        ``x̂ == x``. Returns ``(x̂, b)``: ``b`` is committed and ``x̂`` is the state every check and
        every later handler sees, the state a recovery decodes (P-7). Neither comparison proves
        ``dec(enc(x)) = x`` in ``X`` for a custom codec: that stays the author's obligation."""
        b = self.typed_state(x)
        back = self.state_of(b)
        if back is NOT_DECODED:
            raise ProgramError(f"{self.type}: decode refuses enc(x) for {x!r}")
        if checks:
            if self.typed_state(copy.deepcopy(back)) != b:
                raise ProgramError(f"{self.type}: enc(dec(enc(x))) != enc(x) for {x!r} (decoded {back!r})")
            if back != x:
                raise ProgramError(f"{self.type}: decode(encode(x)) != x for {x!r} (got {back!r})")
        return back, b

    def make_initial(self, **params: Any) -> X:
        """``initial(**params)`` as written (``x̂``), checked to be initial (and to satisfy the
        invariant)."""
        return self.initial_state(self.initial(**params))[0]

    def check_initial(self, x: X) -> None:
        self.initial_state(x)

    def initial_state(self, x: X) -> tuple[X, Payload]:
        """``written(x)``, with ``is_initial`` and ``invariant`` checked on ``x̂``."""
        x_hat, b = self.written(x)
        if not self.is_initial(copy.deepcopy(x_hat)):
            raise ProgramError(f"{self.type}: not an initial state: {x_hat!r}")
        if not self.invariant(copy.deepcopy(x_hat)):
            raise ProgramError(f"{self.type}: an initial state violates the invariant: {x_hat!r}")
        return x_hat, b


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
    rules: list[str | None] = field(default_factory=list)  # with trace=True: a rule per event, then the transition's
    encoded: list[str] | None = None  # the steps as encoded while measured (sent as they are)


def _edge(program: StandardProgram, graph: Graph | None, kind: str, x: Any, x1: Any) -> None:
    """P-2 (and P-4): an edge keeps ``control`` or follows the declared graph; with a projection,
    keeps ``π`` or follows ``R_base``. ``control`` and ``π`` get copies, like every callback."""
    x, x1 = copy.deepcopy(x), copy.deepcopy(x1)
    declared = program.handler_graph is not None or program.transition_graph is not None
    if declared:
        a, b = program.control(x), program.control(x1)
        if a != b and not (graph is not None and _related(graph, a, b)):
            raise ProgramError(f"{program.type}: a {kind} edge {a!r} -> {b!r} outside the graph")
    if program.projection is not None:
        pa, pb = program.projection.image(x), program.projection.image(x1)
        if pa != pb and not _related(program.projection.base, pa, pb):
            raise ProgramError(f"{program.type}: a {kind} edge {pa!r} -> {pb!r} outside the base relation")


def _invariant(program: StandardProgram, x: Any, checks: bool) -> None:
    if checks and not program.invariant(copy.deepcopy(x)):
        raise ProgramError(f"{program.type}: a state violates the invariant: {x!r}")


def check_spawn(init: Payload, hosted: Mapping[str, StandardProgram]) -> None:
    """C9.3 clause 4 (Lean ``WellFormed.spawns_typed``, ``TypedInitialData``): a spawn copies exactly one typed
    state; for a hosted type, one ``decode`` accepts that is initial and satisfies the invariant,
    and whose encoding gives the spawned data again (the child's first commit checks it too)."""
    decoded = codec.decode_typed(init)
    if decoded is None:
        raise ProgramError("a spawn whose payload is not exactly one typed state")
    child = hosted.get(decoded[0])
    if child is None:
        return  # not hosted here: initiality is the author's obligation (sdk.md §4.4)
    x = child.decode(decoded[1])
    if x is NOT_DECODED:
        raise ProgramError(f"a spawn of {decoded[0]} whose state does not decode")
    if child.initial_state(x)[1] != init:
        raise ProgramError(f"a spawn of {decoded[0]} whose state does not encode back to its data")


def translate(
    program: StandardProgram,
    view: View,
    x: int,
    n: int,
    inputs: Sequence[tuple[int, bytes]] = (),
    *,
    hosted: Mapping[str, StandardProgram] | None = None,
    checks: bool = True,
    trace: bool = False,
    meter: Meter | None = None,
) -> Commit:
    """One commit of ``B_τ[P]`` on the right's view ``Λ0`` under ``(x, n)``; ``inputs`` are the
    pending external inputs ``(id, body)``, oldest first (sdk.md §4.3).

    With a ``meter`` carrying a budget (sdk.md §6.3) the construction is bounded as it goes: a
    committed state already over the commit's ``bytes`` is refused before it is decoded; intake
    ends, as the schedule may, once it has used half of any per-commit bound (the rest stays in
    the channels for the next commit); and the first step over a bound raises ``BudgetExceeded``,
    before the commit is built."""
    hosted = {program.type: program, **(hosted or {})}
    if meter is not None and meter.budget is not None:
        _state_fits(view, meter.budget)
    x0 = program.state_of(view.data)
    if x0 is NOT_DECODED:
        raise ProgramError(f"the data is not one typed state of {program.type}")
    if checks and program.typed_state(copy.deepcopy(x0)) != view.data:  # byte idempotence of the committed state
        raise ProgramError(f"{program.type}: enc(dec(b)) != b for the committed state {x0!r}")
    _invariant(program, x0, checks)
    schedule = program.schedule

    # 1. Rest, when the schedule prefers it.
    if not program.exposed(copy.deepcopy(x0)) and program.rest(view, copy.deepcopy(x0)) \
            and schedule.prefer_rest(view, copy.deepcopy(x0)):
        return Commit("rest", states=[x0])

    # 2. Intake: admit and handle see the same pre-event view Λ_{i−1}.
    ex = Execution(view, x, n, meter)
    external = []
    for id, body in inputs:
        value = program.decode_input(body)
        if value is not NOT_DECODED:  # an input that does not decode is never offered
            external.append(ExternalEvent(id, value))
    states, events, taken, rules = [x0], [], [], []
    declined: set[Event] = set()
    xi, bi = x0, view.data  # x_i and the bytes written for it: b_0 is the committed data
    while True:
        if meter is not None and not meter.room(0.5):
            break  # the budget's intake share is used: the schedule ends intake (C9.3, any order)
        remaining = [e for e in external if e.input_id not in taken]
        # Each callback gets copies of the state and of the events, as of x_i (sdk.md §4.5).
        event = schedule.next_event(ex.view, copy.deepcopy(xi), copy.deepcopy(remaining),
                                    frozenset(copy.deepcopy(list(declined))))
        if event is None:
            break
        before = ex.view
        if isinstance(event, ChannelEvent):
            if event.ep not in before.endpoints or not event.value or not event.value <= before.endpoints[event.ep]:
                raise ProgramError(f"the schedule offered {event!r}, which has not arrived")
        else:
            # Identified by its id; the value is the pending input's own decoded value.
            pending = next((e for e in remaining if e.input_id == getattr(event, "input_id", None)), None)
            if pending is None:
                raise ProgramError(f"the schedule offered {event!r}, not a pending input left")
            event = pending
        if event in declined:
            raise ProgramError(f"the schedule offered a declined event again: {event!r}")
        if not program.admit(before, copy.deepcopy(xi), copy.deepcopy(event)):
            declined.add(event)  # deferred admission: the occurrence stays in h(p) (P-3)
            continue
        handled, rule = program.handle_traced(before, copy.deepcopy(xi), copy.deepcopy(event))
        if trace:
            rules.append(rule)
        x1, b1 = program.written(handled, checks)
        if checks:
            _edge(program, program.handler_graph, "handler", xi, x1)
        _invariant(program, x1, checks)
        try:
            if isinstance(event, ChannelEvent):
                ex.read(event.ep, event.value)
            else:
                taken.append(event.input_id)
            ex.comp(b1)
        except IllegalStep as e:
            raise ProgramError(f"intake: {e}") from None
        xi, bi = x1, b1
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
            ex.undo(start, before_fragment)
            t, term_dropped = None, True
    if t is not None:
        try:  # x', once the fragment's names are known
            x_t = t.state.function(ex) if isinstance(t.state, StateAfter) else t.state
        except IllegalStep as e:
            raise ProgramError(f"transition state: {e}") from None
        b_t = None
        if ex.view is not None:  # written by the final comp: it passes the boundary (P-1)
            x_t, b_t = program.written(x_t, checks)
        fragment = ex.steps[start:]
        for step in fragment:
            if isinstance(step, Read):  # Lean WellFormed.no_read: reads are intake only
                raise ProgramError("a read in a transition fragment")
            if isinstance(step, Spawn):
                check_spawn(step.init, hosted)
        if checks:
            _edge(program, program.transition_graph, "transition", xi, x_t)
        _invariant(program, x_t, checks)
        states.append(x_t)
        if trace:
            rules.append(t.rule)

    # 4. The final state: x' when a transition is taken (even a falsy one or None), else x_k.
    if ex.view is not None:  # unless the fragment ended with term (Lean FinalFragment)
        ex.comp(b_t if t is not None else bi)  # the checked bytes, never a re-encoding

    # 5. A step needs a handler step or a transition; otherwise the rest, or nothing.
    if events or t is not None:
        return Commit("step", ex.steps, taken, states, events, rules, meter.encoded if meter is not None else None)
    # Never a rest instead of a dropped ``term``: a rest could leave the executor dormant for good.
    if not term_dropped and not program.exposed(copy.deepcopy(x0)) and program.rest(view, copy.deepcopy(x0)):
        return Commit("rest", states=[x0])
    return Commit("none", states=[x0])


def _state_fits(view: View, budget: Budget) -> None:
    """The committed state alone would be over the commit's ``bytes`` once written again (its
    messages, base64 in JSON): refused before decoding it, since no commit of it could be sent."""
    bound = budget.bytes
    if isinstance(bound, int):
        size = sum((len(m) + 2) // 3 * 4 for m, _ in view.data.items())
        if size > bound:
            raise BudgetExceeded("bytes", size, bound)


def translate_refusal(
    program: StandardProgram,
    view: View,
    x: int,
    n: int,
    error: Failure,
    *,
    hosted: Mapping[str, StandardProgram] | None = None,
    checks: bool = True,
    meter: Meter | None = None,
) -> Commit | None:
    """The refusal commit (sdk.md §6.4) on the view ``Λ0`` under ``(x, n)``: no intake and one
    transition, ``program.refused(Λ0, x0, error)``, checked like every transition (structure,
    legality, graph, invariant, budget). ``None`` when no refusal transition applies."""
    hosted = {program.type: program, **(hosted or {})}
    x0 = program.state_of(view.data)
    if x0 is NOT_DECODED:
        return None
    t = program.refused(view, copy.deepcopy(x0), error)
    if t is None:
        return None
    ex = Execution(view, x, n, meter)
    try:
        t.fragment(ex)
    except IllegalStep as e:
        raise ProgramError(f"refusal fragment: {e}") from None
    try:
        x_t = t.state.function(ex) if isinstance(t.state, StateAfter) else t.state
    except IllegalStep as e:
        raise ProgramError(f"refusal state: {e}") from None
    b_t = None
    if ex.view is not None:
        x_t, b_t = program.written(x_t, checks)
    for step in ex.steps:
        if isinstance(step, Read):
            raise ProgramError("a read in a refusal fragment")
        if isinstance(step, Spawn):
            check_spawn(step.init, hosted)
    if checks:
        _edge(program, program.transition_graph, "refusal", x0, x_t)
    _invariant(program, x_t, checks)
    if ex.view is not None:
        ex.comp(b_t)
    return Commit("step", ex.steps, [], [x0, x_t], [], [t.rule], meter.encoded if meter is not None else None)


def run_standard(program: StandardProgram, act: Activation, hosted: Mapping[str, StandardProgram] | None = None,
                 *, checks: bool = True) -> bool:
    """A Level 2 activation (sdk.md §4.3, §6): translated commits while each is a step; a rest
    ends it; when a commit would be neither, it returns and the runtime releases. It also returns
    when the Worker is stopping, and **yields** (returns with ``act.yielded`` set) when the
    activation's budget is used up, always before building a commit, never after (sdk.md §6.3).
    True when it returns having committed nothing: the runtime then releases with a hint, so an
    executor that waits does not come straight back.

    An exposed executor never rests (K4, ``StandardProgram.exposed``); a rest while a pending input
    decodes is refused as well: the input would wait on an executor that no longer runs."""
    idle = True
    budget = getattr(act, "budget", None)
    while not act.ended and not act.stopping:
        if getattr(act, "should_yield", False):
            act.yielded = True
            return False
        inputs = [(i.id, i.body) for i in act.inputs()] if program.takes_input else []
        meter = Meter(budget)
        commit = translate(program, act.view, act.right.x, act.right.n, inputs, hosted=hosted, checks=checks,
                           meter=meter)
        if commit.kind == "none":
            return idle
        if commit.kind == "rest":
            if any(program.decode_input(body) is not NOT_DECODED for _, body in inputs):
                raise ProgramError(f"{program.type}: a rest with a pending input left (K4)")
            act.rest()
            return False
        act.commit(commit.steps, commit.inputs, encoded=commit.encoded)
        idle = False
    return False
