"""Construction (sdk.md §7.5): keyed machines, fragments with write scopes, derived control, the
rule trace and ``describe``. Each compiles into the same C9 program: these tests check what the
declarations add — refusals of undeclared moves — and that a legal program runs as before."""

from __future__ import annotations

import pytest

from entelia import ABSENT, OWN, Fragment, Keyed, Message, Program, State, derived, handle, transition
from entelia.errors import ProgramError
from entelia.program import translate
from entelia.wire import Endpoint, Init, Payload, View

A, B = Endpoint(Init(0), "+"), Endpoint(Init(1), "+")


class Ask(Message, tag="ask"):
    job: str


class Cancel(Message, tag="cancel"):
    pass


class JobsState(State):
    jobs: dict = {}  # id → {"st": accepted | done | cancelled}
    answered: list[str] = []
    log: list[str] = []


class Answering(Fragment):
    """Answers every accepted job in one commit (a rule moving several entries)."""

    writes = ("jobs", "answered")

    @transition(when=lambda g: any(j["st"] == "accepted" for j in g.state.jobs.values()),
                moves={"jobs": [("accepted", "done")]})
    def answer_all(self, tx):
        for k, j in tx.state.jobs.items():
            if j["st"] == "accepted":
                j["st"] = "done"
                tx.state.answered.append(k)


class Jobs(Program[JobsState]):
    type = "t.jobs"
    keyed = (Keyed("jobs", status="st"),)
    fragments = (Answering,)

    @handle(Ask, when=lambda c, m: m.job not in c.state.jobs, moves={"jobs": [(ABSENT, "accepted")]})
    def ask(self, c, m):
        c.state.jobs[m.job] = {"st": "accepted"}  # admission reserves: a second Ask for it is not admitted

    @handle(Cancel, moves={"jobs": [("accepted", "cancelled"), ("done", "cancelled")]})
    def cancel(self, c, m):
        for j in c.state.jobs.values():
            j["st"] = "cancelled"


def run(p, s, **chans):
    return translate(p, View(p.typed_state(s), {A: chans.get("a", Payload([])), B: chans.get("b", Payload([]))}),
                     x=5, n=1, trace=True)


def test_keyed_entries_are_admitted_reserved_and_moved_together():
    p = Jobs()
    c = run(p, JobsState(), a=Ask("j1").payload(), b=Ask("j2").payload())
    s = c.states[-1]
    assert {k: v["st"] for k, v in s.jobs.items()} == {"j1": "done", "j2": "done"}
    assert sorted(s.answered) == ["j1", "j2"]
    assert c.rules == ["ask", "ask", "Answering.answer_all"]
    c = run(p, s, a=Ask("j1").payload())  # already recorded: not admitted, the occurrence stays (P-3)
    assert c.kind != "step" or not c.events


def test_a_move_the_rule_does_not_declare_is_refused():
    class Bad(Jobs):
        type = "t.bad"

        @handle(Ask, moves={"jobs": [(ABSENT, "accepted")]})
        def ask(self, c, m):
            c.state.jobs[m.job] = {"st": "done"}  # skips accepted

    with pytest.raises(ProgramError, match=r"jobs\['j1'\] ABSENT -> 'done'"):
        run(Bad(), JobsState(), a=Ask("j1").payload())

    class Silent(Jobs):
        type = "t.silent"

        @handle(Cancel)  # declares no moves, but removes an entry
        def cancel(self, c, m):
            c.state.jobs.clear()

    with pytest.raises(ProgramError, match="'accepted' -> ABSENT"):
        run(Silent(), JobsState(jobs={"j1": {"st": "accepted"}}), a=Cancel().payload())


def test_a_fragment_writes_only_its_fields():
    class Leaky(Fragment):
        writes = ("answered",)

        @transition(when=lambda g: not g.state.log)
        def note(self, tx):
            tx.state.log.append("x")

    class P(Program[JobsState]):
        type = "t.leaky"
        fragments = (Leaky,)

    with pytest.raises(ProgramError, match=r"changes \['log'\], outside its fragment's writes"):
        run(P(), JobsState())


def test_fragments_are_listed_not_inherited_and_their_needs_checked():
    with pytest.raises(TypeError, match="listed in 'fragments', not inherited"):
        class Inherits(Program[JobsState], Answering):
            type = "t.inherits"

    class Needs(Fragment):
        needs = ("on_done",)

    with pytest.raises(TypeError, match=r"needs \['on_done'\]"):
        class Missing(Program[JobsState]):
            type = "t.missing"
            fragments = (Needs,)

    class Twice(Fragment):
        writes = ("jobs", "answered")

        @transition()
        def answer_all(self, tx):
            pass

    with pytest.raises(TypeError, match="defined twice"):
        class Dup(Program[JobsState]):
            type = "t.dup"
            fragments = (Answering, Twice)


def test_rule_order_is_the_program_then_its_fragments_in_list_order():
    class First(Fragment):
        writes = ("log",)

        @transition(when=lambda g: not g.state.log)
        def first(self, tx):
            tx.state.log.append("first")

    class Second(Fragment):
        writes = ("log",)

        @transition(when=lambda g: not g.state.log)
        def second(self, tx):
            tx.state.log.append("second")

    class P1(Program[JobsState]):
        type = "t.p1"
        fragments = (First, Second)

    class P2(Program[JobsState]):
        type = "t.p2"
        fragments = (Second, First)

    assert run(P1(), JobsState()).states[-1].log == ["first"]
    assert run(P2(), JobsState()).states[-1].log == ["second"]
    assert [r["rule"] for r in P1.describe()["rules"]] == ["First.first", "Second.second"]


class Light(State):
    on: bool = False
    level: int = 0


def brightness(s: Light) -> str:
    return "dark" if not s.on else "dim" if s.level < 5 else "bright"


class Lamp(Program[Light]):
    type = "t.lamp"
    control = derived(brightness)

    @transition(source="dark", target={"dim", "bright"}, when=lambda g: not g.state.on)
    def switch_on(self, tx):
        tx.state.on, tx.state.level = True, 3

    @transition(source="dim", target="dim", when=lambda g: g.state.level < 4)
    def brighten(self, tx):
        tx.state.level += 10  # projects to "bright": refused, the SDK never sets a projection


def test_a_derived_control_is_checked_never_set():
    s = run(Lamp(), Light()).states[-1]
    assert brightness(s) == "dim"
    with pytest.raises(ProgramError, match="reaches 'bright', not a target in \\['dim'\\]"):
        run(Lamp(), s)
    assert Lamp.describe()["control"] == {"derived": "brightness"}


def test_describe_shows_the_construction():
    d = Jobs.describe()
    assert d["keyed"]["jobs"]["edges"] == sorted([("ABSENT", "'accepted'"), ("'accepted'", "'cancelled'"),
                                                  ("'accepted'", "'done'"), ("'done'", "'cancelled'")])
    assert d["fragments"] == [{"fragment": "Answering", "writes": ["jobs", "answered"], "needs": []}]
    assert [r["rule"] for r in d["rules"]] == ["ask", "cancel", "Answering.answer_all"]


# ---- found by review of 519c05d ----------------------------------------------------------------


class PhaseState(State):
    phase: str = "idle"
    log: list[str] = []
    items: list[dict] = []


def test_the_applied_control_target_is_inside_the_write_scope():
    """The SDK sets a field control's single target before the scope check: a fragment that does not
    write ``phase`` cannot move it by declaring a target."""
    class Mover(Fragment):
        writes = ("log",)

        @transition(source="idle", target="busy")
        def go(self, tx):
            tx.state.log.append("go")

    class P(Program[PhaseState]):
        type = "t.mover"
        control = "phase"
        fragments = (Mover,)

    with pytest.raises(ProgramError, match=r"changes \['phase'\], outside"):
        run(P(), PhaseState())


def test_keyed_entries_have_unique_keys_and_a_status():
    class P(Program[PhaseState]):
        type = "t.items"
        keyed = (Keyed("items", status="st", key=lambda e: e["id"]),)

        @transition(when=lambda g: not g.state.log)
        def touch(self, tx):
            tx.state.log.append("x")

    with pytest.raises(ProgramError, match="two entries with the key 'a'"):
        run(P(), PhaseState(items=[{"id": "a", "st": "x"}, {"id": "a", "st": "y"}]))
    with pytest.raises(ProgramError, match="has no status 'st'"):
        run(P(), PhaseState(items=[{"id": "a"}]))


def test_the_trace_records_the_selection_made_once():
    calls = []

    class P(Program[JobsState]):
        type = "t.count"

        @handle(Ask, when=lambda c, m: calls.append(m.job) or True)
        def ask(self, c, m):
            c.state.log.append(m.job)

    for trace in (False, True):
        calls.clear()
        p = P()
        c = translate(p, View(p.typed_state(JobsState()), {A: Ask("j").payload()}), x=5, n=1, trace=trace)
        assert c.states[-1].log == ["j"]
        counted = len(calls)
        if not trace:
            untraced = counted
    assert counted == untraced and c.rules == ["ask"]


def test_own_places_the_programs_rules_in_the_order():
    class Before(Fragment):
        writes = ("log",)

        @transition(when=lambda g: not g.state.log)
        def before(self, tx):
            tx.state.log.append("fragment")

    class P(Program[JobsState]):
        type = "t.own"
        fragments = (Before, OWN)

        @transition(when=lambda g: not g.state.log)
        def mine(self, tx):
            tx.state.log.append("own")

    assert run(P(), JobsState()).states[-1].log == ["fragment"]
    assert [r["rule"] for r in P.describe()["rules"]] == ["Before.before", "mine"]


def test_an_invariant_sees_only_the_fields_it_declares():
    from entelia import invariant

    class S(State):
        a: int = 0
        b: int = 0

    class Good(Program[S]):
        type = "test.reads_good"
        State = S

        @invariant(reads=("a",))
        def small(self, s: S) -> bool:
            return s.a < 10

    class Bad(Program[S]):
        type = "test.reads_bad"
        State = S

        @invariant(reads=("a",))
        def sneaky(self, s: S) -> bool:
            return s.b == 0

    assert Good().invariant(S(a=1, b=5)) and not Good().invariant(S(a=11))
    assert Good.invariant_reads("small") == ("a",)
    with pytest.raises(ProgramError, match="reads 'b'"):
        Bad().invariant(S())


def test_defaulted_fields_stay_out_of_the_encoding_and_round_trip():
    from entelia.program import NOT_DECODED

    class S(State):
        omit_defaults = ("book",)
        a: int = 0
        book: list = []

    assert S().to_value() == {"a": 0}
    assert S(book=[1]).to_value() == {"a": 0, "book": [1]}
    assert S.from_value({"a": 2}) == S(a=2) and S.from_value({"a": 2, "book": [1]}) == S(a=2, book=[1])
    assert S.from_value({"a": 2, "book": []}) is NOT_DECODED  # its default present: not canonical
    assert S.from_value({"book": [1]}) is NOT_DECODED  # a field without omission is still required
