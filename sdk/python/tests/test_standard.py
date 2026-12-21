"""``StandardExecutor`` and the raw level (docs/plans/sdk-interface.md): dispatch, endings, the empty commit,
termination and recovery, in one process. The numbers T-01 … are those of the review of revision 7."""

from __future__ import annotations

import enum
import subprocess
import sys
import types

import pytest

from entelia import raw
from entelia.budget import Budget
from entelia.errors import BudgetExceeded, ProgramError, RetryLater, TooLarge, Transient
from entelia.standard import (IllegalTermination, Message, StandardExecutor, State, handle, on_input, on_refusal, state)
from entelia.testing.system import Crash, System, crash_everywhere, same_view_again
from entelia.wire import Comp, Read, Term, Write


class Phase(enum.Enum):
    IDLE = "idle"
    RUN = "run"
    END = "end"


class Go(Message, tag="go"):
    n: int = 1


class Later(Message, tag="later"):
    n: int = 1


class Told(Message, tag="told"):
    n: int


class S(State):
    phase: Phase = Phase.IDLE
    left: int = 0
    got: list[int] = []
    to: raw.Endpoint | None = None


def make(bases, body):
    return types.new_class("C", bases, exec_body=lambda ns: ns.update(body))


def pair(program, st=None):
    s = System([program])
    mine, theirs = s.channel()
    s.add("x", program, st or S(to=mine), [mine])
    return s, s.outside("o", [theirs]), theirs


def kinds(steps):
    return [type(x).__name__ for x in steps]


# ---- dispatch -----------------------------------------------------------------------------------------


class Job(StandardExecutor[S]):
    type = "job"
    control_field = "phase"

    @handle(Go)
    def go(self, ctx, m):
        if ctx.control is not Phase.IDLE:
            return ctx.defer()
        ctx.state.left = m.n
        ctx.enter(Phase.RUN)

    @state(Phase.RUN)
    def work(self, ctx):
        while ctx.state.left:
            ctx.state.left -= 1
            ctx.send(ctx.state.to, Told(ctx.state.left))
            ctx.commit()
        ctx.enter(Phase.IDLE)


def test_a_request_is_served_and_the_next_one_waits_for_it():
    s, o, e = pair(Job)
    o.send(e, Go(2))
    o.send(e, Go(3))
    s.run()
    assert sorted(m.n for m in o.read(Told)) == [0, 0, 1, 1, 2]
    assert s.state("x").phase is Phase.IDLE and not same_view_again(s)


def test_each_commit_is_handlers_then_one_transition_then_the_state():
    s, o, e = pair(Job)
    o.send(e, Go(1))
    s.run()
    got = [kinds(steps) for _, _, steps in s.journal]
    assert got == [["Read", "Comp", "Comp"], ["Comp", "Write", "Comp"], ["Comp"], []]  # H · F, then T · F


def test_it_recovers_at_every_commit():
    def build():
        s, o, e = pair(Job)
        o.send(e, Go(3))
        s.o = o
        return s

    def holds(s):
        assert sorted(m.n for m in s.sent(Told)) == [0, 1, 2]  # each once
        assert s.state("x") == S(Phase.IDLE, 0, [], s.state("x").to)

    assert crash_everywhere(build, System.run, holds) == 6


def test_messages_without_a_handler_are_kept_and_the_default_handler_can_see_them():
    seen = []

    class Keeps(StandardExecutor[S]):
        type = "keeps"

    class Sees(Keeps):
        type = "sees"

        @handle()
        def other(self, ctx, m):
            seen.append((m.tag(), m.decode(Told)))

    for program, left in ((Keeps, 3), (Sees, 0)):
        s, o, e = pair(program)
        for m in (Told(4), b"\xff", {"type": "told", "n": "no number"}):
            o.send(e, m)
        s.run()
        assert len(s.context("x").endpoints[e.dual]) == left
    assert sorted(seen, key=str) == sorted([("told", Told(4)), (None, None), ("told", None)], key=str)


def test_a_typed_handler_that_defers_is_final():
    class P(StandardExecutor[S]):
        type = "p"

        @handle(Go)
        def go(self, ctx, m):
            ctx.defer()

        @handle()
        def other(self, ctx, m):
            raise AssertionError("not asked")

    s, o, e = pair(P)
    o.send(e, Go())
    s.run()
    assert len(s.context("x").endpoints[e.dual]) == 1


# ---- shared handlers -------------------------------------------------------------------------------------


class A:
    @handle(Go)
    def go(self, ctx, m):
        ctx.state.got.append(m.n)


class B:
    @handle(Go)
    def other_go(self, ctx, m):
        pass


def test_shared_handlers_are_inherited_overridden_and_never_ambiguous():
    class Both(StandardExecutor[S], A, B):
        type = "both"

        @handle(Go)
        def mine(self, ctx, m):
            self.go(ctx, m)
            ctx.state.left = 7

    s, o, e = pair(Both)
    o.send(e, Go(5))
    s.run()
    assert (s.state("x").got, s.state("x").left) == ([5], 7)
    with pytest.raises(TypeError, match="more than one handle entry point for Go"):
        make((StandardExecutor[S], A, B), {"type": "c"})
    with pytest.raises(TypeError, match="hides the entry point"):
        make((StandardExecutor[S], A), {"type": "c", "go": lambda self, ctx, m: None})

    class A2:
        @handle(Later)
        def go(self, ctx, m):
            pass

    with pytest.raises(TypeError, match="both have an entry point named 'go'"):
        make((StandardExecutor[S], A, A2), {"type": "c"})

    class Go2(Message, tag="go"):
        n: int = 1

    with pytest.raises(TypeError, match="same tag"):
        make((StandardExecutor[S], A), {"type": "c", "g2": handle(Go2)(lambda self, ctx, m: None)})


# ---- the state -------------------------------------------------------------------------------------------


@pytest.mark.parametrize("name", ["_run", "execute", "initial"])
def test_an_entry_point_cannot_replace_a_method_of_the_sdk(name):
    with pytest.raises(TypeError, match="uses this name itself"):
        make((StandardExecutor[S],), {"type": "p", name: state(lambda self, ctx: None)})


def test_a_field_that_is_not_declared_is_an_error_and_so_is_assigning_the_control_state():
    with pytest.raises(AttributeError, match="no field 'stoping'"):
        S().stoping = True

    class P(Job):
        type = "p2"

        @state(Phase.IDLE)
        def idle(self, ctx):
            ctx.state.phase = Phase.RUN

    s, *_ = pair(P)
    with pytest.raises(AttributeError, match="ctx.enter"):
        s.run()


def test_endpoints_as_keys():
    class T(State):
        d: dict[raw.Endpoint, int] = {}

    a, b = raw.Endpoint(raw.Init(3), "-"), raw.Endpoint(raw.Alloc(1, 0, 2), "+")
    t = T({b: 1, a: 2})
    assert t.to_value() == {"d": {'{"chan":{"init":3},"sign":"-"}': 2, '{"chan":{"alloc":[1,0,2]},"sign":"+"}': 1}}
    assert T.from_value(t.to_value()) == t and list(T.from_value(t.to_value()).d) == [a, b]
    assert not isinstance(T.from_value({"d": {'{"sign":"-","chan":{"init":3}}': 2}}), T)


def test_a_commit_with_nothing_to_commit_is_no_commit():
    """``ctx.commit()`` makes neither a no-op commit nor the empty one, and asks the Engine nothing."""
    def nothing(self, ctx):
        for _ in range(5):
            ctx.commit()

    s, *_ = pair(program(nothing))
    s.run()
    assert [steps for _, _, steps in s.journal] == [[]]  # only the empty commit of the plain return


def test_int_keys_and_sets_have_one_encoding():
    class T(State):
        d: dict[int, Told] = {}
        s: set[str] = set()

    t = T({10: Told(1), 2: Told(2)}, {"b", "a"})
    assert t.to_value() == {"d": {"10": {"n": 1, "type": "told"}, "2": {"n": 2, "type": "told"}}, "s": ["a", "b"]}
    assert T.from_value(t.to_value()) == t
    for bad in ({"d": {"02": {"n": 1, "type": "told"}}, "s": []}, {"d": {}, "s": ["b", "a"]}, {"d": {}, "s": ["a", "a"]}):
        assert not isinstance(T.from_value(bad), T)


# ---- endings ----------------------------------------------------------------------------------------------


def program(fn, **more):
    return make((StandardExecutor[S],), {"type": "p", "control_field": "phase", "work": state(Phase.IDLE)(fn), **more})


def test_t04_enter_is_the_same_whatever_the_present_control_state():
    def again(self, ctx):
        if ctx.state.left < 3:
            ctx.state.left += 1
            ctx.enter(Phase.IDLE)

    s, *_ = pair(program(again))
    s.run()
    rights = [r for _, r, _ in s.journal]
    assert s.state("x").left == 3 and len(set(rights)) == 4  # each enter ended an activation


def test_ctx_is_closed_by_an_ending_and_a_return_value_is_an_error():
    def after(self, ctx):
        ctx.enter(Phase.RUN)
        ctx.state.left = 1

    def value(self, ctx):
        return 1

    with pytest.raises(ProgramError, match=r"used after ctx.enter\(\)"):
        pair(program(after))[0].run()
    with pytest.raises(ProgramError, match="returned a value"):
        pair(program(value))[0].run()


def test_entering_the_present_control_state_with_nothing_done_rests():
    """As returning does: no change is no reason to run again at once, for ever."""
    runs = []

    def same(self, ctx):
        runs.append(1)
        ctx.enter(Phase.IDLE)

    s, *_ = pair(program(same))
    s.run()
    assert len(runs) == 1 and len(s.journal) == 1


@pytest.mark.parametrize("ending", ["enter", "terminate"])
def test_the_state_is_final_once_the_function_ended_it(ending):
    """The object is still in the program's hands; a change after the ending is refused, not committed."""
    def late(self, ctx):
        s = ctx.state
        ctx.enter(Phase.RUN) if ending == "enter" else ctx.terminate()
        s.left = 9

    s = System([P := program(late)])
    s.add("x", P, S(), [])
    with pytest.raises(ProgramError, match=rf"the state was changed after ctx.{ending}\(\)"):
        s.run()
    assert s.state("x").left == 0


def test_ctx_and_state_do_not_outlive_their_function():
    """A context kept from a handler or an earlier activation is over; a state kept from one is nobody's."""
    kept = []

    class P(StandardExecutor[S]):
        type = "p"

        @handle(Go)
        def go(self, ctx, m):
            kept.append((ctx, ctx.state))

        @state
        def work(self, ctx):
            for old, _ in kept:
                with pytest.raises(ProgramError, match="used after its function returned"):
                    old.state  # noqa: B018
            if kept and ctx.state.left < 2:
                kept[0][1].left = 50 if ctx.state.left == 1 else 0     # in the second activation it is an old object
                ctx.state.left += 1

    s, u, e, *_ = pair(P)
    u.send(e, Go())
    s.run()
    assert s.state("x").left == 2


def test_t01_read_close_terminate_is_one_first_commit():
    class P(StandardExecutor[S]):
        type = "p"

        @handle(Go)
        def go(self, ctx, m):
            ctx.state.left = 1

        @state
        def work(self, ctx):
            if ctx.state.left:
                ctx.close(ctx.state.to)
                ctx.terminate()

    s = System([P])
    a, b = s.channel()
    s.incoming[b] = Go().payload()
    s.add("x", P, S(to=a), [a, b])
    s.run()
    assert "x" not in s.executors and [kinds(x) for _, _, x in s.journal] == [["Read", "Comp", "Close", "Term"]]


def test_t02_t03_an_illegal_termination_is_refused_and_not_put_off():
    def open_view(self, ctx):
        ctx.transfer(ctx.state.to, via=ctx.state.to)
        ctx.terminate()

    def second(self, ctx):
        ctx.state.left = 1
        ctx.commit()
        ctx.terminate()

    s, *_ = pair(program(open_view))
    with pytest.raises(IllegalTermination, match="term_view_not_closed"):
        s.run()
    assert s.journal == [] and "x" in s.executors
    s = System([P := program(second)])
    s.add("x", P, S())
    with pytest.raises(IllegalTermination, match="term_not_first_commit"):
        s.run()
    assert len(s.journal) == 1


# ---- the empty commit ---------------------------------------------------------------------------------------


def test_a_deferred_message_the_function_made_acceptable_is_offered_again():
    class P(StandardExecutor[S]):
        type = "p"

        @handle(Later)
        def later(self, ctx, m):
            if not ctx.state.left:
                return ctx.defer()
            ctx.state.got.append(m.n)

        @state
        def work(self, ctx):
            ctx.state.left = 1

    s, o, e = pair(P)
    o.send(e, Later(9))
    s.run()
    assert s.state("x").got == [9]


def test_t11_a_message_that_arrives_before_the_empty_commit_is_not_lost():
    s, o, e = pair(Job)
    s.before_commit = lambda name, steps: o.send(e, Go(1))  # during the activation that finds nothing to do
    s.run()
    assert s.journal[0][2] == [] and [m.n for m in o.read(Told)] == [0]


def test_a_broken_return_is_found():
    outside = [False]

    def polls(self, ctx):
        if outside[0] and not ctx.state.left:
            ctx.state.left = 1

    s, *_ = pair(program(polls))
    s.run()
    outside[0] = True
    assert same_view_again(s) == ["x"]


def test_retry_later_never_makes_the_empty_commit():
    tries = []

    def polls(self, ctx):
        if ctx.state.left:
            return
        tries.append(1)
        if len(tries) < 4:
            raise RetryLater(50)
        ctx.state.left = 1

    s, *_ = pair(program(polls))
    s.run()
    assert s.state("x").left == 1 and len(tries) == 4


def test_external_input_is_taken_and_the_executor_stays_executable():
    class P(StandardExecutor[S]):
        type = "p"

        @on_input(Go)
        def given(self, ctx, m):
            ctx.state.got.append(m.n)

    s, *_ = pair(P)
    s.run()
    s.input("x", next(iter(dict(Go(3).payload().items()))))
    s.run()
    assert s.state("x").got == [3] and not s.inputs["x"] and all(steps for _, _, steps in s.journal)


def test_an_exposed_executor_that_rests_is_offered_a_message_at_once():
    class P(StandardExecutor[S]):
        type = "p"

        @handle(Go)
        def go(self, ctx, m):
            ctx.state.left = m.n

        @on_input(Go)
        def given(self, ctx, m):
            pass

    s, o, e = pair(P)
    s.run()
    o.send(e, Go(3))
    s.run()
    assert s.state("x").left == 3


# ---- budgets and refusals --------------------------------------------------------------------------------------


@pytest.mark.parametrize("deferred", [0, 40])
def test_t05_messages_left_unread_keep_nothing_else_from_being_read(deferred):
    class P(StandardExecutor[S]):
        type = "p"
        budget = Budget(steps=20)

        @handle(Later)
        def later(self, ctx, m):
            ctx.defer()

        @handle(Go)
        def go(self, ctx, m):
            ctx.state.got.append(m.n)

    s, o, e = pair(P)
    for i in range(deferred):
        o.send(e, Later(i))
    for i in range(30):
        o.send(e, Go(i))
    s.run()
    assert sorted(s.state("x").got) == list(range(30)) and max(len(x) for _, _, x in s.journal) <= 20
    assert len(s.context("x").endpoints[e.dual]) == deferred and s.journal[-1][2] == []


def test_t06_defer_and_an_exception_leave_nothing():
    class P(StandardExecutor[S]):
        type = "p"

        @handle(Go)
        def go(self, ctx, m):
            ctx.state.got.append(m.n)
            if m.n == 1:
                return ctx.defer()
            raise ValueError("no")

    s, o, e = pair(P)
    o.send(e, Go(1))
    s.run()
    assert s.state("x").got == [] and len(s.context("x").endpoints[e.dual]) == 1
    o.send(e, Go(2))
    with pytest.raises(ValueError):
        s.run()
    assert s.state("x").got == [] and len(s.context("x").endpoints[e.dual]) == 2


def test_a_commit_that_is_too_large_goes_to_on_refusal():
    def big(self, ctx):
        if ctx.state.left == 0:
            for i in range(50):
                ctx.send(ctx.state.to, Told(i))

    def refused(self, ctx, error):
        ctx.state.left = -1

    s, o, _ = pair(program(big, budget=Budget(steps=20), refused=on_refusal(refused)))
    s.run()
    assert s.state("x").left == -1 and not o.read(Told)


def test_recovery_from_a_refusal_keeps_what_was_committed_and_drops_the_rest():
    """Everything committed earlier in the activation is there; of what came since nothing is: not the
    state, the sends, the new channel, the close, the spawn, nor what was read."""
    seen = []

    class P(StandardExecutor[S]):
        type = "p"
        budget = Budget(steps=20)

        @handle(Go)
        def go(self, ctx, m):
            ctx.state.got.append(m.n)

        @handle(Later)
        def later(self, ctx, m):
            if ctx.state.left == 0:
                return ctx.defer()
            ctx.state.got.append(100 + m.n)

        @state
        def work(self, ctx):
            if ctx.state.left:
                return
            ctx.state.left = 1
            ctx.send(ctx.state.to, Told(1))
            ctx.commit()                        # handled Go(1), and this: kept
            ctx.state.left = 2
            ctx.send(ctx.state.to, Told(2))
            ctx.duplicate(ctx.state.to)
            ctx.spawn(P, S())
            for i in range(50):
                ctx.send(ctx.state.to, Told(i))

        @on_refusal
        def refused(self, ctx, error):
            seen.append((ctx.state.left, list(ctx.state.got), len(ctx.view.endpoints), ctx.view.unread(ctx.state.to)))
            ctx.state.left = -1

    s, o, e = pair(P)
    o.send(e, Go(1))
    o.send(e, Later(5))
    s.run()
    assert seen == [(1, [1], 1, 1)]
    assert [m.n for m in o.read(Told)] == [1] and len(s.executors) == 2 and len(s.context("x").endpoints) == 1
    assert s.state("x").got == [1, 105] and s.state("x").left == -1, "the deferred message was still unread"
    rights = [(n, len(steps)) for n, _, steps in s.journal if n == "x"]
    assert len(rights) >= 3


@pytest.mark.parametrize("error", [BudgetExceeded("bytes", 2, 1), TooLarge("from another service"), ValueError("no"), Transient("later")])
@pytest.mark.parametrize("where", ["handler", "state function", "after a refused send"])
def test_on_refusal_is_for_this_executors_own_commit_only(error, where):
    """An exception of the program's own code says nothing about a commit, whatever its type."""
    refusals = []

    class P(StandardExecutor[S]):
        type = "p"
        budget = Budget(steps=20)

        @handle(Go)
        def go(self, ctx, m):
            if where == "handler":
                raise error

        @state
        def work(self, ctx):
            if where == "after a refused send":
                with pytest.raises(BudgetExceeded):
                    for i in range(50):
                        ctx.send(ctx.state.to, Told(i))
            raise error

        @on_refusal
        def refused(self, ctx, e):
            refusals.append(e)
            ctx.state.left = -1

    s, o, e = pair(P)
    o.send(e, Go(1))
    with pytest.raises(type(error)) as got:
        s.run()
    assert got.value is error and not refusals and s.state("x").left == 0


def test_recovery_from_a_refusal_of_a_first_commit_leaves_the_messages_unread():
    class P(StandardExecutor[S]):
        type = "p"
        budget = Budget(steps=20)

        @handle(Go)
        def go(self, ctx, m):
            ctx.state.got.append(m.n)

        @state
        def work(self, ctx):
            if ctx.state.left == 0 and ctx.state.got:
                for i in range(50):
                    ctx.send(ctx.state.to, Told(i))

        @on_refusal
        def refused(self, ctx, error):
            assert ctx.state.got == [] and ctx.view.has_message(Go)
            ctx.state.left = 1

    s, o, e = pair(P)
    o.send(e, Go(7))
    s.run()
    assert s.state("x").got == [7] and s.state("x").left == 1 and not o.read(Told)


# ---- boundaries ------------------------------------------------------------------------------------------------


def test_t10_an_external_call_needs_nothing_from_the_sdk():
    """The pattern of §6: an intent in the state, then a plain call. It is made at most once, and
    the program knows when it cannot tell."""
    calls = []

    class P(StandardExecutor[S]):
        type = "p"

        @state
        def work(self, ctx):
            if ctx.state.left == 0:
                ctx.state.left = 1  # started
                ctx.commit()
                calls.append("charge")
                ctx.state.left = 2  # done
            elif ctx.state.left == 1:
                ctx.state.left = 3  # uncertain

    def build():
        calls.clear()
        return pair(P)[0]

    def holds(s):
        assert len(calls) <= 1 and s.state("x").left in (2, 3)
        assert s.state("x").left == 3 or calls == ["charge"]

    assert crash_everywhere(build, System.run, holds) == 3


def test_t12_the_levels_import_downwards_only():
    """SEL from neither level, and the raw level nothing of the standard one."""
    code = "import sys, entelia.standard; assert not [m for m in sys.modules if m.startswith('entelia_')]"
    subprocess.run([sys.executable, "-c", code], check=True)
    assert not [n for n in ("StandardExecutor", "State", "Message") if hasattr(raw, n)]


def test_the_raw_level_alone():
    class Echo(raw.Executor):
        type = "echo"

        def execute(self, activation):
            ex = raw.Execution(activation)
            for p, h in activation.view.endpoints.items():
                if h:
                    ex.read(p, h)
                    ex.write(p, h)
            activation.commit(ex)

        @classmethod
        def initial(cls, state=None):
            from entelia import codec
            return codec.typed("echo", {})

    s = System([Echo])
    a, b = s.channel()
    s.add("x", Echo, None, [a])
    o = s.outside("o", [b])
    o.send(b, Told(1))
    s.run()
    assert o.read(Told) == [Told(1)] and [kinds(x) for _, _, x in s.journal] == [["Read", "Write"], []]


# ---- a refusal is handled by a state function like any other -----------------------------------------------


def _too_big(self, ctx):
    if ctx.state.left == 0:
        for i in range(50):
            ctx.send(ctx.state.to, Told(i))


def test_a_refusal_handler_that_commits_itself_has_handled_the_refusal():
    def refused(self, ctx, error):
        ctx.state.left = -1
        ctx.commit()

    s, o, _ = pair(program(_too_big, budget=Budget(steps=20), refused=on_refusal(refused)))
    s.run()
    assert s.state("x").left == -1 and not o.read(Told)


def test_a_refusal_handler_returns_nothing_and_changes_nothing_after_ending():
    def returns(self, ctx, error):
        ctx.state.left = -1
        return 1

    s, *_ = pair(program(_too_big, budget=Budget(steps=20), refused=on_refusal(returns)))
    with pytest.raises(ProgramError, match="returned a value"):
        s.run()

    def late(self, ctx, error):
        state = ctx.state
        state.left = -1
        ctx.enter(Phase.END)
        state.left = -2

    s, *_ = pair(program(_too_big, budget=Budget(steps=20), refused=on_refusal(late)))
    with pytest.raises(ProgramError, match="changed after ctx.enter"):
        s.run()


# ---- the control field is the program's --------------------------------------------------------------------


class Shared(State):
    phase: Phase = Phase.IDLE
    left: int = 0
    got: list[int] = []
    to: raw.Endpoint | None = None


def test_two_programs_on_one_state_class_each_have_their_own_control_field():
    """Which field is the control state is part of the program, not of the state class it uses."""

    class ByPhase(StandardExecutor[Shared]):
        type = "by-phase"
        State = Shared
        control_field = "phase"

        @state(Phase.IDLE)
        def work(self, ctx):
            ctx.state.left = 1  # not this program's control field
            ctx.enter(Phase.END)

    class ByLeft(StandardExecutor[Shared]):
        type = "by-left"
        State = Shared
        control_field = "left"

        @state(0)
        def work(self, ctx):
            ctx.state.phase = Phase.RUN  # not this program's control field
            ctx.enter(1)

    for program, expected in ((ByPhase, (Phase.END, 1)), (ByLeft, (Phase.RUN, 1))):
        s = System([program])
        mine, _ = s.channel()
        s.add("x", program, Shared(to=mine), [mine])
        s.run()
        assert (s.state("x").phase, s.state("x").left) == expected

    class Wrong(StandardExecutor[Shared]):
        type = "wrong"
        State = Shared
        control_field = "left"

        @state(0)
        def work(self, ctx):
            ctx.state.left = 1

    s = System([Wrong])
    mine, _ = s.channel()
    s.add("x", Wrong, Shared(to=mine), [mine])
    with pytest.raises(AttributeError, match="ctx.enter"):
        s.run()
