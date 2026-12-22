"""Level 1 (sdk.md §3): ``check`` and ``Execution`` agree with the Engine on generated executions —
accepted or refused, the failing step's index and premise, and the view after an accepted commit
(verification.md §8). Rule tests for each step follow."""

from __future__ import annotations

import base64
import json
import random
from collections import Counter

import pytest

from entelia import errors
from entelia.errors import RepresentationLimit
from entelia.execution import Execution, IllegalStep, check
from entelia.wire import (
    Alloc,
    Close,
    Comp,
    Dup,
    Endpoint,
    Init,
    Payload,
    Read,
    Spawn,
    Term,
    View,
    Write,
    Xfer,
    minus,
    plus,
)

MSGS = [b"a", b"b", b"c"]


def b64(m: bytes) -> str:
    return base64.b64encode(m).decode()


def m0() -> dict:
    """gen:0..2 in a ring (init 0–2), gen:0 owning both ends of init(3), messages waiting; gen:3
    and gen:4 own no channel (they can end with ``term``)."""
    p = lambda *ms: [{"msg": b64(m), "count": 1} for m in ms]
    return {
        "executors": [{"id": k, "data": p(b"a", b"b")} for k in range(5)],
        "channels": [
            {"id": 0, "plus": {"owner": 0, "payload": p(b"a")}, "minus": {"owner": 1, "payload": p(b"b")}},
            {"id": 1, "plus": {"owner": 1, "payload": []}, "minus": {"owner": 2, "payload": p(b"c")}},
            {"id": 2, "plus": {"owner": 2, "payload": p(b"a", b"c")}, "minus": {"owner": 0, "payload": []}},
            {"id": 3, "plus": {"owner": 0, "payload": []}, "minus": {"owner": 0, "payload": p(b"b")}},
        ],
    }


def part(rng: random.Random, p: Payload) -> Payload:
    return Payload({m: rng.randint(0, c) for m, c in p.items()})


def some(rng: random.Random) -> Payload:
    return Payload([rng.choice(MSGS) for _ in range(rng.randint(0, 2))])


def any_endpoint(rng: random.Random, view: View) -> Endpoint:
    owned = list(view.endpoints)
    if owned and rng.random() < 0.8:
        return rng.choice(owned)
    return Endpoint(rng.choice([Init(rng.randint(0, 5)), Alloc(rng.randint(0, 9), 0, 1)]), rng.choice("+-"))


def random_step(rng: random.Random, view: View, x: int, n: int, i: int, legal: bool):
    """A step drawn from the view: built to be legal (``legal``) or drawn freely."""
    owned = list(view.endpoints)
    kind = rng.choice(["comp", "write", "read", "spawn", "dup", "xfer", "close", "close", "term"])
    if not legal:
        ep = lambda: any_endpoint(rng, view)
        names = [Init(rng.randint(0, 5)), Alloc(x, n, i), Alloc(x, n, i + 1)] + [p.chan for p in owned]
        name = rng.choice(names)
        return {
            "comp": lambda: Comp(some(rng)),
            "write": lambda: Write(ep(), some(rng), some(rng)),
            "read": lambda: Read(ep(), some(rng), some(rng)),
            "spawn": lambda: Spawn(some(rng), name, rng.choice("+-")),
            "dup": lambda: Dup(ep(), name, rng.choice("+-")),
            "xfer": lambda: Xfer(ep(), ep()),
            "close": lambda: Close(ep().chan),
            "term": lambda: Term(),
        }[kind]()
    if kind == "comp" or not owned:
        return Comp(Payload([rng.choice(MSGS) for _ in range(rng.randint(0, 3))]))
    if kind == "write":
        p, value = rng.choice(owned), part(rng, view.data)
        return Write(p, view.data - value, value)
    if kind == "read":
        p = rng.choice(owned)
        value = part(rng, view.endpoints[p])
        return Read(p, view.endpoints[p] - value, value)
    if kind == "spawn":
        return Spawn(part(rng, view.data), Alloc(x, n, i), rng.choice("+-"))
    if kind == "dup":
        return Dup(rng.choice(owned), Alloc(x, n, i), rng.choice("+-"))
    if kind == "xfer":
        return Xfer(rng.choice(owned), rng.choice(owned))
    if kind == "close":
        both = [p.chan for p in owned if p.sign == "+" and p.dual in view.endpoints]
        return Close(rng.choice(both)) if both else Comp(view.data)
    return Term()


def draw(rng: random.Random, view: View, x: int, n: int) -> list:
    """1–4 steps; each legal-by-construction with probability 0.85 on the view reached so far
    (when that view exists), so most commits are accepted and the others fail at varied steps."""
    steps = []
    local: View | None = view
    for i in range(1, rng.randint(1, 4) + 1):
        legal = local is not None and rng.random() < 0.85
        step = random_step(rng, local if local is not None else view, x, n, i, legal)
        steps.append(step)
        if local is not None:
            try:
                local = check(local, 1, [step]) if not isinstance(step, Term) else None
            except IllegalStep:
                local = None
    return steps


def build(right, steps: list) -> tuple[tuple[int, str] | None, Execution]:
    """The same steps through the builder's methods (each method where the step is the one it
    builds, ``add`` otherwise): its refusal, if any, and the execution."""
    ex = Execution(right.view, right.x, right.n)
    try:
        for step in steps:
            view = ex.view
            match step:
                case Comp(data):
                    ex.compute(data)
                case Write(p, rest, value) if view is not None and value <= view.data and rest == view.data - value:
                    ex.write(p, value)
                case Read(p, rest, value) if view is not None and p in view.endpoints and value <= view.endpoints[p] \
                        and rest == view.endpoints[p] - value:
                    ex.read(p, value)
                case Spawn(init, chan, sign):
                    ex.spawn(init, sign, None if chan == ex.next_name() else chan)
                case Dup(via, chan, sign):
                    ex.duplicate(via, sign, None if chan == ex.next_name() else chan)
                case Xfer(p, via):
                    ex.transfer(p, via)
                case Close(chan):
                    ex.close(chan)
                case Term():
                    ex.terminate()
                case _:
                    ex.add(step)
    except IllegalStep as e:
        return (e.index, e.premise), ex
    return None, ex


def test_check_agrees_with_the_engine(start_server):
    server = start_server(m0())
    engine, admin = server.engine(), server.admin()
    rng = random.Random(7)
    seen: Counter[str] = Counter()
    rights: dict[str, object] = {}
    for t in range(1500):
        live = [e["executor"] for e in admin.executors()]
        if not live:
            break
        executor = rng.choice(live)
        right = rights.get(executor)
        if right is None:
            try:
                right = engine.acquire("w", executor=executor, lease_ms=60_000)
            except (errors.NotExecutable, errors.RightHeld):
                seen["not acquirable"] += 1
                continue
            rights[executor] = right
        steps = draw(rng, right.view, right.x, right.n)
        try:
            local = check(right.view, right.n, steps)
            expected = None
        except IllegalStep as e:
            expected = (e.index, e.premise)
            local = None
        built, ex = build(right, steps)
        assert built == expected, f"t={t}: builder {built}, check {expected}: {steps}"
        assert built is not None or (list(ex.steps) == steps and ex.view == local)
        seen["built"] += 1
        try:
            result = engine.commit(right, steps)
        except errors.IllegalStepError as e:
            assert expected == (e.index, e.premise), f"t={t}: Engine {e.index} {e.premise}, SDK {expected}: {steps}"
            seen[e.premise] += 1
            continue
        assert expected is None, f"t={t}: the Engine accepted what the SDK refuses ({expected}): {steps}"
        seen["accepted"] += 1
        if result.ended:
            assert local is None
            seen["term"] += 1
            del rights[executor]
            continue
        # With canonical names the Engine's view is the locally computed one (K3.2, D-V2); other
        # names are renamed by the Engine (D5).
        canonical = all(s.chan == Alloc(right.x, right.n, i)
                        for i, s in enumerate(steps, start=1) if isinstance(s, (Spawn, Dup)))
        if canonical:
            assert result.right.view == local, f"t={t}: {steps}"
            seen["view compared"] += 1
        rights[executor] = result.right
        if rng.random() < 0.2:
            engine.release(result.right)
            del rights[executor]
    print(dict(seen))
    for case in ["built", "accepted", "view compared", "not_contained", "close_nonempty", "endpoint_not_owned", "data_mismatch", "payload_mismatch", "name_in_use",
                 "step_after_term", "term_not_empty", "term_not_first_commit", "term_view_not_closed", "term"]:
        assert seen[case] > 0, f"never reached {case}: {dict(seen)}"


# ---- rules -------------------------------------------------------------------------------------------

E = Init(0)
VIEW = View(Payload.of("d", "v"), {plus(E): Payload.of("in"), minus(E): Payload.zero, plus(Init(1)): Payload.zero})


def test_builder_steps_and_names():
    ex = Execution(VIEW, x=4, n=2)
    ex.write(plus(E), Payload.of("v"))
    assert ex.steps[-1] == Write(plus(E), Payload.of("d"), Payload.of("v"))
    assert ex.view.endpoints[minus(E)] == Payload.of("v")  # p̄ in the view: the value arrives there
    ex.read(plus(E), Payload.of("in"))
    assert ex.steps[-1] == Read(plus(E), Payload.zero, Payload.of("in"))
    assert ex.view.data == Payload.of("d", "in")
    child = ex.spawn(Payload.of("d"))
    assert child == plus(Alloc(4, 2, 3)) and ex.view.data == Payload.of("d", "in")
    f = ex.duplicate(plus(E), sign="-")  # q̄ = init(0)− is owned: both new ends stay
    assert f == minus(Alloc(4, 2, 4)) and f.dual in ex.view.endpoints
    ex.transfer(plus(Init(1)), plus(E))  # q̄ owned: p stays
    assert plus(Init(1)) in ex.view.endpoints
    ex.send(plus(Init(1)), Payload.of("m"))
    assert ex.steps[-2:] == (Comp(Payload.of("d", "in", "m")), Write(plus(Init(1)), Payload.of("d", "in"), Payload.of("m")))
    assert check(VIEW, 2, ex.steps) == ex.view


@pytest.mark.parametrize(
    "steps,n,expected",
    [
        ([Write(plus(Init(9)), Payload.zero, Payload.zero)], 0, (1, "endpoint_not_owned")),
        ([Write(plus(E), Payload.of("d"), Payload.zero)], 0, (1, "data_mismatch")),
        ([Read(plus(E), Payload.zero, Payload.zero)], 0, (1, "payload_mismatch")),
        ([Spawn(Payload.of("x"), Init(5))], 0, (1, "not_contained")),
        ([Spawn(Payload.zero, Init(1))], 0, (1, "name_in_use")),
        ([Close(E)], 0, (1, "close_nonempty")),
        ([Close(Init(1))], 0, (1, "endpoint_not_owned")),
        ([Comp(Payload.zero), Term()], 0, (2, "term_not_empty")),
        ([Term(), Comp(Payload.zero)], 0, (1, "term_not_empty")),
        ([], 0, (0, "empty_execution")),
    ],
)
def test_premises(steps, n, expected):
    with pytest.raises(IllegalStep) as e:
        check(VIEW, n, steps)
    assert (e.value.index, e.value.premise) == expected


def test_term_rules():
    closed = View(Payload.zero, {plus(E): Payload.zero, minus(E): Payload.zero})
    assert check(closed, 0, [Close(E), Term()]) is None
    for n, view, premise in [(1, closed, "term_not_first_commit"),
                             (0, View(Payload.zero, {plus(E): Payload.zero}), "term_view_not_closed")]:
        steps = [Close(E), Term()] if view is closed else [Xfer(plus(E), plus(E)), Term()]
        with pytest.raises(IllegalStep) as e:
            check(view, n, steps)
        assert (e.value.index, e.value.premise) == (2, premise)
    with pytest.raises(IllegalStep) as e:
        check(closed, 0, [Close(E), Term(), Comp(Payload.zero)])
    assert (e.value.index, e.value.premise) == (3, "step_after_term")


def test_a_legal_read_beyond_the_count_range_is_a_limit_not_illegal():
    big = Payload({b"m": 2**64 - 1})
    with pytest.raises(RepresentationLimit) as e:
        check(View(big, {plus(E): Payload.of("m")}), 0, [Read(plus(E), Payload.zero, Payload.of("m"))])
    assert (e.value.index, e.value.limit) == (1, "count")


def test_a_computation_beyond_the_count_range_is_a_limit_not_illegal():
    """Every payload a step carries is in its result or the view: a too large ``comp`` is caught
    here, not answered ``400 malformed`` by the server."""
    with pytest.raises(RepresentationLimit) as e:
        check(VIEW, 0, [Comp(Payload.zero), Comp(Payload({b"m": 2**64}))])
    assert (e.value.index, e.value.limit) == (2, "count")
    assert check(VIEW, 0, [Comp(Payload({b"m": 2**64 - 1}))]) is not None


def test_term_premises_in_order():
    """``term_not_first_commit`` before ``term_view_not_closed`` (engine.md §4)."""
    open_view = View(Payload.zero, {plus(E): Payload.zero})
    with pytest.raises(IllegalStep) as e:
        check(open_view, 1, [Xfer(plus(E), plus(E)), Term()])
    assert (e.value.index, e.value.premise) == (2, "term_not_first_commit")


def test_a_legal_write_beyond_the_count_range_is_a_limit_not_illegal():
    full = View(Payload.of("m"), {plus(E): Payload.zero, minus(E): Payload({b"m": 2**64 - 1})})
    with pytest.raises(RepresentationLimit) as e:
        check(full, 0, [Write(plus(E), Payload.zero, Payload.of("m"))])
    assert (e.value.index, e.value.limit) == (1, "count")
    # The builder checks premises only (counts are unbounded); the limit is the commit's check.
    ex = Execution(full, 0, 0)
    ex.write(plus(E), Payload.of("m"))
    with pytest.raises(RepresentationLimit):
        check(full, 0, ex.steps)


def test_an_illegal_step_after_a_count_beyond_the_range_is_illegal():
    """Counts are exact in the check: a later illegal step makes the execution illegal, and only a
    legal one is refused as a limit, at the first step that went beyond."""
    big = View(Payload({b"m": 2**64 - 1}), {plus(E): Payload.of("m")})
    read = Read(plus(E), Payload.zero, Payload.of("m"))
    with pytest.raises(IllegalStep) as e:
        check(big, 0, [read, Write(plus(Init(5)), Payload.zero, Payload.zero)])
    assert (e.value.index, e.value.premise) == (2, "endpoint_not_owned")
    half = Payload({b"m": 2**63})
    with pytest.raises(RepresentationLimit) as e:
        check(big, 0, [read, Write(plus(E), half, half)])  # 2^64 = 2^63 + 2^63: legal
    assert e.value.index == 1
    with pytest.raises(RepresentationLimit) as e:
        check(big, 0, [read, Comp(Payload.zero)])  # back in range at the end: still beyond at 1
    assert e.value.index == 1


def test_builder_premise_order_and_atomic_helpers():
    ex = Execution(VIEW, x=4, n=0)
    with pytest.raises(IllegalStep) as e:
        ex.write(plus(Init(9)), Payload.of("zz"))  # not owned comes before the data premise
    assert (e.value.index, e.value.premise) == (1, "endpoint_not_owned")
    with pytest.raises(IllegalStep) as e:
        ex.send(plus(Init(9)), Payload.of("m"))
    assert (e.value.index, e.value.premise) == (2, "endpoint_not_owned")
    assert ex.steps == () and ex.view == VIEW and ex.next_name() == Alloc(4, 0, 1)  # neither step kept
    closed = View(Payload.zero, {plus(E): Payload.zero, minus(E): Payload.zero})
    ex = Execution(closed, x=1, n=1)
    ex.close(E)
    with pytest.raises(IllegalStep) as e:
        ex.terminate()
    assert e.value.premise == "term_not_first_commit"
    ex = Execution(closed, x=1, n=0)
    ex.close(E)
    ex.terminate()
    with pytest.raises(IllegalStep) as e:
        ex.compute(Payload.zero)
    assert (e.value.index, e.value.premise) == (3, "step_after_term")


# ---- what is committed is what was built -----------------------------------------------------------------


def _act(n: int):
    from types import SimpleNamespace

    return SimpleNamespace(view=VIEW, right=SimpleNamespace(x=4, n=n), budget=None)


def test_the_steps_of_an_execution_are_its_own():
    """The steps checked, sent, sent again and used for the view after a lost answer are those that were
    built: no one changes them from outside, and what is sent is encoded from them when the commit is taken,
    whatever the meter kept to measure them."""
    from entelia.budget import Meter
    from entelia.worker import prepare_commit

    ex = Execution(VIEW, x=4, n=0, meter=Meter())
    ex.compute(Payload.of("d", "a"))
    with pytest.raises(TypeError):
        ex.steps[0] = Comp(Payload.of("d", "b"))
    with pytest.raises(AttributeError):
        ex.steps.append(Comp(Payload.of("d", "b")))
    assert ex.meter is not None
    ex.meter.encoded[0] = json.dumps(Comp(Payload.of("d", "b")).to_json(), separators=(",", ":"))  # same length
    steps, encoded = prepare_commit(_act(0), ex)
    assert steps == (Comp(Payload.of("d", "a")),)
    assert list(encoded) == [json.dumps(s.to_json(), separators=(",", ":")) for s in steps]
    with pytest.raises(AttributeError):
        ex.x = 5  # type: ignore[misc]
    with pytest.raises(AttributeError):
        ex.n = 1  # type: ignore[misc]


def test_an_execution_is_committed_only_under_the_commit_it_was_built_for():
    from entelia.worker import ProgramError, prepare_commit

    ex = Execution(VIEW, x=4, n=0)
    ex.compute(Payload.of("d", "a"))
    with pytest.raises(ProgramError, match=r"built for commit \(4, 0\)"):
        prepare_commit(_act(1), ex)
    other = Execution(VIEW, x=5, n=1)
    other.compute(Payload.of("d", "a"))
    with pytest.raises(ProgramError, match=r"built for commit \(5, 1\)"):
        prepare_commit(_act(1), other)


@pytest.mark.parametrize("helper", ["send", "spawn_data"])
def test_a_helper_refused_by_the_budget_leaves_neither_step(helper):
    """A helper is its listed steps or none: a budget that refuses the second leaves the builder and its meter as
    they were, and the builder goes on as if the helper had never been asked (C-05 of the pre-merge review)."""
    from entelia.budget import Budget, Meter

    ex = Execution(VIEW, x=4, n=2, meter=Meter(Budget(steps=2)))
    ex.compute(Payload.of("d", "v", "x"))                # one step taken: room for one more
    before = (ex.steps, ex.view, ex.meter.steps, ex.meter.bytes, list(ex.meter.encoded))
    with pytest.raises(errors.BudgetExceeded):
        if helper == "send":
            ex.send(plus(E), Payload.of("m"))
        else:
            ex.spawn_data(Payload.of("child"))
    assert (ex.steps, ex.view, ex.meter.steps, ex.meter.bytes, list(ex.meter.encoded)) == before
    ex.compute(Payload.of("d", "v"))                     # the room left is still one step
    assert len(ex.steps) == 2 and ex.meter.steps == 2


def test_a_step_over_the_budget_is_not_counted():
    from entelia.budget import Budget, Meter

    ex = Execution(VIEW, x=4, n=2, meter=Meter(Budget(steps=1)))
    ex.compute(Payload.of("d"))
    with pytest.raises(errors.BudgetExceeded):
        ex.compute(Payload.of("d", "v"))
    assert len(ex.steps) == 1 and ex.meter.steps == 1 and len(ex.meter.encoded) == 1
