"""What a library of programs needs of the SDK, by its public names only (sdk.md §7.6): the complete
form of a stored state, a program's declared predicates and moves, and the predicates an
initialization descriptor leaves open."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

import entelia
from entelia import ABSENT, Keyed, Message, Predicate, Program, State, handle, initial, initialization, invariant
from entelia.errors import ProgramError


class BoxState(State):
    omit_defaults = ("book", "count")

    label: str = ""
    limit: int = 10
    count: int = 0
    book: list = []
    steps: dict[str, dict] = {}


class Begin(Message):
    key: str


class Box(Program[BoxState]):
    type = "library.box"
    keyed = (Keyed("steps", status="st"),)

    @initial(reads=("book",))
    def empty(self, s: BoxState) -> bool:
        return s.book == []

    @invariant(reads=("count", "limit"))
    def within(self, s: BoxState) -> bool:
        return s.count <= s.limit

    @invariant(reads=("book",))
    def ordered(self, s: BoxState) -> bool:
        return s.book == sorted(s.book)

    @handle(Begin, moves={"steps": [(ABSENT, "sent"), ("sent", "done")]})
    def begin(self, ctx, m: Begin) -> None:
        ctx.state.steps[m.key] = {"st": "sent"}


class Open(Box):
    type = "library.open"

    @invariant
    def anything(self, s: BoxState) -> bool:
        return s.label != "forbidden"


# ---- a stored state, complete -------------------------------------------------------------------

def test_a_stored_state_is_completed_with_the_defaults_left_out_of_it():
    stored = BoxState(label="a", count=2).to_value()
    assert "book" not in stored
    assert BoxState.complete(stored) == {"label": "a", "limit": 10, "count": 2, "book": [], "steps": {}}
    assert "book" not in stored  # the value given is not changed


def test_completing_changes_nothing_that_is_there():
    whole = BoxState.complete(BoxState(book=[1]).to_value())
    assert whole["book"] == [1] and BoxState.complete(whole) == whole


def test_a_completed_state_shares_nothing_with_the_next_one():
    BoxState.complete({})["book"].append("mine")
    assert BoxState.complete({})["book"] == [] and BoxState().book == []


# ---- declared predicates and moves --------------------------------------------------------------

def test_the_predicates_are_listed_with_what_they_read():
    assert [(p.name, p.kind, p.reads) for p in Open().predicates()] == [
        ("empty", "initial", ("book",)), ("anything", "invariant", None),
        ("within", "invariant", ("count", "limit")), ("ordered", "invariant", ("book",))]
    assert all(isinstance(p, Predicate) for p in Open().predicates())


def test_the_listed_predicates_are_the_ones_the_sdk_checks():
    box = Box()
    for x in (BoxState(), BoxState(count=11), BoxState(book=[2, 1]), BoxState(book=[1])):
        of = {p.name: p.holds(x) for p in box.predicates()}
        assert box.invariant(x) == (of["within"] and of["ordered"]) and box.is_initial(x) == of["empty"]


def test_an_initial_predicate_sees_only_the_fields_it_declares():
    class Sneaky(Program[BoxState]):
        type = "library.sneaky"

        @initial(reads=("book",))
        def start(self, s: BoxState) -> bool:
            return s.count == 0

    with pytest.raises(ProgramError, match="reads 'count'"):
        Sneaky().is_initial(BoxState())


def test_the_moves_of_a_keyed_machine():
    assert Box.moves("steps") == {(ABSENT, "sent"), ("sent", "done")}
    with pytest.raises(ProgramError, match="not a keyed machine"):
        Box.moves("label")


# ---- what a descriptor leaves open --------------------------------------------------------------

@pytest.mark.parametrize(("program", "params", "left"), [
    (Box, [], []), (Box, ["label"], []), (Box, ["limit"], ["within"]), (Box, ["book"], ["empty", "ordered"]),
    (Open, [], []), (Open, ["label"], ["anything"]),  # no declared reads: it may read any parameter
])
def test_the_predicates_a_descriptor_does_not_settle(program, params, left):
    assert [p.name for p in initialization.unsettled(program, params)] == left
    assert [p.name for p in initialization.unsettled(program(), params)] == left


def test_a_settled_predicate_has_one_value_in_every_state_the_descriptor_builds():
    d = initialization.describe(Box, {"label": {"type": "string"}})
    states = [BoxState.from_value(initialization.build(d, p)) for p in ({}, {"label": "a"}, {"label": "b"})]
    for p in Box().predicates():
        assert len({p.holds(x) for x in states}) == 1


# ---- the specification's table of modules ---------------------------------------------------------

def test_every_module_is_in_the_specification():
    """sdk.md §0 says which modules are public; one that is missing there is neither."""
    package = Path(entelia.__file__).parent
    modules = {p.stem for p in package.glob("*.py")} | {p.parent.name for p in package.glob("*/__init__.py")}
    spec = (Path(__file__).parents[3] / "docs" / "spec" / "sdk.md").read_text()
    table = spec.split("## 0. Modules and dependencies")[1].split("\n## ")[0]
    assert set(re.findall(r"`entelia\.(\w+)`", table)) == modules - {"__init__"}
