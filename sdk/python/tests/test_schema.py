"""States and messages (sdk.md §4): their encoding, strict decoding, defaults, and the complete form of a stored state;
and the specification's table of modules."""

from __future__ import annotations

import re
from enum import Enum
from pathlib import Path
from typing import Any

import pytest

import entelia
from entelia import Endpoint, Message, State, codec
from entelia.errors import ProgramError
from entelia.schema import NOT_DECODED
from entelia.wire import Alloc


class BoxState(State):
    omit_defaults = ("book", "count")

    label: str = ""
    limit: int = 10
    count: int = 0
    book: list = []
    steps: dict[str, dict] = {}


class Kind(Enum):
    A = 1
    B = 2


class Inner(State):
    k: Kind = Kind.A
    tags: dict[str, list[int]] = {}


class Every(State):
    n: int = 0
    flag: bool = False
    text: str = ""
    raw: bytes = b""
    maybe: int | None = None
    either: int | str = 0
    pair: tuple[int, str] = (0, "")
    seq: tuple[int, ...] = ()
    inner: Inner = Inner()
    inners: list[Inner] = []
    any_value: Any = None
    ep: Endpoint | None = None


def test_codec_round_trip_and_strict_decoding():
    x = Every(n=-3, flag=True, text="é", raw=b"\x00", maybe=4, either="s", pair=(1, "a"), seq=(1, 2),
              inner=Inner(Kind.B, {"a": [1]}), inners=[Inner()], any_value={"k": [None, 2**64 - 1]},
              ep=Endpoint(Alloc(1, 2, 3), "-"))
    v = x.to_value()
    assert codec.decode(codec.encode(v)) == v
    assert Every.from_value(v) == x
    assert Every.from_value({**v, "extra": 1}) is NOT_DECODED
    assert Every.from_value({k: v[k] for k in v if k != "n"}) is NOT_DECODED
    assert Every.from_value({**v, "n": True}) is NOT_DECODED  # bool is not int
    assert Every.from_value({**v, "inner": {"k": 3, "tags": {}}}) is NOT_DECODED
    assert Every().inners is not Every().inners and Every().inner is not Every().inner  # copied defaults
    with pytest.raises(ProgramError):
        Every(n=1.5).to_value()


def test_unsupported_field_types_are_refused():
    class Bad(State):
        f: float = 0.0
    with pytest.raises(TypeError):
        Bad().to_value()


def test_message_tags_and_defaults():
    class Base(Message, tag_key="p"):
        pass

    class Call(Base, tag="call"):
        key: int
        req: dict = {}

    m = Call(1)
    assert m.to_value() == {"p": "call", "key": 1, "req": {}}
    assert Call.from_value({"p": "call", "key": 1}) == m  # a defaulted field may be absent
    assert Call.from_value({"p": "other", "key": 1}) is NOT_DECODED
    assert Call.from_value({"p": "call"}) is NOT_DECODED
    assert Call.from_value({"p": "call", "key": 1, "z": 0}) is NOT_DECODED


def test_defaulted_fields_stay_out_of_the_encoding_and_round_trip():
    class S(State):
        omit_defaults = ("book",)
        a: int = 0
        book: list = []

    assert S().to_value() == {"a": 0}
    assert S(book=[1]).to_value() == {"a": 0, "book": [1]}
    assert S.from_value({"a": 2}) == S(a=2) and S.from_value({"a": 2, "book": [1]}) == S(a=2, book=[1])
    assert S.from_value({"a": 2, "book": []}) is NOT_DECODED  # its default present: not canonical
    assert S.from_value({"book": [1]}) is NOT_DECODED  # a field without omission is still required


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


# ---- the specification's table of modules ---------------------------------------------------------

def test_every_module_is_in_the_specification():
    """sdk.md §0 says which modules are public; one that is missing there is neither."""
    package = Path(entelia.__file__).parent
    modules = {p.stem for p in package.glob("*.py")} | {p.parent.name for p in package.glob("*/__init__.py")}
    spec = (Path(__file__).parents[3] / "docs" / "spec" / "sdk.md").read_text()
    table = spec.split("## 0. Modules and dependencies")[1].split("\n## ")[0]
    assert set(re.findall(r"`entelia\.(\w+)`", table)) == modules - {"__init__"}
