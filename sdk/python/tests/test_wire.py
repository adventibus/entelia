"""Wire values: multiset arithmetic, canonical orders and JSON forms (sdk.md §1, api.md §2.2)."""

import pytest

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
    step_from_json,
)


def test_payload_is_a_multiset():
    a = Payload([b"x", b"y", b"x"])
    assert a.count(b"x") == 2 and len(a) == 3
    assert a == Payload({b"y": 1, b"x": 2}) and hash(a) == hash(Payload({b"x": 2, b"y": 1}))
    assert a + Payload.of("z") == Payload([b"x", b"x", b"y", b"z"])
    assert a - Payload.of("x") == Payload.of("x", "y")
    assert Payload.of("x") <= a and not Payload([b"x"] * 3) <= a
    with pytest.raises(ValueError):
        a - Payload.of("z")
    assert list(Payload.of("b", "ab", "a")) == [b"a", b"ab", b"b"]  # bytes order, a prefix first
    assert not Payload.zero and Payload({b"q": 0}) == Payload.zero


def test_payload_json_is_canonical():
    p = Payload.from_json([{"msg": "Yg==", "count": 1}, {"msg": "YQ==", "count": 2}, {"msg": "Yg==", "count": 3}])
    assert p.to_json() == [{"msg": "YQ==", "count": 2}, {"msg": "Yg==", "count": 4}]
    for bad in [[{"msg": "YQ==", "count": 0}], [{"msg": "!!", "count": 1}], [{"msg": "YQ==", "count": True}]]:
        with pytest.raises(ValueError):
            Payload.from_json(bad)


def test_endpoint_and_view_orders():
    eps = [plus(Alloc(0, 0, 1)), minus(Init(2)), plus(Init(2)), minus(Init(0))]
    view = View(Payload.zero, {p: Payload.zero for p in eps})
    assert list(view.endpoints) == [minus(Init(0)), plus(Init(2)), minus(Init(2)), plus(Alloc(0, 0, 1))]
    assert View.from_json(view.to_json()) == view
    assert not view.closed() and View(Payload.zero, {plus(Init(2)): Payload.zero, minus(Init(2)): Payload.zero}).closed()
    assert plus(Init(1)).dual == minus(Init(1))
    with pytest.raises(ValueError):
        Endpoint(Init(0), "*")


def test_steps_round_trip():
    e, q = plus(Init(0)), minus(Init(1))
    steps = [Comp(Payload.of("d")), Write(e, Payload.of("r"), Payload.of("v")), Read(q, Payload.zero, Payload.of("v")),
             Spawn(Payload.of("c"), Alloc(1, 2, 3), "-"), Dup(e, Init(7), "+"), Xfer(e, q), Close(Init(3)), Term()]
    for s in steps:
        assert step_from_json(s.to_json()) == s


@pytest.mark.parametrize("bad", [{"init": -1}, {"init": "1"}, {"init": True}, {"alloc": [0, 0, 0]},
                                 {"alloc": "abc"}, {"alloc": [1, 2]}, [], {"init": 1, "alloc": [1, 1, 1]}],
                         ids=repr)
def test_channel_names_are_parsed_strictly(bad):
    from entelia.wire import channel_from_json
    with pytest.raises(ValueError):
        channel_from_json(bad)


def test_payload_is_immutable_and_sized_beyond_len():
    import pytest as _pytest
    p = Payload.of("a")
    with _pytest.raises(AttributeError):
        p._items = ()
    with _pytest.raises(AttributeError):
        del p._items
    big = Payload({b"m": 2**64 - 1, b"n": 2**64 - 1})
    assert big.size == 2 * (2**64 - 1)
    with _pytest.raises(OverflowError):
        len(big)


def test_payload_copies_are_itself():
    import copy
    import pickle
    p = Payload.of("a", "a", "b")
    assert copy.deepcopy(p) is p and copy.copy(p) is p and pickle.loads(pickle.dumps(p)) == p
