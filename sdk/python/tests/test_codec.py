"""The program data codec against the normative vectors (sdk.md §2, tests/vectors/encoding/)."""

import json

import pytest

from entelia import codec
from entelia.wire import Payload

from .conftest import REPO

VECTORS = REPO / "tests" / "vectors" / "encoding"


def from_vector(v):
    """The vector's value form: {"bytes": hex}, {"map": [[k, v], ...]}, {"int": decimal}."""
    if isinstance(v, list):
        return [from_vector(x) for x in v]
    if isinstance(v, dict):
        (kind, content), = v.items()
        if kind == "bytes":
            return bytes.fromhex(content)
        if kind == "int":
            return int(content)
        if kind == "map":
            return {k: from_vector(x) for k, x in content}
        raise ValueError(kind)
    return v


VALID = json.loads((VECTORS / "cbor.json").read_text())["vectors"]
INVALID = json.loads((VECTORS / "invalid.json").read_text())["vectors"]


@pytest.mark.parametrize("vector", VALID, ids=[v["name"] for v in VALID])
def test_valid_vectors_both_ways(vector):
    value, cbor = from_vector(vector["value"]), bytes.fromhex(vector["cbor"])
    assert codec.encode(value) == cbor
    decoded = codec.decode(cbor)
    assert decoded == value and type(decoded) is type(value)


@pytest.mark.parametrize("vector", INVALID, ids=[v["name"] for v in INVALID])
def test_invalid_vectors_are_rejected(vector):
    with pytest.raises(codec.EncodingError):
        codec.decode(bytes.fromhex(vector["cbor"]))


@pytest.mark.parametrize(
    "value",
    [1.5, 2**64, -(2**64) - 1, {1: "a"}, {"a": {b"k": 1}}, (1, 2), {1, 2}, object(), [1, float("nan")]],
    ids=repr,
)
def test_values_outside_the_data_model_are_refused(value):
    with pytest.raises(codec.EncodingError):
        codec.encode(value)


def test_trailing_bytes_and_truncation_are_rejected():
    good = codec.encode({"a": [1, 2]})
    for bad in [good + b"\x00", good[:-1], b""]:
        with pytest.raises(codec.EncodingError):
            codec.decode(bad)


def test_typed_states():
    data = codec.typed("example.counter", {"count": 3})
    assert codec.decode_typed(data) == ("example.counter", {"count": 3})
    # Not exactly one typed state: none.
    assert codec.decode_typed(data + data) is None
    assert codec.decode_typed(data + Payload.of("x")) is None
    assert codec.decode_typed(Payload.zero) is None
    assert codec.decode_typed(Payload.of("not cbor \xff")) is None
    assert codec.decode_typed(Payload([codec.encode({"type": "t"})])) is None
    assert codec.decode_typed(Payload([codec.encode({"type": 1, "state": 0})])) is None
    assert codec.decode_typed(Payload([codec.encode({"type": "t", "state": 0, "x": 1})])) is None


def test_depth_bound_and_text():
    deep = []
    for _ in range(codec.MAX_DEPTH - 1):
        deep = [deep]
    assert codec.decode(codec.encode(deep)) == deep
    for too_deep in ([deep], {"k": deep}):
        with pytest.raises(codec.EncodingError):
            codec.encode(too_deep)
    very_deep = []
    for _ in range(5000):
        very_deep = [very_deep]
    with pytest.raises(codec.EncodingError):
        codec.encode(very_deep)
    for bad in ["\ud800", {"\udfff": 1}]:
        with pytest.raises(codec.EncodingError):
            codec.encode(bad)


def test_key_order_is_bytewise_order_of_encoded_keys():
    """architecture.md §3.7: ``cbor2``'s canonical key order is RFC 8949 §4.2.1's."""
    import random

    rng = random.Random(3)
    alphabet = ["a", "b", "z", "\x00", "\x7f", "é", "가", "😀", "aa", ""]
    for _ in range(2000):
        keys = {"".join(rng.choice(alphabet) for _ in range(rng.randint(0, 4))) for _ in range(rng.randint(1, 6))}
        m = {k: 0 for k in keys}
        expected = b"".join(codec.encode(k) + b"\x00" for k in sorted(keys, key=codec.encode))
        assert codec.encode(m)[1 if len(m) < 24 else 2:] == expected
