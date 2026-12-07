"""Deterministic encoding of program data (sdk.md §2, architecture.md §3.7).

The data model: ``None``, ``bool``, integers from −2^64 to 2^64 − 1, ``bytes``, ``str``, lists, and
dicts with text keys, nested at most ``MAX_DEPTH`` containers deep. Encoding is deterministic CBOR (RFC 8949 §4.2.1, ``cbor2`` canonical).
Decoding is strict: it accepts exactly the bytes ``encode`` produces, so equal values have equal
bytes and equal bytes mean equal values. The vectors in ``tests/vectors/encoding/`` bind it.
"""

from __future__ import annotations

from typing import Any

import cbor2

from .wire import Payload

Value = Any  # None | bool | int | bytes | str | list[Value] | dict[str, Value]

INT_MIN = -(2**64)
INT_MAX = 2**64 - 1
MAX_DEPTH = 100  # arrays and maps nested at most this deep; the outermost container counts 1


class EncodingError(ValueError):
    """A value outside the data model, or bytes that are not the encoding of one."""


def check(v: Value, path: str = "$", depth: int = 0) -> None:
    """Raises ``EncodingError`` unless ``v`` is in the data model."""
    if v is None or isinstance(v, (bool, bytes)):
        return
    if isinstance(v, str):
        _text(v, path)
        return
    if isinstance(v, int):
        if not INT_MIN <= v <= INT_MAX:
            raise EncodingError(f"{path}: integer out of range")
        return
    if isinstance(v, (list, dict)) and depth >= MAX_DEPTH:
        raise EncodingError(f"{path}: nested deeper than {MAX_DEPTH}")
    if isinstance(v, list):
        for i, item in enumerate(v):
            check(item, f"{path}[{i}]", depth + 1)
        return
    if isinstance(v, dict):
        for key, item in v.items():
            if not isinstance(key, str):
                raise EncodingError(f"{path}: a map key is text, not {type(key).__name__}")
            _text(key, path)
            check(item, f"{path}.{key}", depth + 1)
        return
    raise EncodingError(f"{path}: {type(v).__name__} is not in the data model")


def _text(t: str, path: str) -> None:
    try:
        t.encode("utf-8")
    except UnicodeEncodeError:
        raise EncodingError(f"{path}: text that is not UTF-8 (a lone surrogate)") from None


def encode(v: Value) -> bytes:
    check(v)
    return cbor2.dumps(v, canonical=True)


def decode(b: bytes) -> Value:
    """The value ``b`` encodes; raises ``EncodingError`` unless ``encode`` gives exactly ``b``."""
    try:
        v = cbor2.loads(b)
    except Exception as e:  # noqa: BLE001 — cbor2 raises several unrelated types for malformed input
        raise EncodingError(f"not CBOR: {e}") from None
    try:
        check(v)
    except EncodingError as e:
        raise EncodingError(f"outside the data model: {e}") from None
    if cbor2.dumps(v, canonical=True) != b:
        raise EncodingError("not the deterministic encoding of its value")
    return v


def typed(type_: str, state: Value) -> Payload:
    """The typed state ``⟨τ, s⟩``: the payload holding the one message ``encode({"type", "state"})``."""
    return Payload([encode({"type": type_, "state": state})])


def decode_typed(data: Payload) -> tuple[str, Value] | None:
    """``(τ, s)`` if the data is exactly one typed state, else ``None`` (SEM ``dec``, K2.3)."""
    items = data.items()
    if len(items) != 1 or items[0][1] != 1:
        return None
    try:
        v = decode(items[0][0])
    except EncodingError:
        return None
    if not isinstance(v, dict) or set(v) != {"type", "state"} or not isinstance(v["type"], str):
        return None
    return v["type"], v["state"]
