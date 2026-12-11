"""The shared protocol of the standard programs (docs/spec/programs.md §3).

Every message is one deterministic-CBOR map with a text field ``"p"``. Requests travel in the
envelope ``call(κ, q)``; the answer ``reply(κ, q, out)`` carries the request it answers, so Core's
``ans`` (C3.4) is a function of the reply alone and SEL3's keyed association holds per key.
``out`` is ``{"ok": r}``, ``{"refused": why}`` or ``{"uncertain": None}``: only ``ok`` is grounded.
"""

from __future__ import annotations

from typing import Any

from entelia import codec
from entelia.wire import Endpoint, Payload

Ref = dict  # an endpoint reference: Endpoint.to_json(), actual names under canonical names


def ref(ep: Endpoint) -> Ref:
    return ep.to_json()


def ep(r: Any) -> Endpoint | None:
    """The endpoint a reference names, or ``None`` for anything that is not a reference."""
    try:
        return Endpoint.from_json(r)
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def payload(value: Any) -> Payload:
    """One message: the deterministic encoding of ``value``."""
    return Payload([codec.encode(value)])


def message(p: Payload) -> dict | None:
    """The message of a one-occurrence payload, if it is a protocol map."""
    items = p.items()
    if len(items) != 1 or items[0][1] != 1:
        return None
    try:
        v = codec.decode(items[0][0])
    except codec.EncodingError:
        return None
    return v if isinstance(v, dict) and isinstance(v.get("p"), str) else None


# ---- the envelope (SEL3, C3.4) ---------------------------------------------------------------


def call(key: Any, req: dict) -> dict:
    return {"p": "call", "key": key, "req": req}


def reply(key: Any, req: dict, out: dict) -> dict:
    return {"p": "reply", "key": key, "req": req, "out": out}


def ok(result: Any = None) -> dict:
    return {"ok": {} if result is None else result}


def refused(why: str) -> dict:
    return {"refused": why}


UNCERTAIN = {"uncertain": None}


def is_key(k: Any) -> bool:
    return (isinstance(k, int) and not isinstance(k, bool)) or (isinstance(k, str) and 0 < len(k) <= 128)


def is_call(m: dict) -> bool:
    return m.get("p") == "call" and is_key(m.get("key")) and isinstance(m.get("req"), dict) \
        and isinstance(m["req"].get("op"), str)


def is_reply(m: dict) -> bool:
    out = m.get("out")
    return (m.get("p") == "reply" and is_key(m.get("key")) and isinstance(m.get("req"), dict)
            and isinstance(out, dict) and len(out) == 1 and next(iter(out)) in ("ok", "refused", "uncertain"))


def outcome(m: dict) -> str:
    return next(iter(m["out"]))


# ---- other messages --------------------------------------------------------------------------

STOP = {"p": "stop"}  # C3.5 X2: the writer asks the reader to end itself
MEMBER = {"p": "member"}  # SEL5.4
LEAVE = {"p": "leave"}


def env(d: Ref) -> dict:  # C6.1 E3 delivery
    return {"p": "env", "ep": d}


def give(e: Ref, role: str, **extra: Any) -> dict:
    """Names an endpoint transferred in the same commit, with the role it is given for (C3.3)."""
    return {"p": "give", "ep": e, "as": role, **extra}


# ---- RegistryRef (C6.0) ------------------------------------------------------------------------

SELF = {"self": True}


def endpoint_env(e: Ref) -> dict:
    return {"endpoint": e}


def pending_env(h: Ref) -> dict:
    return {"pending": h}


def env_kind(e: Any) -> str:
    if e is None:
        return "none"
    if e == SELF:
        return "self"
    if isinstance(e, dict) and len(e) == 1 and next(iter(e)) in ("endpoint", "pending") and ep(next(iter(e.values()))):
        return next(iter(e))
    return "invalid"


def env_ref(e: Any) -> Ref | None:
    return e.get("endpoint") if env_kind(e) == "endpoint" else None
