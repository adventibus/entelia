"""Values of the wire model and their JSON forms (sdk.md §1, api.md §2.2–§2.3).

Payloads are finite multisets of byte strings (K2.1); channel names are ``init(k)`` or
``alloc(x, n, i)`` (K3.1); a view is the executor's data and its owned endpoints with what arrived
on each (D2). Every value converts to and from the JSON of the API; responses are canonical, and
these types keep everything in canonical order.
"""

from __future__ import annotations

import base64
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, ClassVar, Literal

Msg = bytes
Sign = Literal["+", "-"]
JSON = Any

COUNT_LIMIT = 2**64 - 1


def b64(data: bytes) -> str:
    return base64.b64encode(data).decode("ascii")


def unb64(text: str) -> bytes:
    return base64.b64decode(text.encode("ascii"), validate=True)


class Payload:
    """An immutable finite multiset of messages, kept as sorted ``(message, count)`` pairs."""

    __slots__ = ("_items",)
    zero: ClassVar[Payload]

    _items: tuple[tuple[bytes, int], ...]

    def __init__(self, items: Iterable[Msg] | Mapping[Msg, int] = ()) -> None:
        counts: dict[bytes, int] = {}
        pairs = items.items() if isinstance(items, Mapping) else ((m, 1) for m in items)
        for m, c in pairs:
            if not isinstance(m, bytes):
                raise TypeError(f"a message is bytes, not {type(m).__name__}")
            if not isinstance(c, int) or c < 0:
                raise ValueError(f"a count is a natural number, not {c!r}")
            if c:
                counts[m] = counts.get(m, 0) + c
        object.__setattr__(self, "_items", tuple(sorted(counts.items())))

    def __setattr__(self, name: str, value: object) -> None:
        raise AttributeError("a Payload is immutable")

    def __delattr__(self, name: str) -> None:
        raise AttributeError("a Payload is immutable")

    def __copy__(self) -> Payload:
        return self

    def __deepcopy__(self, memo: dict) -> Payload:
        return self

    def __reduce__(self) -> tuple:
        return (Payload, (dict(self._items),))

    @classmethod
    def of(cls, *messages: Msg | str) -> Payload:
        """Each argument once; text is UTF-8 encoded (a convenience for tests and examples)."""
        return cls(m.encode() if isinstance(m, str) else m for m in messages)

    def items(self) -> tuple[tuple[bytes, int], ...]:
        return self._items

    def count(self, m: Msg) -> int:
        return dict(self._items).get(m, 0)

    def __add__(self, other: Payload) -> Payload:
        counts = dict(self._items)
        for m, c in other._items:
            counts[m] = counts.get(m, 0) + c
        return Payload(counts)

    def __sub__(self, other: Payload) -> Payload:
        if not other <= self:
            raise ValueError("subtracting a payload that is not a part")
        counts = dict(self._items)
        for m, c in other._items:
            counts[m] -= c
        return Payload(counts)

    def __le__(self, other: Payload) -> bool:
        theirs = dict(other._items)
        return all(theirs.get(m, 0) >= c for m, c in self._items)

    def __iter__(self) -> Iterator[Msg]:
        for m, c in self._items:
            for _ in range(c):
                yield m

    def __len__(self) -> int:
        """The number of occurrences; ``OverflowError`` above ``sys.maxsize`` (Python's ``len``
        bound). ``size`` has no bound."""
        return self.size

    @property
    def size(self) -> int:
        """The number of occurrences, any size (counts go up to ``2^64 − 1`` each)."""
        return sum(c for _, c in self._items)

    def __bool__(self) -> bool:
        return bool(self._items)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Payload) and self._items == other._items

    def __hash__(self) -> int:
        return hash(self._items)

    def __repr__(self) -> str:
        return f"Payload({dict(self._items)!r})"

    def fits(self) -> bool:
        """Every count is representable (engine.md §4, representation limit)."""
        return all(c <= COUNT_LIMIT for _, c in self._items)

    def to_json(self) -> JSON:
        return [{"msg": b64(m), "count": c} for m, c in self._items]

    @classmethod
    def from_json(cls, value: JSON) -> Payload:
        counts: dict[bytes, int] = {}
        for entry in value:
            m, c = unb64(entry["msg"]), entry["count"]
            if not isinstance(c, int) or isinstance(c, bool) or c < 1:
                raise ValueError(f"a count is at least 1: {c!r}")
            counts[m] = counts.get(m, 0) + c
        return cls(counts)


Payload.zero = Payload()


@dataclass(frozen=True, order=False)
class Init:
    """The channel name ``init(k)`` of a channel of ``M0``."""

    k: int

    def sort_key(self) -> tuple[int, ...]:
        return (0, self.k)

    def to_json(self) -> JSON:
        return {"init": self.k}


@dataclass(frozen=True, order=False)
class Alloc:
    """``alloc(x, n, i)``: step ``i`` (1-based) of commit ``n`` under right ``x`` (K3.1)."""

    x: int
    n: int
    i: int

    def sort_key(self) -> tuple[int, ...]:
        return (1, self.x, self.n, self.i)

    def to_json(self) -> JSON:
        return {"alloc": [self.x, self.n, self.i]}


ChannelName = Init | Alloc


def _index(v: JSON, least: int = 0) -> int:
    if not isinstance(v, int) or isinstance(v, bool) or v < least:
        raise ValueError(f"not an index: {v!r}")
    return v


def channel_from_json(value: JSON) -> ChannelName:
    if isinstance(value, dict) and set(value) == {"init"}:
        return Init(_index(value["init"]))
    if isinstance(value, dict) and set(value) == {"alloc"} and isinstance(value["alloc"], list) \
            and len(value["alloc"]) == 3:
        x, n, i = value["alloc"]
        return Alloc(_index(x), _index(n), _index(i, 1))
    raise ValueError(f"not a channel name: {value!r}")


@dataclass(frozen=True)
class Endpoint:
    chan: ChannelName
    sign: Sign

    def __post_init__(self) -> None:
        if self.sign not in ("+", "-"):
            raise ValueError(f"a sign is '+' or '-', not {self.sign!r}")

    @property
    def dual(self) -> Endpoint:
        return Endpoint(self.chan, "-" if self.sign == "+" else "+")

    def sort_key(self) -> tuple[Any, ...]:
        return (self.chan.sort_key(), 0 if self.sign == "+" else 1)

    def to_json(self) -> JSON:
        return {"chan": self.chan.to_json(), "sign": self.sign}

    @classmethod
    def from_json(cls, value: JSON) -> Endpoint:
        return cls(channel_from_json(value["chan"]), value["sign"])


def plus(chan: ChannelName) -> Endpoint:
    return Endpoint(chan, "+")


def minus(chan: ChannelName) -> Endpoint:
    return Endpoint(chan, "-")


@dataclass(frozen=True)
class View:
    """The data and the owned endpoints, each with its incoming payload (D2)."""

    data: Payload
    endpoints: Mapping[Endpoint, Payload] = field(default_factory=dict)

    def __post_init__(self) -> None:
        ordered = dict(sorted(self.endpoints.items(), key=lambda kv: kv[0].sort_key()))
        object.__setattr__(self, "endpoints", MappingProxyType(ordered))

    def __reduce__(self) -> tuple:  # pickled for process slots (sdk.md §6.2)
        return View, (self.data, dict(self.endpoints))

    def closed(self) -> bool:
        """Every endpoint's dual is in the view."""
        return all(p.dual in self.endpoints for p in self.endpoints)

    def owns(self, p: Endpoint) -> bool:
        return p in self.endpoints

    def names(self, chan: ChannelName) -> bool:
        return plus(chan) in self.endpoints or minus(chan) in self.endpoints

    def with_(self, *, data: Payload | None = None, endpoints: Mapping[Endpoint, Payload] | None = None) -> View:
        return View(self.data if data is None else data, self.endpoints if endpoints is None else endpoints)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, View) and self.data == other.data and dict(self.endpoints) == dict(other.endpoints)

    def __hash__(self) -> int:
        return hash((self.data, tuple(self.endpoints.items())))

    def to_json(self) -> JSON:
        return {
            "data": self.data.to_json(),
            "endpoints": [{"ep": p.to_json(), "incoming": h.to_json()} for p, h in self.endpoints.items()],
        }

    @classmethod
    def from_json(cls, value: JSON) -> View:
        endpoints: dict[Endpoint, Payload] = {}
        for entry in value["endpoints"]:
            p = Endpoint.from_json(entry["ep"])
            if p in endpoints:
                raise ValueError(f"an endpoint listed twice: {entry['ep']!r}")
            endpoints[p] = Payload.from_json(entry["incoming"])
        return cls(Payload.from_json(value["data"]), endpoints)


# ---- local steps (D3; api.md §2.3) ---------------------------------------------------------------


@dataclass(frozen=True)
class Comp:
    data: Payload

    def to_json(self) -> JSON:
        return {"op": "comp", "data": self.data.to_json()}


@dataclass(frozen=True)
class Write:
    ep: Endpoint
    rest: Payload
    value: Payload

    def to_json(self) -> JSON:
        return {"op": "write", "ep": self.ep.to_json(), "rest": self.rest.to_json(), "value": self.value.to_json()}


@dataclass(frozen=True)
class Read:
    ep: Endpoint
    rest: Payload
    value: Payload

    def to_json(self) -> JSON:
        return {"op": "read", "ep": self.ep.to_json(), "rest": self.rest.to_json(), "value": self.value.to_json()}


@dataclass(frozen=True)
class Spawn:
    init: Payload
    chan: ChannelName
    sign: Sign = "+"

    def to_json(self) -> JSON:
        return {"op": "spawn", "init": self.init.to_json(), "chan": self.chan.to_json(), "sign": self.sign}


@dataclass(frozen=True)
class Dup:
    via: Endpoint
    chan: ChannelName
    sign: Sign = "+"

    def to_json(self) -> JSON:
        return {"op": "dup", "via": self.via.to_json(), "chan": self.chan.to_json(), "sign": self.sign}


@dataclass(frozen=True)
class Xfer:
    ep: Endpoint
    via: Endpoint

    def to_json(self) -> JSON:
        return {"op": "xfer", "ep": self.ep.to_json(), "via": self.via.to_json()}


@dataclass(frozen=True)
class Close:
    chan: ChannelName

    def to_json(self) -> JSON:
        return {"op": "close", "chan": self.chan.to_json()}


@dataclass(frozen=True)
class Term:
    def to_json(self) -> JSON:
        return {"op": "term"}


Step = Comp | Write | Read | Spawn | Dup | Xfer | Close | Term


def step_from_json(value: JSON) -> Step:
    op = value["op"]
    p = Payload.from_json
    e = Endpoint.from_json
    if op == "comp":
        return Comp(p(value["data"]))
    if op == "write":
        return Write(e(value["ep"]), p(value["rest"]), p(value["value"]))
    if op == "read":
        return Read(e(value["ep"]), p(value["rest"]), p(value["value"]))
    if op == "spawn":
        return Spawn(p(value["init"]), channel_from_json(value["chan"]), value["sign"])
    if op == "dup":
        return Dup(e(value["via"]), channel_from_json(value["chan"]), value["sign"])
    if op == "xfer":
        return Xfer(e(value["ep"]), e(value["via"]))
    if op == "close":
        return Close(channel_from_json(value["chan"]))
    if op == "term":
        return Term()
    raise ValueError(f"not a local step: {value!r}")


# ---- rights and results ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Right:
    """A right ``(worker, x, n, Λ, j)`` as a Worker holds it (D1): ``view`` is the view the next
    commit is checked against, ``observed_at`` the journal length at observation."""

    executor: str
    worker: str
    x: int
    n: int
    view: View
    observed_at: int

    def ref(self) -> JSON:
        return {"executor": self.executor, "right": self.x}


@dataclass(frozen=True)
class CommitResult:
    record: int
    generation: int
    right: Right | None  # the right after the commit; None if it ended with term
    inputs_ignored: tuple[int, ...] = ()

    @property
    def ended(self) -> bool:
        return self.right is None


@dataclass(frozen=True)
class Outcome:
    """A commit's outcome (api.md §3.5): ``applied``, ``rolled_back``, ``not_applied`` or
    ``beyond_retention`` (the answer needs history a forget deleted: known once, no longer
    answerable, never "not applied"; the activation is over and the commit is not resent)."""

    status: Literal["applied", "rolled_back", "not_applied", "beyond_retention"]
    record: int | None = None
    generation: int | None = None
    possible: bool | None = None
    horizon: int | None = None

    @classmethod
    def from_json(cls, value: JSON) -> Outcome:
        return cls(value["status"], value.get("record"), value.get("generation"), value.get("possible"),
                   value.get("horizon"))


@dataclass(frozen=True)
class RightSummary:
    executor: str
    x: int
    n: int
    lease_expires_ms: int | None = None

    @classmethod
    def from_json(cls, value: JSON) -> RightSummary:
        return cls(value["executor"], value["right"], value["n"], value.get("lease_expires_ms"))


@dataclass(frozen=True)
class Input:
    """A pending external input of an exposed executor (api.md §3.6)."""

    id: int
    body: bytes
    submitted_ms: int

    @classmethod
    def from_json(cls, value: JSON) -> Input:
        return cls(value["id"], unb64(value["input"]), value["submitted_ms"])
