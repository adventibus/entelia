"""``State`` and ``Message``: records whose encoding is derived from their annotations (sdk.md §4.1)."""

from __future__ import annotations

import copy
import json
import dataclasses
import enum
import functools
import types
import typing
from typing import Any, ClassVar, cast

from . import codec
from .errors import ProgramError
from .wire import Endpoint, Payload

__all__ = ["NOT_DECODED", "Message", "State", "field", "to_payload"]


class NotDecoded(enum.Enum):
    NOT_DECODED = "NOT_DECODED"

    def __repr__(self) -> str:
        return "NOT_DECODED"


NOT_DECODED = NotDecoded.NOT_DECODED
"""What decoding returns for a value of another type. Out of band: ``None`` is a value like any other."""

field = dataclasses.field


# ---- schema-derived encoding (sdk.md §7.2) -------------------------------------------------------


class _Bad(Exception):
    """A value that is not of the declared type (encoding) or not its encoding (decoding)."""


class _Codec:
    def encode(self, v: Any) -> codec.Value:  # pragma: no cover — every codec overrides
        raise NotImplementedError

    def decode(self, v: codec.Value) -> Any:  # pragma: no cover
        raise NotImplementedError


class _Exact(_Codec):
    """``None``, ``bool``, ``int``, ``str``, ``bytes``: the value itself, of exactly that type."""

    def __init__(self, tp: type) -> None:
        self.tp = tp

    def encode(self, v: Any) -> codec.Value:
        if type(v) is not self.tp:
            raise _Bad(f"{v!r} is not {self.tp.__name__}")
        return v

    decode = encode


class _AnyValue(_Codec):
    """``Any``: a value of the codec's data model, unchanged."""

    def encode(self, v: Any) -> codec.Value:
        try:
            codec.check(v)
        except codec.EncodingError as e:
            raise _Bad(str(e)) from None
        return copy.deepcopy(v)

    def decode(self, v: codec.Value) -> Any:
        return v


class _List(_Codec):
    def __init__(self, item: _Codec, as_tuple: bool = False) -> None:
        self.item, self.as_tuple = item, as_tuple

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, tuple if self.as_tuple else list):
            raise _Bad(f"{v!r} is not a {'tuple' if self.as_tuple else 'list'}")
        return [self.item.encode(i) for i in v]

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, list):
            raise _Bad("not a list")
        items = [self.item.decode(i) for i in v]
        return tuple(items) if self.as_tuple else items


class _Tuple(_Codec):
    """``tuple[A, B, …]``: a list of exactly that many items."""

    def __init__(self, items: list[_Codec]) -> None:
        self.items = items

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, tuple) or len(v) != len(self.items):
            raise _Bad(f"{v!r} is not a {len(self.items)}-tuple")
        return [c.encode(i) for c, i in zip(self.items, v)]

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, list) or len(v) != len(self.items):
            raise _Bad(f"not a {len(self.items)}-item list")
        return tuple(c.decode(i) for c, i in zip(self.items, v))


class _Dict(_Codec):
    def __init__(self, value: _Codec) -> None:
        self.value = value

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, dict) or not all(isinstance(k, str) for k in v):
            raise _Bad(f"{v!r} is not a dict with text keys")
        return {k: self.value.encode(i) for k, i in v.items()}

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, dict):
            raise _Bad("not a map")
        return {k: self.value.decode(i) for k, i in v.items()}


class _IntKeys(_Codec):
    """``dict[int, V]``: a map whose keys are the integers in decimal, in their one usual form."""

    def __init__(self, value: _Codec) -> None:
        self.value = value

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, dict) or not all(type(k) is int for k in v):
            raise _Bad(f"{v!r} is not a dict with int keys")
        return {str(k): self.value.encode(i) for k, i in v.items()}

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, dict):
            raise _Bad("not a map")
        out = {}
        for k, i in v.items():
            try:
                n = int(k)
            except ValueError:
                raise _Bad(f"{k!r} is not an integer") from None
            if str(n) != k:
                raise _Bad(f"{k!r} is not the usual form of an integer")
            out[n] = self.value.decode(i)
        return dict(sorted(out.items()))


class _EndpointKeys(_Codec):
    """``dict[Endpoint, V]``: each key is the endpoint's JSON, keys sorted and without spaces."""

    @staticmethod
    def text(e: Endpoint) -> str:
        return json.dumps(e.to_json(), sort_keys=True, separators=(",", ":"))

    def __init__(self, value: _Codec) -> None:
        self.value = value

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, dict) or not all(isinstance(k, Endpoint) for k in v):
            raise _Bad(f"{v!r} is not a dict with Endpoint keys")
        return {self.text(k): self.value.encode(i) for k, i in v.items()}

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, dict):
            raise _Bad("not a map")
        out = {}
        for k, i in v.items():
            try:
                e = _Endpoint().decode(json.loads(k))
            except ValueError:
                raise _Bad(f"{k!r} is not an endpoint") from None
            if self.text(e) != k:
                raise _Bad(f"{k!r} is not the one encoding of an endpoint")
            out[e] = self.value.decode(i)
        return dict(sorted(out.items(), key=lambda kv: kv[0].sort_key()))


class _Set(_Codec):
    """``set[T]``: the list of its items, in the order of their encodings."""

    def __init__(self, item: _Codec) -> None:
        self.item = item

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, set):
            raise _Bad(f"{v!r} is not a set")
        return sorted((self.item.encode(i) for i in v), key=codec.encode)

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, list):
            raise _Bad("not a list")
        out = {self.item.decode(i) for i in v}
        if self.encode(out) != v:
            raise _Bad("not the one encoding of a set")
        return out


class _Union(_Codec):
    """``A | B | …``: encoded by the first alternative that accepts the value; decoded by the first
    alternative that accepts the encoding and gives the same encoding back."""

    def __init__(self, options: list[_Codec]) -> None:
        self.options = options

    def encode(self, v: Any) -> codec.Value:
        for o in self.options:
            try:
                return o.encode(v)
            except _Bad:
                continue
        raise _Bad(f"{v!r} matches no alternative")

    def decode(self, v: codec.Value) -> Any:
        for o in self.options:
            try:
                x = o.decode(v)
            except _Bad:
                continue
            if self.encode(x) == v:
                return x
        raise _Bad("matches no alternative")


class _Enum(_Codec):
    def __init__(self, tp: type[enum.Enum]) -> None:
        self.tp = tp

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, self.tp):
            raise _Bad(f"{v!r} is not a {self.tp.__name__}")
        return v.value

    def decode(self, v: codec.Value) -> Any:
        try:
            return self.tp(v)
        except (ValueError, TypeError):
            raise _Bad(f"not a {self.tp.__name__}") from None


class _Endpoint(_Codec):
    """An endpoint, as ``Endpoint.to_json()`` (``{"chan", "sign"}``): a name; it transfers nothing."""

    def encode(self, v: Any) -> codec.Value:
        if not isinstance(v, Endpoint):
            raise _Bad(f"{v!r} is not an Endpoint")
        return v.to_json()

    def decode(self, v: codec.Value) -> Any:
        try:
            e = Endpoint.from_json(v)
        except Exception:  # noqa: BLE001 — any malformed reference is "not an endpoint"
            raise _Bad("not an endpoint") from None
        if e.to_json() != v:
            raise _Bad("not the canonical form of an endpoint")
        return e


class _Record(_Codec):
    """A ``State`` or ``Message``: a map of its fields (and, for a message, its tag)."""

    def __init__(self, cls: Any) -> None:
        self.cls = cls

    def fields(self) -> dict[str, _Codec]:
        return self.cls._field_codecs()

    def encode(self, v: Any) -> codec.Value:
        if type(v) is not self.cls:
            raise _Bad(f"{v!r} is not a {self.cls.__name__}")
        omit = self.cls._omitted()
        out = {name: c.encode(getattr(v, name)) for name, c in self.fields().items()
               if name not in omit or getattr(v, name) != omit[name]}
        tag = self.cls._tag_entry()
        if tag is not None:
            out[tag[0]] = tag[1]
        return out

    def decode(self, v: codec.Value) -> Any:
        if not isinstance(v, dict):
            raise _Bad("not a map")
        fields = self.fields()
        tag = self.cls._tag_entry()
        keys = set(v)
        if tag is not None:
            if v.get(tag[0]) != tag[1]:
                raise _Bad("another tag")
            keys.discard(tag[0])
        if not keys <= set(fields):
            raise _Bad(f"unknown fields {sorted(keys - set(fields))}")
        required = {f.name for f in dataclasses.fields(self.cls)
                    if f.default is dataclasses.MISSING and f.default_factory is dataclasses.MISSING}
        omit = self.cls._omitted()
        if not self.cls._lenient and keys != set(fields) - (set(omit) - keys) or not required <= keys:
            raise _Bad("missing fields")
        out = self.cls(**{name: fields[name].decode(v[name]) for name in keys})
        if any(name in keys and getattr(out, name) == omit[name] for name in omit):
            raise _Bad("a defaulted field present with its default (not canonical)")
        return out


@functools.cache
def _codec_for(tp: Any) -> _Codec:
    if tp is Any:
        return _AnyValue()
    if tp is None or tp is type(None):
        return _Exact(type(None))
    if tp in (bool, int, str, bytes):
        return _Exact(tp)
    if tp is list:
        return _List(_AnyValue())
    if tp is dict:
        return _Dict(_AnyValue())
    if isinstance(tp, type) and issubclass(tp, enum.Enum):
        return _Enum(tp)
    if tp is Endpoint:
        return _Endpoint()
    if isinstance(tp, type) and issubclass(tp, _Record_Base):
        return _Record(tp)
    origin, args = typing.get_origin(tp), typing.get_args(tp)
    if origin is list:
        return _List(_codec_for(args[0]))
    if origin is set:
        return _Set(_codec_for(args[0]))
    if origin is dict:
        if args[0] is int:
            return _IntKeys(_codec_for(args[1]))
        if args[0] is Endpoint:
            return _EndpointKeys(_codec_for(args[1]))
        if args[0] is not str:
            raise TypeError(f"a dict state field needs text, int or Endpoint keys, not {args[0]!r}")
        return _Dict(_codec_for(args[1]))
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return _List(_codec_for(args[0]), as_tuple=True)
        return _Tuple([_codec_for(a) for a in args])
    if origin in (typing.Union, types.UnionType):
        # None first: an optional value encodes None as itself, never through another alternative
        ordered = sorted(args, key=lambda a: a is not type(None))
        return _Union([_codec_for(a) for a in ordered])
    raise TypeError(f"{tp!r} is not a supported state type (sdk.md §7.2)")


def value_schema(tp: Any) -> dict:
    """The schema of the encoded values of a supported state type, following its codec exactly
    (worker-package.md §5): JSON Schema keywords, with ``"type": "endpoint"`` (``{"chan", "sign"}``)
    and ``"type": "bytes"`` for the data model's own kinds; ``{}`` is any value."""
    if tp is Any:
        return {}
    if tp is None or tp is type(None):
        return {"type": "null"}
    simple = {bool: "boolean", int: "integer", str: "string", bytes: "bytes", list: "array", dict: "object"}
    if tp in simple:
        return {"type": simple[tp]}
    if isinstance(tp, type) and issubclass(tp, enum.Enum):
        return {"enum": [m.value for m in tp]}
    if tp is Endpoint:
        return {"type": "endpoint"}
    if isinstance(tp, type) and issubclass(tp, _Record_Base):
        props = tp.field_schemas()
        required = [f.name for f in dataclasses.fields(tp) if f.name not in tp._omitted()] if not tp._lenient else \
            [f.name for f in dataclasses.fields(tp)
             if f.default is dataclasses.MISSING and f.default_factory is dataclasses.MISSING]
        tag = tp._tag_entry()
        if tag is not None:
            props = {**props, tag[0]: {"enum": [tag[1]]}}
            required = [*required, tag[0]]
        return {"type": "object", "properties": props, "required": required, "additionalProperties": False}
    origin, args = typing.get_origin(tp), typing.get_args(tp)
    if origin is set:
        return {"type": "array", "items": value_schema(args[0]), "uniqueItems": True}
    if origin is list or (origin is tuple and len(args) == 2 and args[1] is Ellipsis):
        return {"type": "array", "items": value_schema(args[0])}
    if origin is tuple:
        return {"type": "array", "prefixItems": [value_schema(a) for a in args], "items": False}
    if origin is dict:
        return {"type": "object", "additionalProperties": value_schema(args[1])}
    if origin in (typing.Union, types.UnionType):
        return {"anyOf": [value_schema(a) for a in args]}
    raise TypeError(f"{tp!r} is not a supported state type (sdk.md §7.2)")


def _wrap_mutable_defaults(cls: type) -> None:
    """A list, dict, set or record default becomes a factory of a copy (each instance its own)."""
    for name in cls.__dict__.get("__annotations__", {}):
        default = cls.__dict__.get(name, dataclasses.MISSING)
        if isinstance(default, (list, dict, set)) or isinstance(default, _Record_Base):
            setattr(cls, name, dataclasses.field(default_factory=functools.partial(copy.deepcopy, default)))


@typing.dataclass_transform()  # so type checkers know the constructor of every subclass
class _Record_Base:
    """Common base of ``State`` and ``Message``."""

    if typing.TYPE_CHECKING:
        __dataclass_fields__: ClassVar[dict[str, Any]]
    _lenient: ClassVar[bool] = False

    def __init_subclass__(cls, **kw: Any) -> None:
        super().__init_subclass__(**kw)
        _wrap_mutable_defaults(cls)
        dataclasses.dataclass(cls)

    @classmethod
    def _field_codecs(cls) -> dict[str, _Codec]:
        cached = cls.__dict__.get("_codecs")
        if cached is None:
            hints = typing.get_type_hints(cls)
            cached = {f.name: _codec_for(hints[f.name]) for f in dataclasses.fields(cls)}
            setattr(cls, "_codecs", cached)
        return cached

    @classmethod
    def _tag_entry(cls) -> tuple[str, str] | None:
        return None

    @classmethod
    def _omitted(cls) -> dict[str, Any]:
        """The fields encoded only when they differ from their default, with their defaults."""
        names = getattr(cls, "omit_defaults", ())
        if not names:
            return {}
        cached = cls.__dict__.get("_omitted_defaults")
        if cached is None:
            fs = {f.name: f for f in dataclasses.fields(cls)}
            unknown = [n for n in names if n not in fs]
            if unknown:
                raise TypeError(f"{cls.__name__}.omit_defaults names no field: {unknown}")
            cached = {n: fs[n].default if fs[n].default is not dataclasses.MISSING else cast(Any, fs[n]).default_factory()
                      for n in names}
            setattr(cls, "_omitted_defaults", cached)
        return cached

    @classmethod
    def field_schemas(cls) -> dict[str, dict]:
        """Each field's ``value_schema``: what its encoded value may be."""
        hints = typing.get_type_hints(cls)
        return {f.name: value_schema(hints[f.name]) for f in dataclasses.fields(cls)}

    @classmethod
    def decode_fields(cls, values: dict[str, codec.Value]) -> dict[str, Any]:
        """Some of the fields, each decoded from its encoded value."""
        codecs = cls._field_codecs()
        if unknown := sorted(set(values) - set(codecs)):
            raise ProgramError(f"{cls.__name__}: not fields of it: {unknown}")
        try:
            return {k: codecs[k].decode(v) for k, v in values.items()}
        except _Bad as e:
            raise ProgramError(f"{cls.__name__}: {e}") from None

    def to_value(self) -> codec.Value:
        """The value of the codec's data model this record encodes to."""
        try:
            return _Record(type(self)).encode(self)
        except _Bad as e:
            raise ProgramError(f"{type(self).__name__}: {e}") from None

    @classmethod
    def from_value(cls, v: codec.Value) -> Any:
        """The record ``v`` encodes, or ``NOT_DECODED``."""
        try:
            return _Record(cls).decode(v)
        except (_Bad, TypeError):
            return NOT_DECODED


class State(_Record_Base):
    """A program's state ``x``: a dataclass of supported field types (sdk.md §7.2). Its encoding is
    the map of its fields, decoded strictly: exactly these fields, each of its type.

    ``omit_defaults`` names fields encoded only when they differ from their default (each needs
    one): absent, a field decodes to its default; present with its default, the encoding is not
    canonical and is refused. A library's bookkeeping fields so stay out of the encoding of every
    initial state, and so out of a package's initialization descriptor (worker-package.md §5).
    ``complete`` fills them in for an observer."""

    omit_defaults: ClassVar[tuple[str, ...]] = ()
    def __setattr__(self, name: str, value: Any) -> None:
        """A field that is not declared is not encoded, so it would be lost: an error. In an activation the
        state is bound to its program's control field (``_control_field``, set by the SDK on the instance:
        which field it is belongs to the program, not to this class), and only ``ctx.enter`` changes that."""
        if name not in self.__dataclass_fields__ and name != "_control_open" and not hasattr(type(self), name):
            raise AttributeError(f"{type(self).__name__} has no field {name!r}")
        if name == self.__dict__.get("_control_field") and "_control_open" not in self.__dict__:
            raise AttributeError(f"{name!r} is the control state: ctx.enter(...) changes it")
        super().__setattr__(name, value)

    @classmethod
    def complete(cls, value: dict[str, codec.Value]) -> dict[str, codec.Value]:
        """``value``, an encoded state as it is stored, with every field ``omit_defaults`` left out of
        it at its encoded default. For reading only: the result is not the state's encoding. The other
        fields are taken as they are, not checked."""
        codecs = cls._field_codecs()
        return {**{n: codecs[n].encode(copy.deepcopy(d)) for n, d in cls._omitted().items()}, **value}


class Message(_Record_Base):
    """A message: a dataclass whose encoding is the map of its fields plus its tag.

    ``class Add(Message, tag="add")``: the tag (default: the class name) under the key
    ``tag_key`` (default ``"type"``; set on a base class for a protocol, inherited). Decoding needs
    the tag and every field without a default; fields with a default may be absent; unknown fields
    make it another message."""

    _lenient = True
    _tag: ClassVar[str]
    _tag_key: ClassVar[str] = "type"

    def __init_subclass__(cls, tag: str | None = None, tag_key: str | None = None, **kw: Any) -> None:
        if tag_key is not None:
            cls._tag_key = tag_key
        cls._tag = tag if tag is not None else cls.__name__
        super().__init_subclass__(**kw)

    @classmethod
    def _tag_entry(cls) -> tuple[str, str] | None:
        return cls._tag_key, cls._tag

    def payload(self) -> Payload:
        """The payload holding this one message."""
        return Payload([codec.encode(self.to_value())])

    @classmethod
    def from_bytes(cls, m: bytes) -> Any:
        try:
            return cls.from_value(codec.decode(m))
        except codec.EncodingError:
            return NOT_DECODED


def to_payload(value: Any) -> Payload:
    """What ``TransitionContext.send`` writes: a ``Message``, a ``Payload``, raw ``bytes`` (one message),
    or a value of the codec's data model (one message, its encoding)."""
    if isinstance(value, Message):
        return value.payload()
    if isinstance(value, Payload):
        return value
    if isinstance(value, bytes):
        return Payload([value])
    try:
        return Payload([codec.encode(value)])
    except codec.EncodingError as e:
        raise ProgramError(f"not a message: {e}") from None
