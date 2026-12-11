"""Initialization of a program type without its code (docs/spec/worker-package.md §5).

A creator commits a spawn of a typed state ``⟨τ, s⟩``. Core needs ``s`` to be an initial state of
``τ`` (C9.3 clause 4, ``TypedInitialData``). SEL6 ``InitLinked`` needs the ends ``s`` names to be the
ones allocated in that commit. A Worker that does not have ``τ``'s code can still build ``s`` from
the type's **initialization descriptor**: a data file of its package (the manifest's
``programs[].init``), never code:

```json
{"type": "acme.echo",
 "params": {"text": {"type": "string"}},       // the public initialization parameters, by field
 "state": {"text": "", "ctr": 0, ...}}          // the committed initial state when none is given
```

The state is ``state`` with the given parameters' fields replaced (``build``). A parameter is
checked against its schema; the descriptor's schemas use JSON Schema keywords, with
``"type": "endpoint"`` and ``"type": "bytes"`` for the data model's own kinds.

A schema check is not initiality. A descriptor is the package author's claim that every state it
builds from schema-valid parameters is initial (``is_initial`` and the invariant hold, and it
decodes and encodes back). The author's tests discharge that claim against the implementation
(``describe``, ``verify``). The Worker hosting the type decodes the state at every activation. A type
whose initial states cannot be described this way has no descriptor: only a creator with its code
makes it (programmatic initialization, e.g. a trusted provider whose Worker hosts or installs it).

Endpoint parameters are the creator's to link (``InitLinked``): ``Transaction.spawn(type, f)`` gives
``f`` the child's own ends allocated in the commit, and ``f`` names them.
"""

from __future__ import annotations

import copy
import json
from typing import Any

from . import codec
from .errors import ProgramError
from .program import NOT_DECODED
from .wire import Endpoint, Payload


class InitError(ProgramError):
    """Parameters a type's initialization refuses, or a type that cannot be initialized here."""


_KINDS = {"null": lambda v: v is None, "boolean": lambda v: isinstance(v, bool),
          "integer": lambda v: isinstance(v, int) and not isinstance(v, bool), "string": lambda v: isinstance(v, str),
          "bytes": lambda v: isinstance(v, bytes), "array": lambda v: isinstance(v, list),
          "object": lambda v: isinstance(v, dict)}


def _endpoint(v: Any) -> bool:
    try:
        return isinstance(v, dict) and Endpoint.from_json(v).to_json() == v
    except Exception:  # noqa: BLE001 — any malformed reference is not an endpoint
        return False


def check(schema: Any, v: Any, where: str = "value") -> None:
    """``v`` satisfies ``schema``, or ``InitError`` says where it does not."""
    if schema is True or schema == {}:
        return
    if schema is False:
        raise InitError(f"{where}: not allowed")
    if "anyOf" in schema:
        for option in schema["anyOf"]:
            try:
                check(option, v, where)
                break
            except InitError:
                continue
        else:
            raise InitError(f"{where}: matches none of its alternatives")
    t = schema.get("type")
    for kind in ([t] if isinstance(t, str) else t or []):
        if (kind == "endpoint" and _endpoint(v)) or _KINDS.get(kind, lambda _: False)(v):
            break
    else:
        if t is not None:
            raise InitError(f"{where}: not {t}")
    if "enum" in schema and v not in schema["enum"]:
        raise InitError(f"{where}: not one of {schema['enum']}")
    if isinstance(v, str) and "maxLength" in schema and len(v) > schema["maxLength"]:
        raise InitError(f"{where}: longer than {schema['maxLength']}")
    if isinstance(v, list):
        prefix = schema.get("prefixItems", [])
        for i, x in enumerate(v):
            check(prefix[i] if i < len(prefix) else schema.get("items", {}), x, f"{where}[{i}]")
        if prefix and len(v) < len(prefix):
            raise InitError(f"{where}: fewer than {len(prefix)} items")
    if isinstance(v, dict) and not _endpoint(v):
        props = schema.get("properties", {})
        for k in schema.get("required", []):
            if k not in v:
                raise InitError(f"{where}: no {k!r}")
        for k, x in v.items():
            check(props[k] if k in props else schema.get("additionalProperties", {}), x, f"{where}.{k}")


def build(descriptor: dict, params: dict[str, Any]) -> codec.Value:
    """The initial state the descriptor gives for ``params`` (encoded field values)."""
    if not isinstance(params, dict):
        raise InitError("parameters are a map")
    unknown = sorted(set(params) - set(descriptor["params"]))
    if unknown:
        raise InitError(f"{descriptor['type']}: not initialization parameters: {unknown}")
    for k, v in params.items():
        try:
            codec.check(v)
        except codec.EncodingError as e:
            raise InitError(f"{k}: {e}") from None
        check(descriptor["params"][k], v, k)
    return {**copy.deepcopy(descriptor["state"]), **copy.deepcopy(params)}


def payload(descriptor: dict, params: dict[str, Any]) -> Payload:
    """The typed initial state ``⟨τ, s⟩`` a spawn copies."""
    return codec.typed(descriptor["type"], build(descriptor, params))


def describe(program: Any, params: dict[str, dict] | None = None) -> dict:
    """A descriptor for ``program`` (a Standard Program, class or instance) whose initial state is
    ``program.initial()`` and whose parameters are ``params`` (field → schema; by default every
    field of its ``State``, with the schema its codec gives). For the package's build: written to
    the file its manifest names, checked by ``verify`` in its tests."""
    prog = program() if isinstance(program, type) else program
    decoded = codec.decode_typed(prog.initial_state(prog.initial())[1])
    assert decoded is not None
    if params is None:
        params = prog.State.field_schemas()
    return {"type": prog.type, "params": params, "state": decoded[1]}


def programmatic(program: Any, params: dict[str, Any]) -> Payload:
    """The same construction with the implementation: ``program.initial()``'s state with the given
    fields, decoded by the program and checked initial (``is_initial``, the invariant, encoding
    back to the same bytes). ``InitError`` if refused."""
    prog = program() if isinstance(program, type) else program
    if not isinstance(params, dict):
        raise InitError("parameters are a map")
    decoded = codec.decode_typed(prog.initial_state(prog.initial())[1])
    assert decoded is not None
    unknown = sorted(set(params) - set(decoded[1]))
    if unknown:
        raise InitError(f"{prog.type}: not fields of its state: {unknown}")
    x = prog.decode({**decoded[1], **params})
    if x is NOT_DECODED:
        raise InitError(f"{prog.type}: not a state: {params!r}")
    return prog.initial_state(x)[1]


def verify(program: Any, descriptor: dict, samples: list[dict[str, Any]]) -> None:
    """For each sample of parameters: the descriptor's state is the one the implementation gives
    (``programmatic``) — so initial, satisfying the invariant, and byte-identical — or
    ``ProgramError``. Endpoint values in samples may be any well-formed reference."""
    prog = program() if isinstance(program, type) else program
    if descriptor.get("type") != prog.type:
        raise ProgramError(f"descriptor of {descriptor.get('type')!r} for {prog.type!r}")
    if describe(prog, descriptor["params"])["state"] != descriptor["state"]:
        raise ProgramError(f"{prog.type}: the descriptor's state is not the program's initial state")
    for sample in [{}, *samples]:
        mine = payload(descriptor, sample)
        theirs = programmatic(prog, sample)
        if mine != theirs:
            raise ProgramError(f"{prog.type}: for {sample!r} the descriptor gives another state than the program")


def dumps(descriptor: dict) -> str:
    """The descriptor file's text (stable, for a check that it is current)."""
    return json.dumps(descriptor, indent=1, sort_keys=True) + "\n"
