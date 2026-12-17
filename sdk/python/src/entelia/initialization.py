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
checked against its schema, then the whole parameter object (the defaults of ``state`` with the
given fields) against the optional ``"all"`` schema, for rules across fields.

**One schema checker, fail-closed** (``check``, ``check_schema``): descriptors and provider
policies use the same one. Its vocabulary is ``VOCABULARY`` — JSON Schema's ``type`` (with
``"endpoint"`` and ``"bytes"`` for the data model's own kinds), ``enum``, ``const``, ``anyOf``,
``oneOf``, ``allOf``, ``properties``, ``required``, ``additionalProperties``, ``items``,
``prefixItems``, ``minimum``, ``maximum``, ``minLength``, ``maxLength``, ``minItems``, ``maxItems``,
``pattern``, and the annotations ``title``, ``description``. A schema using any other keyword, at
any depth, is refused — when a descriptor is read, when a policy is configured, and when a value is
checked — never ignored.

Four checks stay apart: the schema says parameters are well formed; initiality is the program's
(below); whether a requester may choose them is a provider's policy; whether a backend can be
reached is the Worker's, at execution.

A schema check is not initiality. A descriptor is the package author's claim that every state it
builds from schema-valid parameters is initial (``is_initial`` and the invariant hold, and it
decodes and encodes back). The author's tests discharge that claim against the implementation
(``describe``, ``verify``). The Worker hosting the type decodes the state at every activation. A type
whose initial states cannot be described this way has no descriptor: only a creator with its code
makes it (programmatic initialization, e.g. a trusted provider whose Worker hosts or installs it).

**Programmatic initialization** (``programmatic``) calls the program's own constructor,
``construct(params)`` with the parameters as data-model values (by default ``initial(**params)``;
a typed program decodes each by its field's codec first); a program with required inputs needs no
default state. It must be deterministic and free of external effects (no backend call, no
resource creation, no clock or randomness): creating an external resource is the executor's
execution, under its Tool contract. The SDK computes it twice and refuses a construction whose
bytes differ; the result is checked initial, invariant-preserving and codec round-trip exact.

Endpoint parameters are the creator's to link (``InitLinked``): ``Transaction.spawn(type, f)`` gives
``f`` the child's own ends allocated in the commit, and ``f`` names them.
"""

from __future__ import annotations

import copy
import json
import re
from collections.abc import Iterable
from typing import Any

from . import codec
from .errors import ProgramError
from .rules import Predicate
from .standard import StandardExecutor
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


VOCABULARY = frozenset({
    "type", "enum", "const", "anyOf", "oneOf", "allOf", "properties", "required",
    "additionalProperties", "items", "prefixItems", "minimum", "maximum", "minLength", "maxLength",
    "minItems", "maxItems", "pattern", "title", "description"})
_SCHEMA_LISTS = ("anyOf", "oneOf", "allOf", "prefixItems")
_SIZES = ("minimum", "maximum", "minLength", "maxLength", "minItems", "maxItems")


def check_schema(schema: Any, where: str = "schema") -> None:
    """``schema`` is a schema of the checker's vocabulary, at every depth, or ``InitError``."""
    if isinstance(schema, bool):
        return
    if not isinstance(schema, dict):
        raise InitError(f"{where}: a schema is a map or a boolean")
    unknown = sorted(set(schema) - VOCABULARY)
    if unknown:
        raise InitError(f"{where}: unsupported schema keywords {unknown}")
    t = schema.get("type")
    for kind in ([t] if isinstance(t, str) else t if isinstance(t, list) else [None] if t is not None else []):
        if kind not in _KINDS and kind != "endpoint":
            raise InitError(f"{where}: unknown type {t!r}")
    for k in _SCHEMA_LISTS:
        if k in schema:
            if not isinstance(schema[k], list) or (k != "prefixItems" and not schema[k]):
                raise InitError(f"{where}.{k}: a non-empty list of schemas")
            for i, sub in enumerate(schema[k]):
                check_schema(sub, f"{where}.{k}[{i}]")
    for k in ("items", "additionalProperties"):
        if k in schema:
            check_schema(schema[k], f"{where}.{k}")
    if "properties" in schema:
        if not isinstance(schema["properties"], dict):
            raise InitError(f"{where}.properties: a map")
        for k, sub in schema["properties"].items():
            check_schema(sub, f"{where}.properties.{k}")
    if "required" in schema and not (isinstance(schema["required"], list)
                                     and all(isinstance(k, str) for k in schema["required"])):
        raise InitError(f"{where}.required: a list of names")
    if "enum" in schema and not isinstance(schema["enum"], list):
        raise InitError(f"{where}.enum: a list")
    for k in _SIZES:
        if k in schema and (not isinstance(schema[k], int) or isinstance(schema[k], bool)):
            raise InitError(f"{where}.{k}: an integer")
    if "pattern" in schema:
        try:
            re.compile(schema["pattern"])
        except (re.error, TypeError):
            raise InitError(f"{where}.pattern: not a regular expression") from None


def _matches(schema: Any, v: Any, where: str) -> bool:
    try:
        _check(schema, v, where)
        return True
    except InitError:
        return False


def check(schema: Any, v: Any, where: str = "value") -> None:
    """``v`` satisfies ``schema``, or ``InitError`` says where it does not. The whole schema is
    checked against the vocabulary first, at every depth (fail-closed): a part the value never
    reaches is refused as well."""
    check_schema(schema, f"{where} (schema)")
    _check(schema, v, where)


def _check(schema: Any, v: Any, where: str) -> None:
    if schema is True or schema == {}:
        return
    if schema is False:
        raise InitError(f"{where}: not allowed")
    if "anyOf" in schema and not any(_matches(o, v, where) for o in schema["anyOf"]):
        raise InitError(f"{where}: matches none of its alternatives")
    if "oneOf" in schema and sum(_matches(o, v, where) for o in schema["oneOf"]) != 1:
        raise InitError(f"{where}: does not match exactly one of its alternatives")
    for option in schema.get("allOf", []):
        _check(option, v, where)
    if "const" in schema and v != schema["const"]:
        raise InitError(f"{where}: not {schema['const']!r}")
    t = schema.get("type")
    for kind in ([t] if isinstance(t, str) else t or []):
        if (kind == "endpoint" and _endpoint(v)) or _KINDS.get(kind, lambda _: False)(v):
            break
    else:
        if t is not None:
            raise InitError(f"{where}: not {t}")
    if "enum" in schema and v not in schema["enum"]:
        raise InitError(f"{where}: not one of {schema['enum']}")
    if isinstance(v, int) and not isinstance(v, bool):
        if "minimum" in schema and v < schema["minimum"]:
            raise InitError(f"{where}: less than {schema['minimum']}")
        if "maximum" in schema and v > schema["maximum"]:
            raise InitError(f"{where}: more than {schema['maximum']}")
    if isinstance(v, str):
        if "maxLength" in schema and len(v) > schema["maxLength"]:
            raise InitError(f"{where}: longer than {schema['maxLength']}")
        if "minLength" in schema and len(v) < schema["minLength"]:
            raise InitError(f"{where}: shorter than {schema['minLength']}")
        if "pattern" in schema and re.search(schema["pattern"], v) is None:
            raise InitError(f"{where}: does not match {schema['pattern']!r}")
    if isinstance(v, list):
        if "maxItems" in schema and len(v) > schema["maxItems"]:
            raise InitError(f"{where}: more than {schema['maxItems']} items")
        if "minItems" in schema and len(v) < schema["minItems"]:
            raise InitError(f"{where}: fewer than {schema['minItems']} items")
        prefix = schema.get("prefixItems", [])
        for i, x in enumerate(v):
            _check(prefix[i] if i < len(prefix) else schema.get("items", {}), x, f"{where}[{i}]")
        if prefix and len(v) < len(prefix):
            raise InitError(f"{where}: fewer than {len(prefix)} items")
    if isinstance(v, dict) and not _endpoint(v):
        props = schema.get("properties", {})
        for k in schema.get("required", []):
            if k not in v:
                raise InitError(f"{where}: no {k!r}")
        for k, x in v.items():
            _check(props[k] if k in props else schema.get("additionalProperties", {}), x, f"{where}.{k}")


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
    if "all" in descriptor:  # rules across fields, over the complete parameter object
        whole = {k: descriptor["state"].get(k) for k in descriptor["params"] if k in descriptor["state"]}
        check(descriptor["all"], {**whole, **params}, "parameters")
    return {**copy.deepcopy(descriptor["state"]), **copy.deepcopy(params)}


def check_descriptor(descriptor: Any, where: str = "descriptor") -> None:
    """A descriptor's shape, and every schema in it within the vocabulary (when it is read)."""
    if not isinstance(descriptor, dict) or not {"type", "params", "state"} <= set(descriptor) \
            or not set(descriptor) <= {"type", "params", "public", "state", "all"} \
            or not isinstance(descriptor["params"], dict) or not isinstance(descriptor["state"], dict):
        raise InitError(f"{where}: a descriptor is {{type, params, state, public?, all?}}")
    for k, schema in descriptor["params"].items():
        check_schema(schema, f"{where}.params.{k}")
    for k, schema in (descriptor.get("public") or {}).items():
        check_schema(schema, f"{where}.public.{k}")
    if "all" in descriptor:
        check_schema(descriptor["all"], f"{where}.all")


def payload(descriptor: dict, params: dict[str, Any]) -> Payload:
    """The typed initial state ``⟨τ, s⟩`` a spawn copies."""
    return codec.typed(descriptor["type"], build(descriptor, params))


def describe(program: Any, params: dict[str, dict] | None = None) -> dict:
    """A descriptor for ``program`` (class or instance) whose initial state is the default one and whose parameters are ``params`` (field → schema; by default every
    field of its ``State``, with the schema its codec gives). For the package's build: written to
    the file its manifest names, checked by ``verify`` in its tests."""
    prog = program() if isinstance(program, type) else program
    decoded = codec.decode_typed(_initial(prog, {}))
    assert decoded is not None
    if params is None:
        params = prog.State.field_schemas()
    return {"type": prog.type, "params": params, "state": decoded[1]}


def unsettled(program: Any, params: Iterable[str]) -> list[Predicate]:
    """The predicates of ``program`` (a declared ``Program``, class or instance) that a descriptor
    with the parameters ``params`` does not settle: those that may read one of them. Every other
    predicate has the same value in all the states the descriptor builds, so ``is_initial`` and the
    invariant of the default state decide it. Of those returned, the author shows that the
    parameters' schemas make them hold, or the type has no descriptor."""
    prog = program() if isinstance(program, type) else program
    given = set(params)
    return [p for p in prog.predicates() if given and (p.reads is None or given & set(p.reads))]


def _initial(prog: Any, params: dict[str, Any]) -> Payload:
    """The initial data the implementation gives for ``params`` (encoded field values). Of a
    ``StandardExecutor``: its state with these fields and the defaults of the others, if ``check``
    takes it as initial. Of a declared ``Program``: its ``construct(params)``."""
    if not isinstance(prog, StandardExecutor):
        return prog.initial_state(prog.construct(params))[1]
    return prog.initial(prog.State(**prog.State.decode_fields(params)))


def programmatic(program: Any, params: dict[str, Any]) -> Payload:
    """The construction with the implementation (``_initial``), computed twice (the bytes must agree: deterministic), and checked initial
    (``is_initial``, the invariant, encoding back to the same bytes). ``InitError`` if refused."""
    prog = program() if isinstance(program, type) else program
    if not isinstance(params, dict):
        raise InitError("parameters are a map")
    try:
        first = _initial(prog, copy.deepcopy(params))
        again = _initial(prog, copy.deepcopy(params))
    except InitError:
        raise
    except NotImplementedError:
        raise InitError(f"{prog.type}: no initial-state constructor") from None
    except Exception as e:  # noqa: BLE001 — a constructor refusing its parameters refuses the spawn
        raise InitError(f"{prog.type}: {e}") from None
    if first != again:
        raise InitError(f"{prog.type}: its constructor is not deterministic")
    return first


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
