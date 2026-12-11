"""Executor packages (docs/spec/sdk.md §9): programs distributed as ordinary Python distributions,
found through the entry point group ``entelia.programs`` and described by a manifest
``entelia.yaml`` beside the package's module. Nothing here lists programs and nothing here knows
what they do: what is installed is what the environment's distributions declare.

- **Installed** packages are every package in the environment. Their programs can be created by
  type name (``program(type)``), so packages refer to each other's types by name, never by import.
- **Hosted** packages are those a Worker runs (``entelia-worker --packages``). The Worker names
  their types in acquire, so it is offered only executors of those types.
- A manifest may name the **Worker runtime** its programs need (``runtime.worker``: a factory
  ``"module:function"``); packages hosted together must agree on it. Without one, the SDK's
  ``Worker`` runs them.

Manifest (``apiVersion: entelia.adventibus.com/v1``, ``kind: ExecutorPackage``)::

    metadata: {name: example/counter, version: 0.1.0}
    programs: [{type: example.counter, entrypoint: "example_counter:Counter"}]
    provides: [counter/v1]   # interfaces its programs serve
    requires: []             # interfaces they call: provided by some installed package
    permissions: []          # requested, not granted
    runtime: {language: python, worker: "module:factory"}   # worker: optional
"""

from __future__ import annotations

import importlib
import importlib.util
from dataclasses import dataclass
from importlib.metadata import entry_points
from pathlib import Path
from typing import Any, Callable

import yaml

GROUP = "entelia.programs"


class PackageError(Exception):
    """A manifest that is missing or invalid, disagrees with its entry points, or a package or type
    that is not installed."""


@dataclass(frozen=True)
class Package:
    name: str
    version: str
    module: str  # the top-level Python module
    programs: dict[str, str]  # type → entry point "module:Class"
    provides: list[str]
    requires: list[str]
    worker: str | None  # the Worker runtime factory, "module:function", if any
    manifest: dict[str, Any]


def _manifest(module: str) -> dict[str, Any]:
    """``entelia.yaml`` beside the module, read without running the module's code."""
    spec = importlib.util.find_spec(module)
    if spec is None or not spec.submodule_search_locations:
        raise PackageError(f"{module}: not a package")
    path = Path(next(iter(spec.submodule_search_locations))) / "entelia.yaml"
    if not path.is_file():
        raise PackageError(f"{module}: no entelia.yaml")
    m = yaml.safe_load(path.read_text())
    if not isinstance(m, dict) or m.get("apiVersion") != "entelia.adventibus.com/v1" or m.get("kind") != "ExecutorPackage":
        raise PackageError(f"{path}: not an ExecutorPackage manifest")
    return m


def installed() -> dict[str, Package]:
    """Every installed package by name, checked: its manifest's programs are exactly its entry
    points, and no type belongs to two packages."""
    by_module: dict[str, dict[str, str]] = {}
    for ep in entry_points(group=GROUP):
        by_module.setdefault(ep.value.split(":")[0].split(".")[0], {})[ep.name] = ep.value
    packages: dict[str, Package] = {}
    owner: dict[str, str] = {}
    for module, eps in sorted(by_module.items()):
        m = _manifest(module)
        meta = m.get("metadata") or {}
        programs = {p["type"]: p["entrypoint"] for p in m.get("programs") or []}
        if programs != eps:
            raise PackageError(f"{module}: manifest programs {programs} differ from entry points {eps}")
        name = meta.get("name")
        if not isinstance(name, str) or name in packages:
            raise PackageError(f"{module}: bad or repeated package name {name!r}")
        for t in programs:
            if t in owner:
                raise PackageError(f"type {t} in both {owner[t]} and {name}")
            owner[t] = name
        worker = (m.get("runtime") or {}).get("worker")
        packages[name] = Package(name, str(meta.get("version", "")), module, programs,
                                 list(m.get("provides") or []), list(m.get("requires") or []), worker, m)
    return packages


def load(value: str) -> Any:
    """The object an entry point ``"module:attr.attr"`` names."""
    module, _, attr = value.partition(":")
    obj: Any = importlib.import_module(module)
    for part in filter(None, attr.split(".")):
        obj = getattr(obj, part)
    return obj


_classes: dict[str, type] = {}


def program(type_: str) -> type:
    """The program class of an installed type (loaded once)."""
    if type_ not in _classes:
        value = next((p.programs[type_] for p in installed().values() if type_ in p.programs), None)
        if value is None:
            raise PackageError(f"no installed package has the type {type_!r}")
        cls = load(value)
        if getattr(cls, "type", None) != type_:
            raise PackageError(f"{value}: its type is {getattr(cls, 'type', None)!r}, not {type_!r}")
        _classes[type_] = cls
    return _classes[type_]


def installed_type(type_: Any) -> type | None:
    """The program class of an installed type, or ``None``."""
    try:
        return program(type_) if isinstance(type_, str) else None
    except PackageError:
        return None


@dataclass(frozen=True)
class Hosting:
    """What a Worker hosts: program instances, and the runtime factory their packages name."""

    packages: list[Package]
    programs: list[Any]
    worker: str | None


def hosted(names: list[str] | None = None) -> Hosting:
    """The packages ``names`` (every installed one when ``None``), checked: installed, their required
    interfaces provided by installed packages, one Worker runtime. Every installed type is loaded,
    so the hosted programs can create any of them by name."""
    packages = installed()
    unknown = sorted(set(names or []) - set(packages))
    if unknown:
        raise PackageError(f"not installed: {', '.join(unknown)} (installed: {', '.join(sorted(packages))})")
    provided = {i for p in packages.values() for i in p.provides}
    chosen = [packages[n] for n in (names if names is not None else sorted(packages))]
    for p in chosen:
        missing = sorted(set(p.requires) - provided)
        if missing:
            raise PackageError(f"{p.name} requires {', '.join(missing)}, which no installed package provides")
    workers = {p.worker for p in chosen}
    if len(workers) > 1:
        raise PackageError(f"the packages name different Worker runtimes: {sorted(map(str, workers))}")
    for t in (t for p in packages.values() for t in p.programs):
        program(t)
    return Hosting(chosen, [program(t)() for p in chosen for t in p.programs], next(iter(workers), None))


Factory = Callable[..., Any]
"""``factory(engine, token, programs, config, **worker_options)`` → an object with ``run()``."""


def default_worker(engine: str, token: str, programs: list[Any], config: dict[str, Any], **kw: Any) -> Any:
    """The SDK's ``Worker`` (``config`` is not used)."""
    from .worker import Worker
    return Worker(engine, programs, token=token, **kw)
