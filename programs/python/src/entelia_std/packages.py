"""Executor packages (docs/plans/platform-design.md §3): a package's manifest ``entelia.yaml`` sits
beside its module, and its programs are found through the entry point group ``entelia.programs``
(one entry per program type). Nothing here lists programs: what is installed is what the
environment's distributions declare.

- **Installed** packages are all those in the environment. Their programs are loaded, so that any
  installed type can be created by name (a Provider's ``prov``, a Registry's ``create``, a Session
  Provider's spawns): packages refer to each other's types by name, never by import.
- **Hosted** packages are those a Worker runs (``entelia-worker --packages``); the Worker names
  their types in acquire, so it is offered only executors of those types.
"""

from __future__ import annotations

import importlib.util
from dataclasses import dataclass
from importlib.metadata import entry_points
from pathlib import Path
from typing import Any

import yaml

from .base import TYPES

GROUP = "entelia.programs"
_loaded = False


class PackageError(Exception):
    """A manifest that is missing or disagrees with the package's entry points."""


@dataclass(frozen=True)
class Package:
    name: str  # entelia/<name>
    version: str
    module: str  # the top-level Python module
    programs: dict[str, str]  # type → entry point "module:Class"
    provides: list[str]
    requires: list[str]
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
    if not isinstance(m, dict) or m.get("apiVersion") != "entelia.io/v1" or m.get("kind") != "ExecutorPackage":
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
        meta = m.get("metadata", {})
        programs = {p["type"]: p["entrypoint"] for p in m.get("programs", [])}
        if programs != eps:
            raise PackageError(f"{module}: manifest programs {programs} differ from entry points {eps}")
        name = meta.get("name")
        if not isinstance(name, str) or name in packages:
            raise PackageError(f"{module}: bad or repeated package name {name!r}")
        for t in programs:
            if t in owner:
                raise PackageError(f"type {t} in both {owner[t]} and {name}")
            owner[t] = name
        packages[name] = Package(name, str(meta.get("version", "")), module, programs,
                                 list(m.get("provides", [])), list(m.get("requires", [])), m)
    return packages


def _load(value: str) -> type:
    module, _, attr = value.partition(":")
    obj: Any = importlib.import_module(module)
    for part in attr.split("."):
        obj = getattr(obj, part)
    return obj


def load_installed() -> dict[str, Package]:
    """Loads every installed package's programs (so their types can be created by name)."""
    packages = installed()
    for p in packages.values():
        for t, value in p.programs.items():
            cls = _load(value)
            if getattr(cls, "type", None) != t:
                raise PackageError(f"{value}: its type is {getattr(cls, 'type', None)!r}, not {t!r}")
    return packages


def hosted(names: list[str] | None = None) -> list[Any]:
    """Program instances for the packages ``names`` (all installed ones when ``None``), after
    loading every installed package. Each required interface must be provided by an installed
    package."""
    packages = load_installed()
    unknown = sorted(set(names or []) - set(packages))
    if unknown:
        raise PackageError(f"not installed: {', '.join(unknown)} (installed: {', '.join(sorted(packages))})")
    provided = {i for p in packages.values() for i in p.provides}
    chosen = [packages[n] for n in (names if names is not None else sorted(packages))]
    for p in chosen:
        missing = sorted(set(p.requires) - provided)
        if missing:
            raise PackageError(f"{p.name} requires {', '.join(missing)}, which no installed package provides")
    return [TYPES[t]() for p in chosen for t in p.programs]


def installed_type(type_: Any) -> type | None:
    """The program class of an installed type, or ``None``."""
    if not isinstance(type_, str):
        return None
    global _loaded
    if type_ not in TYPES and not _loaded:
        _loaded = True  # once per process: what is installed does not change while it runs
        try:
            load_installed()
        except PackageError:
            return None
    return TYPES.get(type_)


def program(type_: str) -> type:
    """The program class of an installed type; a type no installed package has is an error."""
    cls = installed_type(type_)
    if cls is None:
        raise PackageError(f"no installed package has the type {type_!r}")
    return cls
