"""Worker packages, the Python realization (docs/spec/worker-package.md; sdk.md §9). A worker
package is the physical unit of extension: a Worker's implementation of some program types, with
what running it needs. Here it is an ordinary Python distribution: one entry point per type in the
group ``entelia.programs``, and the manifest ``entelia.yaml`` beside the package's module. Nothing
here lists programs and nothing here knows what they do.

Installing or hosting a package creates, registers, connects and terminates no executor:
executors and their ends exist only by commits of the logical system (worker-package.md §2).

- **Known** packages (``installed()``) are read from manifests without running any code: those
  installed with their code, and those present by their metadata only (``ENTELIA_CATALOG``).
- **Hosted** packages are those a Worker runs (``entelia-worker --packages``): only their code is
  loaded at start, and the Worker names their types in acquire.
- **Initialization** of another type: from its descriptor, a data file of its package, without
  its code (``initial_payload``, ``TransitionContext.spawn(type_name, …)``); a type without one is made
  only where its code is installed (``program(type)``).
- ``compatibility`` (``api``, ``sdk``) is checked; ``provides``/``requires`` (per package or per
  type) are logical: ``unmet(types)`` is a diagnostic, never a refusal.

Manifest (``apiVersion: entelia.adventibus.com/v1``, ``kind: WorkerPackage``)::

    metadata: {name: example/counter, version: 0.1.0}
    compatibility: {api: v1, sdk: ">=0.1"}   # the Engine API; this SDK's version range
    programs:
      - {type: example.counter, entrypoint: "example_counter:Counter",
         init: init/example.counter.json,     # optional: its initialization descriptor
         provides: [counter/v1], requires: []}   # optional: its own program contract
    provides: []             # interfaces every program of the package serves
    requires: []             # interfaces every program of the package calls
    permissions: []          # requested, not granted
    interop: {sel: v1}       # optional, read by its consumers (here: SEL), never by the SDK
    runtime: {language: python, worker: "module:factory"}   # worker: optional
"""

from __future__ import annotations

import importlib
import importlib.util
import json
import os
from dataclasses import dataclass
from importlib.metadata import entry_points
from pathlib import Path
from typing import TYPE_CHECKING, Any, Callable

import yaml

from . import initialization
from .initialization import InitError

if TYPE_CHECKING:
    from .raw import Executor

GROUP = "entelia.programs"
API_VERSION = "entelia.adventibus.com/v1"
KIND = "WorkerPackage"
ENGINE_APIS = ("v1",)  # the Engine API versions this SDK speaks
CATALOG = "ENTELIA_CATALOG"  # directories of packages present by their metadata only (os.pathsep)


class PackageError(Exception):
    """A manifest that is missing or invalid, disagrees with its entry points, or a package or type
    that is not installed."""


@dataclass(frozen=True)
class ProgramSpec:
    """A program type as its package's manifest declares it."""

    type: str
    entrypoint: str  # "module:Class": the execution implementation
    init: str | None  # the initialization descriptor's path in the package, if it has one
    provides: list[str]  # interfaces its executors serve (the package's and its own)
    requires: list[str]  # interfaces its executors call (the package's and its own)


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
    root: Path | None = None  # the directory of its manifest
    code: bool = True  # its implementation is installed here (False: its metadata only, a catalog entry)
    specs: tuple[ProgramSpec, ...] = ()


def _read(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise PackageError(f"{path.parent}: no entelia.yaml")
    m = yaml.safe_load(path.read_text())
    if not isinstance(m, dict) or m.get("apiVersion") != API_VERSION or m.get("kind") != KIND:
        raise PackageError(f"{path}: not a {KIND} manifest ({API_VERSION})")
    return m


def _root(module: str) -> Path:
    """The directory of a module's package, found without running its code."""
    spec = importlib.util.find_spec(module)
    if spec is None or not spec.submodule_search_locations:
        raise PackageError(f"{module}: not a package")
    return Path(next(iter(spec.submodule_search_locations)))


def _strings(v: Any, where: str) -> list[str]:
    if v is None:
        return []
    if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
        raise PackageError(f"{where}: a list of interface names")
    return list(v)


def _package(m: dict[str, Any], module: str, root: Path, code: bool) -> Package:
    """A manifest, validated."""
    meta = m.get("metadata") or {}
    name = meta.get("name")
    if not isinstance(name, str) or not name or not isinstance(meta.get("version"), str):
        raise PackageError(f"{root}: metadata needs a name and a version")
    _compatible(name, m, code)
    provides, requires = _strings(m.get("provides"), f"{name} provides"), _strings(m.get("requires"), f"{name} requires")
    specs = []
    for p in m.get("programs") or []:
        if not isinstance(p, dict) or not isinstance(p.get("type"), str) or not isinstance(p.get("entrypoint"), str):
            raise PackageError(f"{name}: a program is {{type, entrypoint, init?, provides?, requires?}}")
        init = p.get("init")
        if init is not None and not isinstance(init, str):
            raise PackageError(f"{name}: {p['type']}'s init is a path in the package")
        specs.append(ProgramSpec(p["type"], p["entrypoint"], init,
                                 sorted({*provides, *_strings(p.get("provides"), f"{p['type']} provides")}),
                                 sorted({*requires, *_strings(p.get("requires"), f"{p['type']} requires")})))
    if not specs:
        raise PackageError(f"{name}: no programs")
    worker = (m.get("runtime") or {}).get("worker")
    if worker is not None and not isinstance(worker, str):
        raise PackageError(f"{name}: runtime.worker is \"module:function\"")
    return Package(name, meta["version"], module, {sp.type: sp.entrypoint for sp in specs}, provides, requires,
                   worker, m, root, code, tuple(specs))


def validate(m: Any, module: str, where: str) -> Package:
    """A manifest read from somewhere else than an installed package (an artifact, ``where``), checked as a
    Worker checks it, its metadata only; ``PackageError`` if it is not one."""
    if not isinstance(m, dict) or m.get("apiVersion") != API_VERSION or m.get("kind") != KIND:
        raise PackageError(f"{where}: not a {KIND} manifest ({API_VERSION})")
    return _package(m, module, Path(where), code=False)


def _version(v: str) -> tuple[int, ...]:
    try:
        return tuple(int(x) for x in v.strip().split("."))
    except ValueError:
        raise PackageError(f"not a version: {v!r}") from None


def satisfies(version: str, spec: str) -> bool:
    """``version`` (dotted numbers) is in ``spec``, comma-separated clauses ``>=``, ``>``, ``<=``,
    ``<``, ``==``, ``!=`` (missing parts count as 0)."""
    def cmp(a: tuple[int, ...], b: tuple[int, ...]) -> int:
        n = max(len(a), len(b))
        a, b = a + (0,) * (n - len(a)), b + (0,) * (n - len(b))
        return (a > b) - (a < b)
    ops = {">=": lambda c: c >= 0, "<=": lambda c: c <= 0, "==": lambda c: c == 0, "!=": lambda c: c != 0,
           ">": lambda c: c > 0, "<": lambda c: c < 0}
    for clause in filter(None, (c.strip() for c in spec.split(","))):
        op = next((o for o in ops if clause.startswith(o)), None)
        if op is None:
            raise PackageError(f"not a version clause: {clause!r}")
        if not ops[op](cmp(_version(version), _version(clause[len(op):]))):
            return False
    return True


def _compatible(name: str, m: dict[str, Any], code: bool) -> None:
    """The manifest's ``compatibility`` holds here. Its format (``apiVersion``, already read) binds
    every reader; ``sdk`` binds only a Worker that has the package's code: one that reads only its
    metadata (``code=False``) builds states from descriptors, whatever SDK the package's Workers
    run. The Engine API binds both: the spawn goes to this Engine."""
    from . import __version__
    c = m.get("compatibility")
    if not isinstance(c, dict) or "api" not in c or not set(c) <= {"api", "sdk"}:
        raise PackageError(f"{name}: compatibility is {{api, sdk?}} (other interoperability goes in interop)")
    if code and "sdk" in c and not satisfies(__version__, str(c["sdk"])):
        raise PackageError(f"{name} needs SDK {c['sdk']}, this is {__version__}")
    if "api" in c and c["api"] not in ENGINE_APIS:
        raise PackageError(f"{name} needs Engine API {c['api']}, this SDK speaks {', '.join(ENGINE_APIS)}")


def installed() -> dict[str, Package]:
    """Every package known here by name, read from manifests only: those installed with their code
    (Python: a distribution's entry points in ``entelia.programs``, which must be exactly its
    manifest's programs), then those present by their metadata only (the directories in
    ``ENTELIA_CATALOG``; a package also installed with its code is that one). No type belongs to
    two packages."""
    by_module: dict[str, dict[str, str]] = {}
    for ep in entry_points(group=GROUP):
        by_module.setdefault(ep.value.split(":")[0].split(".")[0], {})[ep.name] = ep.value
    found: list[Package] = []
    for module, eps in sorted(by_module.items()):
        root = _root(module)
        pkg = _package(_read(root / "entelia.yaml"), module, root, True)
        if pkg.programs != eps:
            raise PackageError(f"{module}: manifest programs {pkg.programs} differ from entry points {eps}")
        found.append(pkg)
    for d in filter(None, os.environ.get(CATALOG, "").split(os.pathsep)):
        root = Path(d)
        m = _read(root / "entelia.yaml")
        pkg = _package(m, "", root, False)
        if any(p.name == pkg.name for p in found):
            continue
        found.append(pkg)
    packages: dict[str, Package] = {}
    owner: dict[str, str] = {}
    for pkg in found:
        if pkg.name in packages:
            raise PackageError(f"package {pkg.name} installed twice")
        for t in pkg.programs:
            if t in owner:
                raise PackageError(f"type {t} in both {owner[t]} and {pkg.name}")
            owner[t] = pkg.name
        packages[pkg.name] = pkg
    return packages


def spec(type_: str) -> tuple[Package, ProgramSpec]:
    """The package and manifest entry of a known type."""
    for p in installed().values():
        for sp in p.specs:
            if sp.type == type_:
                return p, sp
    raise PackageError(f"no installed package has the type {type_!r}")


def descriptor(type_: str) -> dict | None:
    """The type's initialization descriptor (worker-package.md §5), or ``None`` if it has none."""
    p, sp = spec(type_)
    if sp.init is None or p.root is None:
        return None
    path = p.root / sp.init
    if not path.is_file():
        raise PackageError(f"{p.name}: {type_}'s descriptor {sp.init} is not a file of the package")
    d = json.loads(path.read_text())
    try:
        initialization.check_descriptor(d, f"{p.name}: {sp.init}")
    except initialization.InitError as e:
        raise PackageError(str(e)) from None
    if d.get("type") != type_:
        raise PackageError(f"{p.name}: {sp.init} is not an initialization descriptor of {type_}")
    return d


def initial_payload(type_: str, params: dict[str, Any]) -> Any:
    """The typed initial state ``⟨τ, s⟩`` of ``type_`` for ``params`` (encoded field values): from
    its descriptor, without its code; else from its implementation's constructor
    (``initialization.programmatic``), which must then be installed here. ``InitError`` if
    refused."""
    try:
        d = descriptor(type_)
        if d is not None:
            return initialization.payload(d, params)
        return initialization.programmatic(program(type_), params)
    except InitError:
        raise
    except Exception as e:  # noqa: BLE001 — any refusal of the parameters or the type
        raise InitError(f"{type_}: {e}") from None


def load(value: str) -> Any:
    """The object an entry point ``"module:attr.attr"`` names."""
    module, _, attr = value.partition(":")
    obj: Any = importlib.import_module(module)
    for part in filter(None, attr.split(".")):
        obj = getattr(obj, part)
    return obj


_classes: dict[str, type[Executor]] = {}


def program(type_: str) -> type[Executor]:
    """The program class of an installed type (loaded once)."""
    if type_ not in _classes:
        p, sp = spec(type_)
        if not p.code:
            raise PackageError(f"{type_}: only the metadata of {p.name} is installed here, not its code")
        value = sp.entrypoint
        cls = load(value)
        if getattr(cls, "type", None) != type_:
            raise PackageError(f"{value}: its type is {getattr(cls, 'type', None)!r}, not {type_!r}")
        _classes[type_] = cls
    return _classes[type_]


def installed_type(type_: Any) -> type[Executor] | None:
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
    """The packages ``names`` (every installed one when ``None``), checked: installed, compatible,
    one Worker runtime. Only their code is loaded. Their ``requires`` are not checked here: another
    Worker, anywhere, may serve them (``unmet``)."""
    packages = installed()
    unknown = sorted(set(names or []) - set(packages))
    if unknown:
        raise PackageError(f"not installed: {', '.join(unknown)} (installed: {', '.join(sorted(packages))})")
    chosen = [packages[n] for n in (names if names is not None else sorted(n for n, p in packages.items() if p.code))]
    absent = [p.name for p in chosen if not p.code]
    if absent:
        raise PackageError(f"only the metadata of {', '.join(absent)} is installed here: a Worker needs the code")
    workers = {p.worker for p in chosen}
    if len(workers) > 1:
        raise PackageError(f"the packages name different Worker runtimes: {sorted(map(str, workers))}")
    return Hosting(chosen, [program(t)() for p in chosen for t in p.programs], next(iter(workers), None))


def unknown(types: list[str]) -> list[str]:
    """The ``types`` no package known here has (they may be installed elsewhere)."""
    known = {t for p in installed().values() for t in p.programs}
    return sorted(set(types) - known)


def unmet(types: list[str]) -> dict[str, list[str]]:
    """A diagnostic, never a refusal (worker-package.md §4): each interface that the known ``types``
    require and none of them provides, with the types requiring it. Such an interface may still be
    served by an executor outside them: one reached through an existing registry, a provider, or an
    end delivered later. Read from the manifests only."""
    want = set(types)
    used = [sp for p in installed().values() for sp in p.specs if sp.type in want]
    provided = {i for sp in used for i in sp.provides}
    out: dict[str, list[str]] = {}
    for sp in sorted(used, key=lambda sp: sp.type):
        for i in sp.requires:
            if i not in provided:
                out.setdefault(i, []).append(sp.type)
    return out


Factory = Callable[..., Any]
"""``factory(engine, token, programs, config, **worker_options)`` → an object with ``run()``."""


def default_worker(engine: str, token: str, programs: list[Any], config: dict[str, Any], **kw: Any) -> Any:
    """The SDK's ``Worker`` (``config`` is not used)."""
    from .worker import Worker
    return Worker(engine, programs, token=token, **kw)
