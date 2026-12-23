"""A Worker Package's artifact and what may replace it (worker-package.md §9): language-neutral rules, realized
for Python wheels.

- **Digest.** The package's own files, as ``path,sha256=…`` lines (a wheel's RECORD format), sorted and hashed.
  From a wheel or from an installed package, every file is hashed again (from the archive, from disk) and must
  equal its RECORD entry, so the digest names the code that would run. It names the package's code only: its
  dependencies are not in it (they are its environment's, resolved at install). The artifact itself, every byte of
  the wheel, is named by ``file_digest``.
- **State version.** Each program's manifest entry may declare ``state: {version: N, accepts: [M, N]}``: the
  version of the states its code writes, and the range of versions it reads. Without it, version 1 and accepts
  ``[1, 1]``.
- **Compatible replacement.** A new version of a package may replace the installed one only if it keeps every
  type, and each type's ``accepts`` contains every state version its executors may hold (``states``: every
  version recorded, since an executor that has not run keeps an early version's state): existing states keep
  their meaning. What else a consumer requires of a replacement (its own protocol, its operations) it checks on top
  (``entelia_std.lock`` for SEL)."""

from __future__ import annotations

import base64
import hashlib
import importlib.metadata as md
import importlib.util
import zipfile
from pathlib import Path
from typing import Any

import yaml


class ArtifactError(Exception):
    """An artifact that is not a Worker Package, or an installed package whose files differ from its record."""


def _digest(lines: list[str]) -> str:
    return hashlib.sha256("\n".join(sorted(lines)).encode()).hexdigest()


def module_of(wheel: Path) -> str:
    """The top-level module of a wheel's distribution (its file name's first part, ``-`` as ``_``)."""
    return wheel.name.split("-")[0].replace("-", "_")


def wheel_digest(wheel: Path, module: str | None = None) -> str:
    """The digest of the package's own files in a wheel, each file hashed again and checked against RECORD."""
    module = module or module_of(wheel)
    with zipfile.ZipFile(wheel) as z:
        record = next((n for n in z.namelist() if n.endswith(".dist-info/RECORD")), None)
        if record is None:
            raise ArtifactError(f"{wheel.name}: no RECORD")
        lines = [ln for ln in z.read(record).decode().splitlines() if ln.startswith(f"{module}/") and ",sha256=" in ln]
        names = set(z.namelist())
        for ln in lines:
            path, recorded = ln.split(",")[0], ln.split(",sha256=")[1].split(",")[0]
            if path not in names or _b64sha(z.read(path)) != recorded:
                raise ArtifactError(f"{wheel.name}: {path} differs from its record")
        if unrecorded := sorted(n for n in names if n.startswith(f"{module}/") and not n.endswith("/")
                                and n not in {ln.split(",")[0] for ln in lines}):
            raise ArtifactError(f"{wheel.name}: files not in its record: {unrecorded[:5]}")
    return _digest([ln.rsplit(",", 1)[0] for ln in lines])


def wheel_manifest(wheel: Path) -> dict[str, Any]:
    """The package manifest a wheel carries (``<module>/entelia.yaml``), read without installing it."""
    module = module_of(wheel)
    with zipfile.ZipFile(wheel) as z:
        path = f"{module}/entelia.yaml"
        if path not in z.namelist():
            raise ArtifactError(f"{wheel.name}: not a Worker Package (no {path})")
        m = yaml.safe_load(z.read(path))
    if not isinstance(m, dict):
        raise ArtifactError(f"{wheel.name}: {path} is not a manifest")
    return m


def file_digest(path: Path) -> str:
    """The sha256 of an artifact's bytes: what a store keeps it by."""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def _b64sha(data: bytes) -> str:
    return base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode()


def installed_digest(module: str) -> str:
    """The digest of an installed package's files as they are on disk, each checked against its RECORD entry."""
    spec = importlib.util.find_spec(module)
    origin = Path(spec.origin).resolve() if spec is not None and spec.origin else None
    dists = [d for d in md.distributions()
             if any(str(f) == f"{module}/__init__.py" and Path(str(f.locate())).resolve() == origin for f in d.files or [])]
    if len(dists) != 1:  # the distribution whose record has the module that would be imported
        raise ArtifactError(f"{module}: not one installed distribution for {origin} ({[d.metadata['Name'] for d in dists]})")
    lines = []
    for f in dists[0].files or []:
        if not str(f).startswith(f"{module}/") or f.hash is None or f.hash.mode != "sha256":
            continue
        actual = base64.urlsafe_b64encode(hashlib.sha256(Path(str(f.locate())).read_bytes()).digest()).rstrip(b"=").decode()
        if actual != f.hash.value:
            raise ArtifactError(f"{module}: {f} differs from its record")
        lines.append(f"{f},sha256={actual}")
    return _digest(lines)


def state_version(program: dict) -> tuple[int, list[int]]:
    """A manifest program's ``(version, [lo, hi])``: the state version its code writes, and the ones it reads."""
    st = program.get("state")
    if not isinstance(st, dict):
        st = {}
    version = st.get("version", 1)
    accepts = st.get("accepts", [version, version])
    return version, accepts


def entry(manifest: dict, digest: str) -> dict:
    """What is recorded of an installed package: its name, version, digest, each type's state version, and
    ``states``: each type's state versions its executors may hold (this version's only, until ``successor``)."""
    types = {p["type"]: state_version(p)[0] for p in manifest.get("programs", [])}
    return {"name": manifest["metadata"]["name"], "version": str(manifest["metadata"]["version"]), "digest": digest,
            "types": types, "states": {t: [v] for t, v in types.items()}}


def incompatible(recorded: dict, new_manifest: dict) -> str | None:
    """Why ``new_manifest`` cannot replace the package ``recorded`` (an ``entry``); None if it can: it is the same
    package, keeps every type, and reads every state version its executors may hold (``recorded["states"]``: not
    only the last version's, since an executor that has not run since an earlier version still holds its state)."""
    if new_manifest.get("metadata", {}).get("name") != recorded["name"]:
        return "another package"
    if not isinstance(recorded.get("states"), dict):
        return "its record names no state versions (an earlier record format: record it again)"
    programs = {p["type"]: p for p in new_manifest.get("programs", [])}
    for t, held in recorded["states"].items():
        if t not in programs:
            return f"type {t} removed"
        lo, hi = state_version(programs[t])[1]
        if stranded := [v for v in held if not lo <= v <= hi]:
            return f"type {t}: state version {stranded[0]} not accepted ({lo}..{hi})"
    return None


def successor(recorded: dict, new: dict) -> dict:
    """The entry of ``new`` replacing ``recorded`` (checked by ``incompatible``): its ``states`` keep every version
    the executors may still hold. Committed states are never rewritten, so none is forgotten."""
    states = {t: sorted({*recorded["states"].get(t, []), *vs}) for t, vs in new["states"].items()}
    return {**new, "states": states}
