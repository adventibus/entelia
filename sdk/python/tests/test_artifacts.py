"""The package standard's rules (worker-package.md §9, ``entelia.artifacts``): a replacement reads every state its
executors may hold, not only the last version's; a wheel's digest is of its files as they are, checked against
their record; the artifact itself is named by its bytes."""

from __future__ import annotations

import base64
import hashlib
import zipfile
from pathlib import Path

import pytest

from entelia import artifacts


def manifest(version: str, state: tuple[int, int, int], types: tuple[str, ...] = ("acme.thing",)) -> dict:
    v, lo, hi = state
    return {"metadata": {"name": "acme/thing", "version": version},
            "programs": [{"type": t, "entrypoint": "acme:Thing", "state": {"version": v, "accepts": [lo, hi]}} for t in types]}


def test_a_chain_of_compatible_steps_cannot_strand_an_early_state():
    """1 → 2 and 2 → 3 each look compatible, but an executor that has not run since 1.0.0 still holds state 1:
    the entry's ``states`` keep it, so 3.0.0, which reads only 2 and 3, is refused (C-01)."""
    v1, v2, v3 = manifest("1.0.0", (1, 1, 1)), manifest("2.0.0", (2, 1, 2)), manifest("3.0.0", (3, 2, 3))
    e1 = artifacts.entry(v1, "d1")
    assert e1["states"] == {"acme.thing": [1]}
    assert artifacts.incompatible(e1, v2) is None
    e2 = artifacts.successor(e1, artifacts.entry(v2, "d2"))
    assert e2["types"] == {"acme.thing": 2} and e2["states"] == {"acme.thing": [1, 2]}
    assert artifacts.incompatible(e2, v3) == "type acme.thing: state version 1 not accepted (2..3)"
    v3b = manifest("3.0.0", (3, 1, 3))
    assert artifacts.incompatible(e2, v3b) is None
    assert artifacts.successor(e2, artifacts.entry(v3b, "d3"))["states"] == {"acme.thing": [1, 2, 3]}


def test_a_record_without_its_state_versions_is_refused_not_guessed():
    old = {"name": "acme/thing", "version": "1.0.0", "digest": "d", "types": {"acme.thing": 1}}
    assert artifacts.incompatible(old, manifest("2.0.0", (1, 1, 1))) == \
        "its record names no state versions (an earlier record format: record it again)"


def test_a_replacement_keeps_every_type_and_is_the_same_package():
    e = artifacts.entry(manifest("1.0.0", (1, 1, 1), ("a.x", "a.y")), "d")
    assert artifacts.incompatible(e, manifest("2.0.0", (1, 1, 1), ("a.x",))) == "type a.y removed"
    other = manifest("2.0.0", (1, 1, 1), ("a.x", "a.y"))
    other["metadata"]["name"] = "acme/other"
    assert artifacts.incompatible(e, other) == "another package"


def wheel(path: Path, files: dict[str, bytes], record: dict[str, bytes] | None = None) -> Path:
    """A wheel of ``files``; its RECORD hashes ``record`` (default: the files themselves)."""
    def b64(data: bytes) -> str:
        return base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode()
    lines = [f"{n},sha256={b64(d)},{len(d)}" for n, d in (record or files).items()]
    with zipfile.ZipFile(path, "w") as z:
        for n, d in files.items():
            z.writestr(n, d)
        z.writestr("acme-1.0.0.dist-info/RECORD", "\n".join([*lines, "acme-1.0.0.dist-info/RECORD,,"]) + "\n")
    return path


def test_a_wheel_digest_is_of_its_files_as_they_are(tmp_path):
    """A file changed under an unchanged RECORD, or a file the RECORD does not name, is refused (C-06); the
    artifact's own identity is the sha256 of its bytes."""
    good = {"acme/__init__.py": b"X = 1\n", "acme/entelia.yaml": b"kind: WorkerPackage\n"}
    w = wheel(tmp_path / "acme-1.0.0-py3-none-any.whl", good)
    (tmp_path / "again").mkdir()
    same = wheel(tmp_path / "again" / "acme-1.0.0-py3-none-any.whl", good)
    assert artifacts.wheel_digest(w) == artifacts.wheel_digest(same)    # the files name it, not the archive
    tampered = wheel(tmp_path / "c-acme-1.0.0-py3-none-any.whl", {**good, "acme/__init__.py": b"X = 2\n"}, record=good)
    with pytest.raises(artifacts.ArtifactError, match="acme/__init__.py differs from its record"):
        artifacts.wheel_digest(tampered, "acme")
    extra = wheel(tmp_path / "d-acme-1.0.0-py3-none-any.whl", {**good, "acme/evil.py": b"import os\n"}, record=good)
    with pytest.raises(artifacts.ArtifactError, match="files not in its record"):
        artifacts.wheel_digest(extra, "acme")
    assert artifacts.file_digest(w) == hashlib.sha256(w.read_bytes()).hexdigest()
