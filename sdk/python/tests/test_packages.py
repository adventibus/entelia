"""Executor packages (sdk.md §9): packages declared by distribution metadata on ``sys.path`` (no
install), found by entry point, checked, and hosted by ``entelia-worker`` against a real server."""

from __future__ import annotations

import base64
import os
import subprocess
import sys
import textwrap
import time
from pathlib import Path

import pytest

from entelia import codec, packages

COUNTER = '''
from entelia import codec


def counter(type_):
    class Counter:
        type = type_

        def run(self, act):
            while not act.ended and not act.stopping:
                _, x = act.state
                if x["count"] >= x["limit"]:
                    act.rest()
                    return
                ex = act.execution()
                ex.comp(codec.typed(type_, {**x, "count": x["count"] + 1}))
                act.commit(ex)
    return Counter
'''


def data(type_: str) -> list[dict[str, object]]:
    return [{"msg": base64.b64encode(m).decode(), "count": c}
            for m, c in codec.typed(type_, {"count": 0, "limit": 3}).items()]


def write_package(root: Path, module: str, name: str, programs: dict[str, str], *, provides=(), requires=(),
                  worker: str | None = None, entry_points: dict[str, str] | None = None, code: str = "") -> None:
    """A package ``module`` with its manifest, and a distribution declaring its entry points."""
    pkg = root / module
    pkg.mkdir()
    (pkg / "__init__.py").write_text(COUNTER + "".join(
        f"\n{v.split(':')[1]} = counter({t!r})\n" for t, v in programs.items()) + textwrap.dedent(code))
    runtime = f'{{language: python, worker: "{worker}"}}' if worker else "{language: python}"
    (pkg / "entelia.yaml").write_text(textwrap.dedent(f"""\
        apiVersion: entelia.adventibus.com/v1
        kind: ExecutorPackage
        metadata: {{name: {name}, version: 0.1.0}}
        programs: [{", ".join(f'{{type: {t}, entrypoint: "{v}"}}' for t, v in programs.items())}]
        provides: [{", ".join(provides)}]
        requires: [{", ".join(requires)}]
        runtime: {runtime}
        """))
    dist = root / f"{module}-0.1.0.dist-info"
    dist.mkdir()
    (dist / "METADATA").write_text(f"Metadata-Version: 2.1\nName: {module}\nVersion: 0.1.0\n")
    eps = entry_points if entry_points is not None else programs
    (dist / "entry_points.txt").write_text("[entelia.programs]\n" + "".join(f"{t} = {v}\n" for t, v in eps.items()))


FACTORY = '''
from pathlib import Path


def runtime(engine, token, programs, config, **kw):
    """A Worker runtime a manifest names: records that it ran, then runs the SDK's Worker."""
    Path(config["marker"]).write_text(",".join(p.type for p in programs))
    from entelia.worker import Worker
    return Worker(engine, programs, token=token, **kw)
'''


@pytest.fixture
def site(tmp_path, monkeypatch):
    root = tmp_path / "site"
    root.mkdir()
    monkeypatch.syspath_prepend(str(root))
    monkeypatch.setattr(packages, "_classes", {})
    yield root
    for m in [m for m in sys.modules if m.startswith("pkg_")]:
        del sys.modules[m]


def two_packages(site: Path) -> None:
    write_package(site, "pkg_a", "test/a", {"t.a": "pkg_a:A"}, provides=["a/v1"])
    write_package(site, "pkg_b", "test/b", {"t.b": "pkg_b:B"}, requires=["a/v1"],
                  worker="pkg_b:runtime", code=FACTORY)


def test_installed_packages_are_found_by_their_entry_points(site):
    two_packages(site)
    found = packages.installed()
    assert {"test/a", "test/b"} <= set(found)
    assert found["test/a"].programs == {"t.a": "pkg_a:A"} and found["test/a"].provides == ["a/v1"]
    assert found["test/b"].requires == ["a/v1"] and found["test/b"].worker == "pkg_b:runtime"
    assert packages.program("t.b").type == "t.b"
    assert packages.installed_type("t.a").type == "t.a" and packages.installed_type("t.none") is None
    hosting = packages.hosted(["test/a"])
    assert [p.type for p in hosting.programs] == ["t.a"] and hosting.worker is None


def test_inconsistent_packages_are_refused(site):
    two_packages(site)
    with pytest.raises(packages.PackageError, match="not installed: test/z"):
        packages.hosted(["test/z"])
    with pytest.raises(packages.PackageError, match="different Worker runtimes"):
        packages.hosted(["test/a", "test/b"])
    write_package(site, "pkg_c", "test/c", {"t.c": "pkg_c:C"}, requires=["missing/v1"])
    with pytest.raises(packages.PackageError, match="requires missing/v1"):
        packages.hosted(["test/c"])
    write_package(site, "pkg_d", "test/d", {"t.d": "pkg_d:D"}, entry_points={"t.d": "pkg_d:D", "t.e": "pkg_d:D"})
    with pytest.raises(packages.PackageError, match="differ from entry points"):
        packages.installed()


def test_entelia_worker_hosts_only_its_packages(site, start_server, tmp_path):
    two_packages(site)
    m0 = {"executors": [{"id": k, "data": data(t)}
                        for k, t in enumerate(["t.a", "t.b"])], "channels": [], "exposure": {}}
    server = start_server(m0)
    cfg = tmp_path / "config.json"
    cfg.write_text(f'{{"marker": "{tmp_path / "marker"}", "lease_ms": 2000, "wait_ms": 300}}')
    env = {**os.environ, "PYTHONPATH": os.pathsep.join([str(site), os.environ.get("PYTHONPATH", "")])}
    worker = subprocess.Popen([sys.executable, "-m", "entelia.worker_cli", "--packages", "test/b", server.url,
                               str(server.dir / "worker.token"), str(cfg), "wb"],
                              env=env, stdout=open(tmp_path / "wb.log", "wb"), stderr=subprocess.STDOUT)
    try:
        deadline = time.monotonic() + 30
        while len(server.recorder.commits()) < 3:
            assert worker.poll() is None, (tmp_path / "wb.log").read_text()
            assert time.monotonic() < deadline, (tmp_path / "wb.log").read_text()
            time.sleep(0.05)
    finally:
        worker.terminate()
        worker.wait(timeout=20)
    assert (tmp_path / "marker").read_text() == "t.b"  # the runtime the manifest names
    assert {a["executor"] for a in server.recorder.acquires()} == {"gen:1"}  # offered only t.b
    listed = subprocess.run([sys.executable, "-m", "entelia.worker_cli", "--list"], env=env,
                            capture_output=True, text=True, check=True).stdout
    assert "test/a 0.1.0: t.a" in listed and "test/b 0.1.0: t.b" in listed
