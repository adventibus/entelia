"""Test A (no SEL): a third-party package installed and hosted by ``entelia.host``, used by a client through the
External API only, its Workers killed and replaced, updated to a compatible version, refused an incompatible one,
uninstalled and installed again; the state is kept throughout and every transition is checked by the oracle.

The package's code is never imported here: it runs only in the environment the host makes for it."""

from __future__ import annotations

import os
import shutil
import signal
import subprocess
import time
from pathlib import Path
from types import SimpleNamespace

import pytest
from entelia import codec
from entelia.host import Host, HostError

from client import Tally

HERE = Path(__file__).resolve().parent
NAME = "example/tally"


def m0() -> dict:
    """The system definition: one desk, exposed as ``tally``. An operator's input, not part of the package."""
    from base64 import b64encode
    data = codec.typed("tally.desk", {"counters": {}, "totals": {}, "waiting": [], "owed": []})
    return {"executors": [{"id": 0, "data": [{"msg": b64encode(m).decode(), "count": c} for m, c in data.items()]}],
            "channels": [], "exposure": {"tally": 0}}


def build(out: Path, version: str, counter_state: str = "{version: 1, accepts: [1, 1]}") -> Path:
    """The package at ``version``: the project copied and its version (and the counter's state versions) set."""
    src = out / f"src-{version}"
    shutil.copytree(HERE, src, ignore=shutil.ignore_patterns("__pycache__", "test_*.py", "conftest.py", "client.py"))
    for f in (src / "pyproject.toml", src / "src/tally/entelia.yaml", src / "src/tally/__init__.py"):
        f.write_text(f.read_text().replace("1.0.0", version))
    y = src / "src/tally/entelia.yaml"
    lines = y.read_text().splitlines()
    i = lines.index('    entrypoint: "tally:Counter"')
    lines[i + 1] = f"    state: {counter_state}"
    y.write_text("\n".join(lines) + "\n")
    subprocess.run(["uv", "build", "--quiet", "--wheel", "-o", str(out), str(src)], check=True, capture_output=True)
    return next(out.glob(f"tally-{version}-*.whl"))


@pytest.fixture(scope="module")
def wheels(tmp_path_factory):
    out = tmp_path_factory.mktemp("wheels")
    subprocess.run(["uv", "build", "--quiet", "--wheel", "-o", str(out), str(HERE.parents[1] / "sdk" / "python")],
                   check=True, capture_output=True)
    return SimpleNamespace(sdk=next(out.glob("entelia-*.whl")), v1=build(out, "1.0.0"), v2=build(out, "2.0.0"),
                           v3=build(out, "3.0.0", "{version: 2, accepts: [2, 2]}"))


def until(what, cond, host: Host, timeout: float = 90.0):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        host.supervise()                    # the host's job: Workers that died are started again
        got = cond()
        if got:
            return got
        time.sleep(0.2)
    raise AssertionError(f"timed out: {what}")


def test_a_package_hosted_without_sel(start_server, wheels, tmp_path):
    server = start_server(m0())
    server.external("tally")                # the alias's token, as an operator gives it to the client
    client = Tally(server.url, "tally-token", hooks=server.hooks)
    host = Host(tmp_path / "host", server.url, server.token("admin.token"), sdk=wheels.sdk)
    config = {"lease_ms": 2000, "max_activations": 4}
    expected: dict[str, int] = {}
    asked: list[str] = []

    def add(key: str, counter: str, n: int) -> int:
        expected[counter] = expected.get(counter, 0) + n
        asked.append(key)
        return client.add(key, counter, n)

    def answered() -> bool:
        a = client.answers()
        return all(k in a for k in asked)

    try:
        # install and run: two Workers of the package, under a credential limited to its types
        installed = host.install(wheels.v1)
        assert installed["current"]["types"] == {"tally.desk": 1, "tally.counter": 1}
        host.start(NAME, workers=2, config=config)
        for k in range(12):
            add(f"a{k}", ["red", "green", "blue"][k % 3], k + 1)
        until("first answers", answered, host)
        assert client.totals() == expected
        assert {client.answers()[k]["by"] for k in asked} == {"1.0.0"}

        # every Worker killed as the inputs come: only the host's restart lets the work go on; nothing committed
        # is lost, nothing is counted twice
        for k in range(12, 24):
            add(f"a{k}", ["red", "green", "blue", "gold"][k % 4], k)
        for victim in host.processes(NAME):
            os.killpg(victim.pid, signal.SIGKILL)
        until("answers after a Worker died", answered, host)
        assert client.totals() == expected
        assert all(client.answers()[k]["total"] <= expected[client.answers()[k]["counter"]] for k in asked)

        # a compatible version: the old credential is disabled (its rights revoked), the new Workers go on
        old = host.catalog()[NAME]["credential"]
        host.update(wheels.v2)
        now = host.catalog()[NAME]
        assert now["current"]["version"] == "2.0.0" and now["credential"] != old and now["status"] == "running"
        assert old not in {c["name"] for c in host.admin.worker_credentials()["credentials"] if c["state"] == "enabled"}
        later = len(asked)
        for k in range(6):
            add(f"b{k}", ["red", "violet"][k % 2], 10)
        until("answers from the new version", answered, host)
        assert client.totals() == expected
        assert {client.answers()[k]["by"] for k in asked[later:]} == {"2.0.0"}

        # an incompatible one is refused, and nothing changes
        with pytest.raises(HostError, match="tally.counter: state version 1 not accepted"):
            host.update(wheels.v3)
        assert host.catalog()[NAME]["current"]["version"] == "2.0.0"

        # uninstalled: its executors wait, nothing is lost; installed again, they go on
        host.uninstall(NAME)
        waiting = [add(f"c{k}", "red", 1) for k in range(3)]
        time.sleep(3)
        assert {client.status(i) for i in waiting} == {"pending"}
        assert host.restore_problems(["tally.desk", "tally.counter"]) == ["type tally.counter: no installed package",
                                                                          "type tally.desk: no installed package"]
        host.install(wheels.v2)
        host.start(NAME, workers=1, config=config)
        until("answers after installing again", answered, host)
        assert {client.status(i) for i in waiting} == {"committed"}
        assert client.totals() == expected
        assert host.restore_problems(["tally.desk", "tally.counter"]) == []
        assert [h["version"] for h in host.catalog()[NAME]["history"]] == ["1.0.0", "2.0.0", "2.0.0"]
    finally:
        host.close()


def test_the_host_refuses_what_is_not_a_compatible_package(wheels, tmp_path):
    """Refusals change nothing: an artifact that is no Worker Package, a second install, an update of what is not
    installed, and an incompatible replacement."""
    host = Host(tmp_path / "host", "http://127.0.0.1:9", "unused", sdk=wheels.sdk)
    with pytest.raises(HostError, match="not a Worker Package"):
        host.install(wheels.sdk)
    with pytest.raises(HostError, match="not installed"):
        host.update(wheels.v2)
    host.install(wheels.v1)
    with pytest.raises(HostError, match="installed already"):
        host.install(wheels.v2)
    with pytest.raises(HostError, match="state version 1 not accepted"):
        host.update(wheels.v3)
    assert host.catalog()[NAME]["current"]["version"] == "1.0.0" and host.catalog()[NAME]["status"] == "installed"
    assert sorted(p.name for p in (tmp_path / "host" / "envs").iterdir()) == ["example.tally@1.0.0"]
