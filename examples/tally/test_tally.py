"""Test A (no SEL): a third-party package installed and hosted by ``entelia.host``, used by a client through the
External API only, its Workers killed and replaced, updated to a compatible version, refused an incompatible one,
uninstalled and installed again; the state is kept throughout and every transition is checked by the oracle.

The package's code is never imported here: it runs only in the environment the host makes for it."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path
from types import SimpleNamespace

import pytest
from entelia import codec
from entelia.client import AdminClient
from entelia.host import Host, HostError
from entelia.wire import Payload

from client import Tally

HERE = Path(__file__).resolve().parent
NAME = "example/tally"


def m0() -> dict:
    """The system definition: one desk, exposed as ``tally``. An operator's input, not part of the package."""
    from base64 import b64encode
    data = codec.typed("tally.desk", {"counters": {}, "totals": {}, "waiting": [], "owed": []})
    return {"executors": [{"id": 0, "data": [{"msg": b64encode(m).decode(), "count": c} for m, c in data.items()]}],
            "channels": [], "exposure": {"tally": 0}}


def build(out: Path, version: str, counter_state: str = "{version: 1, accepts: [1, 1]}", name: str = NAME,
          only: str | None = None) -> Path:
    """The package at ``version``, its counter's state versions as given; another ``name`` makes another package (the
    distribution named by its last part); ``only`` keeps that one type."""
    dist = name.split("/")[-1]
    src = out / f"src-{dist}-{version}"
    shutil.copytree(HERE, src, ignore=shutil.ignore_patterns("__pycache__", "test_*.py", "conftest.py", "client.py"))
    module = dist.replace("-", "_")                          # a distribution's module bears its name (artifacts.module_of)
    if module != "tally":
        (src / "src/tally").rename(src / "src" / module)
    types = {"tally.desk": (f"{module}:Desk", "{version: 1, accepts: [1, 1]}"),
             "tally.counter": (f"{module}:Counter", counter_state)}
    kept = {t: v for t, v in types.items() if only in (None, t)}
    (src / "src" / module / "entelia.yaml").write_text("\n".join([
        "apiVersion: entelia.adventibus.com/v1", "kind: WorkerPackage", f"metadata: {{name: {name}, version: {version}}}",
        'compatibility: {api: v1, sdk: ">=0.1"}', "programs:",
        *(f'  - type: {t}\n    entrypoint: "{e}"\n    state: {st}' for t, (e, st) in kept.items())]) + "\n")
    project = (src / "pyproject.toml").read_text().replace('name = "tally"', f'name = "{dist}"').replace("1.0.0", version)
    project = project.replace('"tally:', f'"{module}:').replace('"src/tally"', f'"src/{module}"')
    for t, (e, _) in types.items():
        if t not in kept:
            project = project.replace(f'"{t}" = "{e}"\n', "")
    (src / "pyproject.toml").write_text(project)
    init = src / "src" / module / "__init__.py"
    init.write_text(init.read_text().replace("1.0.0", version))
    subprocess.run(["uv", "build", "--quiet", "--wheel", "-o", str(out), str(src)], check=True, capture_output=True)
    return next(out.glob(f"{module}-{version}-*.whl"))


@pytest.fixture(scope="module")
def wheels(tmp_path_factory):
    out = tmp_path_factory.mktemp("wheels")
    subprocess.run(["uv", "build", "--quiet", "--wheel", "-o", str(out), str(HERE.parents[1] / "sdk" / "python")],
                   check=True, capture_output=True)
    return SimpleNamespace(sdk=next(out.glob("entelia-*.whl")), v1=build(out, "1.0.0"), v2=build(out, "2.0.0"),
                           v3=build(out, "3.0.0", "{version: 2, accepts: [2, 2]}"),
                           v21=build(out, "2.1.0", "{version: 2, accepts: [1, 2]}"),
                           desk1=build(out, "1.0.0", name="example/desk-only", only="tally.desk"),
                           desk2=build(out, "2.0.0", name="example/desk-only"),
                           counter1=build(out, "1.0.0", name="example/counter-only", only="tally.counter"))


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


def test_the_desk_keeps_a_counters_latest_total_whatever_order_its_replies_are_read_in(start_server, wheels, tmp_path):
    """A payload is a multiset, so the desk reads its counters' replies in no particular order. Here a counter
    answered ``z1`` (total 1) and then ``a2`` (total 2), and both replies (written on the counter's side, so the desk
    reads them) are waiting when the desk first runs:
    sorted by their bytes, ``a2`` comes first. The desk must record 2, the counter's latest total."""
    from base64 import b64encode

    def payload(p) -> list[dict]:
        return [{"msg": b64encode(m).decode(), "count": c} for m, c in p.items()]

    def reply(key: str, total: int) -> bytes:
        return json.dumps({"counter": "c", "key": key, "total": total}, sort_keys=True, separators=(",", ":")).encode()
    desk = {"counters": {"c": {"chan": {"init": 0}, "sign": "+"}}, "totals": {}, "waiting": ["z1", "a2"], "owed": []}
    replies = Payload([reply("z1", 1), reply("a2", 2)])
    server = start_server({
        "executors": [{"id": 0, "data": payload(codec.typed("tally.desk", desk))},
                      {"id": 1, "data": payload(codec.typed("tally.counter", {"count": 2}))}],
        "channels": [{"id": 0, "plus": {"owner": 0, "payload": []}, "minus": {"owner": 1, "payload": payload(replies)}}],
        "exposure": {"tally": 0}})
    server.external("tally")
    client = Tally(server.url, "tally-token", hooks=server.hooks)
    host = Host(tmp_path / "host", server.url, server.token("admin.token"), sdk=wheels.sdk)
    try:
        host.install(wheels.v1)
        host.start(NAME, workers=1, config={"lease_ms": 2000, "max_activations": 4})
        until("both replies posted", lambda: {"z1", "a2"} <= set(client.answers()), host)
        assert client.totals() == {"c": 2}
        assert {k: a["total"] for k, a in client.answers().items()} == {"z1": 1, "a2": 2}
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


def test_a_replacement_reads_every_state_a_version_left_and_takes_no_others_type(wheels, tmp_path):
    """A version must read the state of every version recorded, not only the last: executors that have not run since
    1.0.0 still hold its states. Installing again after an uninstall is a replacement too (the executors stayed).
    And no version may bring a type another installed package provides."""
    host = Host(tmp_path / "host", "http://127.0.0.1:9", "unused", sdk=wheels.sdk)
    host.install(wheels.v1)                                  # counter state 1
    host.update(wheels.v21)                                  # writes state 2, reads 1 and 2
    with pytest.raises(HostError, match=r"cannot replace 2.1.0: type tally.counter: state version 1 not accepted \(2..2\)"):
        host.update(wheels.v3)                               # reads 2 only: 1.0.0's states would be stranded
    host.uninstall(NAME)
    with pytest.raises(HostError, match=r"cannot replace 2.1.0: type tally.counter: state version 1 not accepted \(2..2\)"):
        host.install(wheels.v3)                              # the same, by uninstall and install
    assert host.catalog()[NAME]["status"] == "uninstalled"
    host.install(wheels.v21)
    assert [h["version"] for h in host.catalog()[NAME]["history"]] == ["1.0.0", "2.1.0", "2.1.0"]
    assert host.catalog()[NAME]["current"]["states"] == {"tally.desk": [1], "tally.counter": [1, 2]}

    other = Host(tmp_path / "other", "http://127.0.0.1:9", "unused", sdk=wheels.sdk)
    other.install(wheels.desk1)                              # tally.desk only
    other.install(wheels.counter1)                           # tally.counter only
    with pytest.raises(HostError, match=r"example/desk-only: types already of another package: \['tally.counter'\]"):
        other.update(wheels.desk2)                           # would take tally.counter from counter-only
    assert other.catalog()["example/desk-only"]["current"]["types"] == {"tally.desk": 1}
    other.uninstall("example/counter-only")                  # its executors stay: tally.counter is still its type
    with pytest.raises(HostError, match=r"types already of another package: \['tally.counter'\]"):
        other.update(wheels.desk2)
    host.close()
    other.close()


def test_one_host_per_home(wheels, tmp_path):
    host = Host(tmp_path / "host", "http://127.0.0.1:9", "unused", sdk=wheels.sdk)
    with pytest.raises(HostError, match="another host runs on this home"):
        Host(tmp_path / "host", "http://127.0.0.1:9", "unused", sdk=wheels.sdk)
    host.close()
    Host(tmp_path / "host", "http://127.0.0.1:9", "unused", sdk=wheels.sdk).close()


HOST_PROCESS = """
import json, sys, time
from pathlib import Path
from entelia.host import Host
home, url, admin, sdk, wheel = sys.argv[1:6]
host = Host(Path(home), url, admin, sdk=Path(sdk))
host.install(Path(wheel))
host.start("example/tally", workers=2, config={"lease_ms": 2000, "max_activations": 4})
Path(home, "pids.json").write_text(json.dumps([p.pid for p in host.processes("example/tally")]))
while True:
    host.supervise()
    time.sleep(0.2)
"""


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return Path(f"/proc/{pid}/stat").exists() and Path(f"/proc/{pid}/stat").read_text().split()[2] != "Z"


@pytest.mark.parametrize("first", ["supervise", "start", "uninstalling", "stop", "restored"])
def test_a_host_that_dies_leaves_no_worker_running_beside_the_next(start_server, wheels, tmp_path, first):
    """The host process is killed (SIGKILL); its Workers, in sessions of their own, live on. A new host on the same
    home fences them off (their credential disabled, their rights revoked) before its own start, and they exit by
    themselves; the work goes on from the committed state, nothing lost or counted twice. A credential the dead host
    made but had not recorded (only its token file is there) is disabled too. Whichever call of the new host comes
    first (``first``), everything is fenced off before it runs a Worker. ``uninstalling``: the host died uninstalling
    its last package (the status recorded, the credential not yet disabled), so no package is running; the new host's
    ``supervise`` fences it all the same, and starts nothing. ``stop``: the new host's first call stops the package;
    the dead host's Workers are fenced off too. ``restored``: the catalog names a credential the Engine does not know
    (its store restored from a backup taken before it was added); the new host fences the rest and goes on."""
    server = start_server(m0())
    server.external("tally")
    client = Tally(server.url, "tally-token", hooks=server.hooks)
    home = tmp_path / "host"
    dead = subprocess.Popen([sys.executable, "-c", HOST_PROCESS, str(home), server.url, server.token("admin.token"),
                              str(wheels.sdk), str(wheels.v1)])
    expected: dict[str, int] = {}
    asked: list[str] = []

    def add(key: str, counter: str, n: int) -> None:
        expected[counter] = expected.get(counter, 0) + n
        asked.append(key)
        client.add(key, counter, n)

    def answered() -> bool:
        a = client.answers()
        return all(k in a for k in asked)

    deadline = time.monotonic() + 180
    while not (home / "pids.json").exists():
        assert dead.poll() is None and time.monotonic() < deadline, "the first host did not start its Workers"
        time.sleep(0.2)
    orphans = json.loads((home / "pids.json").read_text())
    for k in range(6):
        add(f"a{k}", ["red", "green"][k % 2], k + 1)
    while not answered():
        assert time.monotonic() < deadline, "the first host's Workers did not answer"
        time.sleep(0.2)

    dead.kill()                                              # the host dies; its Workers do not
    dead.wait()
    assert all(alive(p) for p in orphans)
    old = json.loads((home / "host.json").read_text())[NAME]["credential"]
    # a credential the dead host had made, with its token file, but not yet recorded when it died
    stray = "pkg-stray@1"
    (home / "tokens" / f"{stray}.token").write_text("stray-secret")
    AdminClient(server.url, server.token("admin.token")).add_worker_credential(
        stray, hashlib.sha256(b"stray-secret").hexdigest(), ["tally.counter"])
    for k in range(6, 12):
        add(f"a{k}", ["red", "blue"][k % 2], k)

    if first in ("uninstalling", "restored"):
        record = json.loads((home / "host.json").read_text())
        if first == "uninstalling":                         # uninstall's first step, then the host died
            record[NAME]["status"] = "uninstalled"
        else:                                               # the old credential stays known by its token file only
            record[NAME]["credential"] = "pkg-lost-in-the-restore@1"
        (home / "host.json").write_text(json.dumps(record))
    host = Host(home, server.url, server.token("admin.token"), sdk=wheels.sdk)
    try:
        if first == "start":
            host.start(NAME, workers=2)
        elif first == "stop":
            host.stop(NAME)
        else:
            host.supervise()
        states = {c["name"]: c["state"] for c in host.admin.worker_credentials()["credentials"]}
        assert states[old] == states[stray] == "disabled"     # fenced by the first call, before anything else
        if first in ("uninstalling", "stop"):
            assert host.processes(NAME) == []
            until("the old Workers exited", lambda: not any(alive(p) for p in orphans), host)
            assert not (home / "tokens" / f"{stray}.token").exists() and not (home / "tokens" / f"{old}.token").exists()
            return
        until("answers under the new host", answered, host)
        new = host.catalog()[NAME]["credential"]
        assert new != old
        states = {c["name"]: c["state"] for c in host.admin.worker_credentials()["credentials"]}
        assert states[old] == "disabled" and states[new] == "enabled"
        assert states[stray] == "disabled" and not (home / "tokens" / f"{stray}.token").exists()
        until("the old Workers exited", lambda: not any(alive(p) for p in orphans), host)
        assert client.totals() == expected
        assert len(host.processes(NAME)) == 2 and not set(orphans) & {p.pid for p in host.processes(NAME)}
    finally:
        host.close()
        for p in orphans:
            if alive(p):
                os.killpg(p, signal.SIGKILL)
