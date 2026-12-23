"""The Entelia test harness, a pytest plugin (``pytest_plugins = ["entelia.testing"]``; sdk.md §8):
a real ``entelia-server`` per test from an initial configuration, every client behind a recorder
(``recorder``) that logs the whole history, and that history checked on the oracle
(``oracle-check``) when the test ends; every server the test started must still ``verify``.

Binaries: ``ENTELIA_SERVER_BIN`` and ``ENTELIA_ORACLE_BIN``. Inside the ``entelia`` repository they
are built with cargo when unset.

Fixtures: ``start_server(m0, config, oracle=True)`` → ``Server``; ``server_bin``, ``oracle_bin``.
Hooks: functions in ``RESPONSE_HOOKS`` see every response of the clients a ``Server`` makes; a
failure they append to ``HOOK_FAILURES`` fails the test at teardown.
"""

from __future__ import annotations

import json
import os
import random
import signal
import socket
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

import httpx
import pytest

from entelia.client import AdminClient, EngineClient, ExternalClient
from entelia.execution import check
from entelia.wire import Alloc, Dup, Spawn, step_from_json
from entelia.errors import BeyondRetention, EnteliaError, TooLarge

ORACLE_TIMEOUT_S = 300  # the history check at teardown (a release build): seconds at most for the longest tests
# The oracle runs with at most ORACLE_MEM_MB of memory, so a runaway check fails its test instead
# of exhausting the host (measured: 330 MB for a 4 MB history, 620 MB for 65 MB; a looping test's
# 155 MB history took over 13 GB). A history over ORACLE_MAX_HISTORY_MB is not checked at all: the
# test fails at once, as one that records this much is looping. Both can be raised by environment
# variables of the same names. A test that records a long history on purpose declares its size
# with the marker ``oracle_history_mb(n)``; the memory cap still applies to it.
ORACLE_MAX_HISTORY_MB = int(os.environ.get("ORACLE_MAX_HISTORY_MB", "128"))
ORACLE_MEM_MB = int(os.environ.get("ORACLE_MEM_MB", "4096"))
_ORACLE_STACK_MB = 1024  # the checker thread's reserved stack (oracle-check.rs), counted by RLIMIT_AS
RESPONSE_HOOKS: list[Callable[[httpx.Response], None]] = []
HOOK_FAILURES: list[str] = []  # also failures a Worker thread caught: each test's teardown asserts none
ORACLE_CHECKS: list[dict[str, Any]] = []


def engine_repo() -> Path | None:
    """The ``entelia`` repository this SDK was installed from (editable), or the one the current
    directory is in, if any: where cargo can build the binaries."""
    for start in (Path(__file__).resolve(), Path.cwd().resolve()):
        for d in (start, *start.parents):
            if (d / "crates" / "entelia-server").is_dir() and (d / "Cargo.toml").is_file():
                return d
    return None


def _binary(env: str, package: str, bin_: str, release: bool) -> Path:
    if env in os.environ:
        return Path(os.environ[env])
    repo = engine_repo()
    if repo is None:
        pytest.fail(f"set {env}: no entelia repository here to build {bin_} from")
    subprocess.run(["cargo", "build", "-q", *(["--release"] if release else []), "-p", package, "--bin", bin_],
                   cwd=repo, check=True)
    return repo / "target" / ("release" if release else "debug") / bin_


# ---- the recorded history -------------------------------------------------------------------------


class Recorded:
    """The history the recorder (``recorder.py``) logged for one server, read back. Tests use it
    to see what the Workers sent; ``oracle-check`` checks all of it at the end of the test."""

    def __init__(self, path: Path) -> None:
        self.path = path

    def entries(self) -> list[dict[str, Any]]:
        """Requests joined with their answers, in the order they were sent."""
        lines = [json.loads(line) for line in self.path.read_text().splitlines()] if self.path.exists() else []
        sent = {e["id"]: e for e in lines if "send" in e}
        for e in lines:
            if "id" in e and "send" not in e:
                sent[e["id"]]["end"] = e
        return [sent[k] for k in sorted(sent)]

    def events(self) -> list[dict[str, Any]]:
        """Every acquire, commit and restore the server answered with success, in the order they
        were sent: ``{"acquire": …}``, ``{"commit": …}``, ``{"restore": …}``."""
        out = []
        for e in self.entries():
            req, end = e["send"], e.get("end", {})
            if end.get("status") != 200:
                continue
            body, answer = req["body"] or {}, end.get("answer") or {}
            if req["path"] == "/v1/engine/acquire":
                out.append({"acquire": {"executor": answer["executor"], "worker": body["worker"],
                                        "right": answer["right"], "view": answer["view"],
                                        "observed_at": answer["observed_at"]}})
            elif req["path"] == "/v1/engine/commit":
                out.append({"commit": {**{k: body[k] for k in ("executor", "worker", "right", "n", "steps")},
                                       "inputs": body.get("inputs", []), "record": answer["record"],
                                       "generation": answer["generation"],
                                       "view": None if answer.get("ended") else answer["view"]}})
            elif req["path"] == "/v1/admin/restore":
                out.append({"restore": {"prefix": body["prefix"], "generation": answer["generation"]}})
        return out

    def commits(self) -> list[dict[str, Any]]:
        return [e["commit"] for e in self.events() if "commit" in e]

    def acquires(self) -> list[dict[str, Any]]:
        return [e["acquire"] for e in self.events() if "acquire" in e]

    def lost(self) -> list[dict[str, Any]]:
        """Requests sent whose answer was lost or a 5xx: their outcome is settled afterwards."""
        return [e for e in self.entries()
                if "end" not in e or "error" in e["end"] and e["end"]["error"] != "not_sent"
                or e["end"].get("status", 0) >= 500]


@pytest.fixture(scope="session")
def oracle_bin() -> Path:
    return _binary("ENTELIA_ORACLE_BIN", "entelia-test-oracle", "oracle-check", release=True)


@pytest.fixture(scope="session")
def server_bin() -> Path:
    return _binary("ENTELIA_SERVER_BIN", "entelia-server", "entelia-server", release=False)


def compares_views(client: EngineClient) -> EngineClient:
    """After each commit of ``client``: the view in the Engine's answer has to be the one a Worker computes itself,
    which it goes on with when that answer is lost (worker.md §4.2)."""
    send = client.commit_body

    def commit_body(right: Any, body: bytes) -> Any:
        result = send(right, body)
        steps = [step_from_json(s) for s in json.loads(body)["steps"]]
        if all(s.chan == Alloc(right.x, right.n, i) for i, s in enumerate(steps, start=1) if isinstance(s, (Spawn, Dup))):
            mine, theirs = check(right.view, right.n, steps) if steps else right.view, result.right and result.right.view
            if mine != theirs:
                os.write(2, f"VIEWS DIFFER {right.executor} ({right.x}, {right.n}): {mine} / {theirs}\n".encode())
                raise AssertionError("the Engine's view after a commit is not the one the Worker computed")
            setattr(client, "views_compared", getattr(client, "views_compared", 0) + 1)
        return result
    client.commit_body = commit_body  # type: ignore[method-assign]
    return client


def free_port() -> int:
    """A port free now, below the range the system takes the ports of outgoing connections from
    (32768 and up on Linux, 49152 elsewhere): from that range, a client's connection could take it
    before the server listens."""
    while True:
        port = random.SystemRandom().randrange(10_000, 32_000)
        with socket.socket() as s:
            try:
                s.bind(("127.0.0.1", port))
            except OSError:
                continue
            return port


def ring(n: int, exposed: int = 0, data: list[bytes] | None = None) -> dict[str, Any]:
    """``M0`` (api.md §6): executors ``gen:0..n`` in a ring of channels; ``gen:k`` owns
    ``init(k)+`` and ``init(k−1)−``; the first ``exposed`` under aliases ``x0``, ``x1``, …"""
    import base64

    def p(m: bytes) -> list[dict[str, Any]]:
        return [{"msg": base64.b64encode(m).decode(), "count": 1}]

    return {
        "executors": [{"id": k, "data": p(data[k] if data else f"e{k}".encode())} for k in range(n)],
        "channels": [
            {"id": k, "plus": {"owner": k, "payload": []}, "minus": {"owner": (k + 1) % n, "payload": []}}
            for k in range(n)
        ],
        "exposure": {f"x{k}": k for k in range(exposed)},
    }


@dataclass
class Server:
    bin: Path
    dir: Path
    port: int
    process: subprocess.Popen[bytes] | None = None
    clients: list[Any] = field(default_factory=list)
    m0: dict[str, Any] = field(default_factory=dict)
    # With the oracle: every client goes through the recorder, which logs the whole history
    # (recorder.py), and ``oracle-check`` checks it when the test ends.
    recorder: Any = None  # ``Recorded``, once started
    recorder_port: int = 0
    recorder_control: int = 0
    recorder_process: subprocess.Popen[bytes] | None = None
    unleased_on_start: str = "revoke"
    # For the oracle's scope check (engine.md §18): the offer classifier, and the initial credentials' classes.
    classifier: str = "typed-state"
    credentials_file: Path | None = None
    # More servers over the same store (engine.md §10), each from its own ``server-<k>.toml``; the
    # recorder sends requests to all of them in turn.
    peer_ports: list[int] = field(default_factory=list)
    peer_processes: list[subprocess.Popen[bytes]] = field(default_factory=list)

    @property
    def hooks(self) -> list[Any]:
        return list(RESPONSE_HOOKS)

    @property
    def url(self) -> str:
        """Where clients connect: the recorder when there is one."""
        return f"http://127.0.0.1:{self.recorder_port or self.port}"

    @property
    def direct_url(self) -> str:
        """The server itself: for readiness and for settling facts after the run, never recorded."""
        return f"http://127.0.0.1:{self.port}"

    def mark(self, what: str) -> None:
        """A server outage boundary for the recorder (``hold`` / ``down`` / ``up``, recorder.py)."""
        if self.recorder is not None and self.recorder_process is not None and self.recorder_process.poll() is None:
            httpx.post(f"http://127.0.0.1:{self.recorder_control}/", json={"mark": what},
                       timeout=30).raise_for_status()

    def start_recorder(self) -> None:
        """The recorder on the ports it had (a restart: clients keep their URL), else on ports it
        binds itself (0) and reports in its ready file."""
        ready = Path(f"{self.recorder.path}.ready")
        ready.unlink(missing_ok=True)
        with open(self.dir / "recorder.err", "ab") as err:
            self.recorder_process = subprocess.Popen(
                [sys.executable, "-m", "entelia.testing.recorder", str(self.recorder_port),
                 str(self.recorder_control), ",".join([self.direct_url] + [f"http://127.0.0.1:{p}" for p in self.peer_ports]),
                 str(self.recorder.path)], stderr=err, stdout=err)
        deadline = time.monotonic() + 20
        while not ready.exists():
            assert self.recorder_process.poll() is None, (self.dir / "recorder.err").read_text()
            assert time.monotonic() < deadline, "the recorder did not start"
            time.sleep(0.02)
        self.recorder_port, self.recorder_control = (int(p) for p in ready.read_text().split())

    def stop_recorder(self) -> None:
        if self.recorder_process is not None and self.recorder_process.poll() is None:
            self.recorder_process.terminate()
            self.recorder_process.wait(timeout=20)

    def token(self, name: str) -> str:
        return (self.dir / name).read_text().strip()

    def _launch(self, config: str, port: int, log_name: str) -> subprocess.Popen[bytes]:
        with open(self.dir / log_name, "ab") as log:
            process = subprocess.Popen(
                [str(self.bin), "serve", "--config", config], cwd=self.dir, stderr=log, stdout=log
            )
        # Ready when this server answers with this store's admin token: a request another process
        # on the port would refuse.
        deadline = time.monotonic() + 20
        while True:
            try:
                headers = {"Authorization": f"Bearer {self.token('admin.token')}"}
                # (not the snapshot, which a long journal makes too large)
                if httpx.get(f"http://127.0.0.1:{port}/v1/admin/rights", headers=headers, timeout=1).status_code == 200:
                    return process
            except (httpx.TransportError, FileNotFoundError):
                pass
            if process.poll() is not None or time.monotonic() >= deadline:
                process.kill()
                process.wait()
                raise AssertionError(f"the server did not start: {(self.dir / log_name).read_text()}")
            time.sleep(0.02)

    def start(self) -> None:
        try:
            self.process = self._launch("server.toml", self.port, "server.log")
            self.peer_processes = []
            for k, port in enumerate(self.peer_ports, start=1):
                self.peer_processes.append(self._launch(f"server-{k}.toml", port, f"server-{k}.log"))
        except BaseException:
            self.stop(signal.SIGKILL)
            raise
        self.mark("up")

    def stop(self, sig: int = signal.SIGTERM) -> None:
        running = [p for p in [self.process, *self.peer_processes] if p is not None and p.poll() is None]
        if running:
            self.mark("hold")
            for process in running:
                process.send_signal(sig)
            for process in running:
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
                    raise AssertionError("the server did not stop within 20 s") from None
            self.mark("down")
        self.process, self.peer_processes = None, []

    def restart(self) -> None:
        self.stop()
        self.start()

    def engine(self, **kw: Any) -> EngineClient:
        c = EngineClient(self.url, self.token("worker.token"), hooks=self.hooks, **kw)
        self.clients.append(c)
        return c

    def admin(self, **kw: Any) -> AdminClient:
        c = AdminClient(self.url, self.token("admin.token"), hooks=self.hooks, **kw)
        self.clients.append(c)
        return c

    def external(self, alias: str) -> ExternalClient:
        """A client for ``alias``, whose token file is written here."""
        (self.dir / "aliases" / alias).write_text(f"{alias}-token")
        c = ExternalClient(self.url, f"{alias}-token", hooks=self.hooks)
        self.clients.append(c)
        return c


@pytest.fixture
def start_server(server_bin: Path, oracle_bin: Path, tmp_path: Path, request: pytest.FixtureRequest):
    """``start_server(m0, config, oracle=True)``: a new store from ``m0`` and a server over it.
    Config keys are ``"section.key"`` strings, e.g. ``{"scheduler.idle_offer_interval_ms": 500}``.
    With ``oracle`` (the default), the server runs behind the recorder and its history is checked
    when the test ends (verification.md §8b)."""
    servers: list[Server] = []
    HOOK_FAILURES.clear()
    declared = request.node.get_closest_marker("oracle_history_mb")
    max_history_mb = int(declared.args[0]) if declared else ORACLE_MAX_HISTORY_MB

    def start(m0: dict[str, Any], config: dict[str, Any] | None = None, *, oracle: bool = True,
              engines: int = 1) -> Server:
        d = tmp_path / f"server{len(servers)}"
        (d / "aliases").mkdir(parents=True)
        port = free_port()
        sections: dict[str, dict[str, Any]] = {
            "store": {"path": "state.db"},
            "server": {"listen": f"127.0.0.1:{port}"},
            "log": {"level": "info", "format": "text"},
        }
        for key, value in (config or {}).items():
            section, name = key.split(".")
            sections.setdefault(section, {})[name] = value
        def toml(listen: int) -> str:
            sections["server"]["listen"] = f"127.0.0.1:{listen}"
            lines = []
            for section, values in sections.items():
                lines.append(f"[{section}]")
                lines += [f"{k} = {json.dumps(v)}" for k, v in values.items()]
            return "\n".join(lines) + "\n"

        peer_ports = [free_port() for _ in range(engines - 1)]
        for k, peer in enumerate(peer_ports, start=1):
            (d / f"server-{k}.toml").write_text(toml(peer))
        (d / "server.toml").write_text(toml(port))
        (d / "m0.json").write_text(json.dumps(m0))
        subprocess.run([str(server_bin), "init", "--initial", "m0.json", "--config", "server.toml"],
                       cwd=d, check=True, capture_output=True)
        server = Server(server_bin, d, port, m0=m0, recorder=Recorded(d / "recorded.jsonl") if oracle else None,
                        unleased_on_start=str(sections.get("lease", {}).get("unleased_on_start", "revoke")),
                        classifier=str(sections.get("acquire", {}).get("classifier", "typed-state")),
                        credentials_file=(d / str(sections["server"]["worker_credentials_file"])
                                          if "worker_credentials_file" in sections["server"] else None),
                        peer_ports=peer_ports)
        servers.append(server)
        if oracle:
            server.start_recorder()
        server.start()
        return server

    yield start
    failures = []
    for server in servers:
        if server.recorder is not None:
            failures += check_history(server, oracle_bin, max_history_mb)
        for c in server.clients:
            c.close()
        try:
            server.stop()
        except AssertionError as e:
            failures.append(f"{server.dir.name}: {e}")
            continue
        finally:
            server.stop_recorder()
        # Every server this test started still verifies.
        if error := _verify(server):
            failures.append(f"{server.dir.name}: verify: {error}")
    failures += HOOK_FAILURES
    assert not failures, failures


def _verify(server: Server) -> str:
    """``entelia-server verify`` on the server's store: the error, or ``""``."""
    out = subprocess.run([str(server.bin), "verify", "--config", "server.toml"], cwd=server.dir,
                         capture_output=True, text=True, check=False)
    return out.stderr or f"exit {out.returncode}" if out.returncode != 0 else ""


class _NotChecked(Exception):
    """A part of the final state could not be obtained."""


def _outcomes(server: Server) -> dict[str, Any]:
    """The outcome of each commit whose answer was lost, asked of the server directly."""
    headers = {"Authorization": f"Bearer {server.token('worker.token')}"}
    outcomes = {}
    for e in server.recorder.lost():
        body = e["send"]["body"] or {}
        if e["send"]["path"] == "/v1/engine/commit" and "right" in body and "n" in body:
            key = f"{body['right']}/{body['n']}"
            answer = httpx.get(f"{server.direct_url}/v1/engine/commits/{key}", headers=headers, timeout=10)
            answer.raise_for_status()
            outcomes[key] = answer.json()
    return outcomes


def _long_final_state(server: Server) -> tuple[dict[str, Any], dict[str, int]]:
    """The final state of a history whose journal is too long for one snapshot, read through the
    recorder in parts the oracle checks: every record, by pages; then a forget of exactly the
    records read; then the snapshot, which carries everything else whole. Returns the outcomes
    and how many operations of each kind the oracle must have checked.

    What the forget deletes is used before it: the store is verified, and the outcomes are asked.
    Records committed meanwhile stay in the snapshot. After a restore meanwhile the records read
    are not the history any more: the forget refuses, and nothing is checked."""
    admin = server.admin(timeout=ORACLE_TIMEOUT_S)  # a forget replays the whole journal
    next_, pages, generation = 1, 0, None
    while True:
        pages += 1
        try:
            page = admin.journal(next_, 1000)
        except BeyondRetention as e:  # the test itself forgot; the oracle checks the horizon
            if pages > 1 or e.horizon is None:
                raise
            next_ = e.horizon + 1
            continue
        if generation not in (None, page["generation"]):
            raise _NotChecked("the journal was restored while it was read")
        generation = page["generation"]
        indices = [record["index"] for record in page["records"]]
        if indices != list(range(next_, next_ + len(indices))):
            raise _NotChecked(f"the journal page from record {next_} has the records {indices}")
        next_ += len(indices)
        if next_ > page["journal_length"]:
            break
        if not indices:
            raise _NotChecked(f"the journal page from record {next_} is empty")
    outcomes = _outcomes(server)
    if error := _verify(server):
        raise _NotChecked(f"verify: {error}")
    admin.forget(next_ - 1, generation)
    admin.snapshot()
    return outcomes, {"Journal": pages, "Forget": 1, "Snapshot": 1}


def check_history(server: Server, oracle_bin: Path, max_history_mb: int = ORACLE_MAX_HISTORY_MB) -> list[str]:
    """``oracle-check`` on the recorded history (verification.md §8). The final snapshot is taken
    through the recorder, so it is part of the history; of a journal too long for one snapshot it
    is read in parts (``_long_final_state``). Commits whose answer was lost are settled by their
    outcome, asked of the server directly. A failure and an inconclusive check both fail the test."""
    name = server.dir.name
    if server.process is None:
        return [f"{name}: oracle: the server is not running at the end of the test, so there is no final state"]
    try:
        try:
            server.admin().snapshot()
        except TooLarge:
            outcomes, checked = _long_final_state(server)
        else:
            outcomes, checked = _outcomes(server), {"Snapshot": 1}
    except _NotChecked as e:
        return [f"{name}: oracle: not checked: {e}"]
    except (EnteliaError, httpx.HTTPError) as e:
        return [f"{name}: oracle: the final state could not be read: {e}"]
    server.stop_recorder()  # the log is complete: nothing is in flight or written any more
    initial = json.loads(server.credentials_file.read_text())["credentials"] if server.credentials_file else []
    (server.dir / "facts.json").write_text(json.dumps({
        "outcomes": outcomes, "unleased_on_start": server.unleased_on_start, "classifier": server.classifier,
        "credentials": [c["name"] for c in initial],
        "credential_classes": {c["name"]: c.get("classes") for c in initial}}))
    (server.dir / "m0.check.json").write_text(json.dumps(server.m0))
    size_mb = Path(server.recorder.path).stat().st_size / 2**20
    if size_mb > max_history_mb:
        return [f"{name}: oracle: not checked: the history is {size_mb:.0f} MB, over {max_history_mb} MB "
                f"(ORACLE_MAX_HISTORY_MB, or the test's oracle_history_mb); a test that records this much "
                f"is probably looping"]
    return _run_oracle(server, oracle_bin, checked)


def _run_oracle(server: Server, oracle_bin: Path, checked: dict[str, int]) -> list[str]:
    """The verdict on the recorded history. A pass counts only if the oracle checked at least
    ``checked`` operations: an older ``oracle-check`` skips the kinds it does not know."""
    name = server.dir.name

    def limit() -> None:  # in the child, before exec: its address space, the checker's stack included
        import resource
        cap = (ORACLE_MEM_MB + _ORACLE_STACK_MB) * 2**20
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

    try:
        out = subprocess.run([str(oracle_bin), str(server.dir / "m0.check.json"), str(server.recorder.path),
                              str(server.dir / "facts.json")], capture_output=True, text=True, check=False,
                             timeout=ORACLE_TIMEOUT_S, preexec_fn=limit if os.name == "posix" else None)
    except subprocess.TimeoutExpired:
        return [f"{name}: oracle: inconclusive, no verdict within {ORACLE_TIMEOUT_S} s"]
    if out.returncode != 0 and not out.stdout.strip():
        return [f"{name}: oracle: failed (exit {out.returncode}; ORACLE_MEM_MB={ORACLE_MEM_MB}): {out.stderr[-2000:]}"]
    try:
        report = json.loads(out.stdout)
    except ValueError:
        return [f"{name}: oracle: no report: {out.stderr[-4000:]}"]
    if report["verdict"] != "pass":
        return [f"{name}: oracle: {report['verdict']}: {report['detail'][-4000:]}"]
    if missing := {k: n for k, n in checked.items() if report["operations"].get(k, 0) < n}:
        return [f"{name}: oracle: not checked: {oracle_bin} did not check the final state whole: at least "
                f"{missing} expected, it read {report['operations']}"]
    ORACLE_CHECKS.append(report)
    return []


def pytest_terminal_summary(terminalreporter) -> None:
    if ORACLE_CHECKS:
        ops = sum(sum(r["operations"].values()) for r in ORACLE_CHECKS)
        inferred = sum(len(r["inferred"]) for r in ORACLE_CHECKS)
        terminalreporter.write_line(f"oracle: {len(ORACLE_CHECKS)} histories conform ({ops} operations, "
                                    f"{inferred} inferred: lease expiries and lost answers)")
