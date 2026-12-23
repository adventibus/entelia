"""A package host: installs Worker Packages and runs their Workers, with no system definition and no SEL
(worker-package.md §11). The Python runtime of the package standard.

Installing and hosting are physical: nothing here creates, connects or ends an executor (worker-package.md §2).
Executors are made by commits of whoever holds the ends to make them; this host only makes sure that Workers
able to run their types exist.

The host keeps everything under ``home``:

- ``store/``: every wheel ever installed, never removed by the host (the artifacts a restore may need, §9), each
  recorded by the sha256 of its bytes (``file``) beside the digest of its code (``digest``);
- ``envs/<package>@<version>/``: one environment per package version, the wheel and the SDK installed into it,
  nothing of another package (``uv``);
- ``tokens/``, ``config/``, ``logs/``: each credential's token (``0600``), each Worker's configuration and log;
- ``host.json``: what is installed, its digest and state versions, the credential it runs under, and its history.

**Credentials** (api.md §2, E-10): one per package version, named ``pkg-<package>@<version>@<digest8>@<random>``,
with the package's program types as its offer classes, so its Workers are offered and may acquire only executors
of those types. A credential is never reused: a new version, or hosting again after an uninstall, adds a new one.
Disabling one revokes the rights held under it, so its executors are offered again, to Workers of the new version.

**Workers** are processes of the package's environment (``python -m entelia.worker_cli --packages <name>``), each
named ``<credential>/<i>``. ``supervise`` starts again any that has exited: a Worker that dies loses nothing
committed, and its executors go on, from their committed state, in the next one.

**Replacing a version** (``update``, and ``install`` again after an ``uninstall``) is refused unless the new one
keeps every type and reads every state version its executors may hold: an executor that has not run since an early
version still holds that version's state (the entry's ``states``, kept by ``artifacts.successor``). Nor may it bring
a type another package recorded here provides, installed or not (its executors stay): one type, one implementation. Committed
states are never rewritten; a type whose states change meaning is a new type.

**One host per home, and a host that dies.** A host holds ``host.lock`` while it lives; a second one on the same
home is refused, and a dead one's lock is free at once. A host's Workers run in sessions of their own, so they may
outlive it. A new host therefore never adopts them: before it first runs, retires or makes a credential (its first
``start``, ``supervise``, ``update`` or ``uninstall``), it disables every credential an earlier host made, recorded
or not (a token file without a record: made, then the host died), and runs the packages under new ones. That revokes every right held under the old credentials, and a Worker whose credential is disabled stops
(worker.md: it is never enabled again). So the Workers of a dead host can neither hold nor get an executor, and they
exit by themselves.

The catalog says what should run (``status``), and every change records it before acting on it: an ``update`` that
dies part way leaves the old version or the new one, running as before; an ``uninstall`` is recorded first, so
the package is not started again. ``supervise`` of the next host brings the Workers to what the catalog says.
"""

from __future__ import annotations

import contextlib
import fcntl
import hashlib
import json
import os
import secrets
import shutil
import signal
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import artifacts, packages
from .client import AdminClient
from .errors import EnteliaError

PREFIX = "pkg-"


def _clean() -> dict[str, str]:
    """The process environment without anything that would put other code on a package environment's path."""
    return {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "VIRTUAL_ENV", "PYTHONHOME")}


class HostError(Exception):
    """A request the host refuses: nothing was changed."""


def slug(package: str) -> str:
    return package.replace("/", ".")


def _recorded(e: dict[str, Any], wheel: Path) -> dict[str, Any]:
    """A history entry: the version and its files."""
    return {"version": e["version"], "digest": e["digest"], "file": e["file"], "wheel": wheel.name}


@dataclass
class Host:
    home: Path
    engine: str                              # the Engine's URL, given to every Worker
    admin_token: str                         # for the Engine's admin API: credentials only
    sdk: Path | None = None                  # the SDK to install into each environment (a wheel); None: the
                                             # environment gets it as a dependency of the package
    python: str = sys.executable             # the interpreter environments are made for
    index: list[str] = field(default_factory=list)   # extra ``uv pip install`` arguments (``--offline``, ``--find-links``)
    _procs: dict[str, list[subprocess.Popen]] = field(default_factory=dict, repr=False)
    _mine: set[str] = field(default_factory=set, repr=False)   # credentials this host made: only these it runs under
    _reconciled: bool = field(default=False, repr=False)

    def __post_init__(self) -> None:
        self.home = Path(self.home)
        self.home.mkdir(parents=True, exist_ok=True)
        self._lock = (self.home / "host.lock").open("w")
        try:
            fcntl.flock(self._lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            self._lock.close()
            raise HostError(f"{self.home}: another host runs on this home") from None
        for d in ("store", "envs", "tokens", "config", "logs"):
            (self.home / d).mkdir(parents=True, exist_ok=True)
        self.admin = AdminClient(self.engine, self.admin_token)

    # ---- what is installed ---------------------------------------------------------------------------------

    @property
    def _file(self) -> Path:
        return self.home / "host.json"

    def catalog(self) -> dict[str, Any]:
        """``{package: {current, credential, workers, status, history}}``."""
        return json.loads(self._file.read_text()) if self._file.exists() else {}

    def _save(self, c: dict[str, Any]) -> None:
        tmp = self._file.with_suffix(".tmp")
        tmp.write_text(json.dumps(c, indent=1, sort_keys=True))
        tmp.replace(self._file)

    def _get(self, name: str) -> dict[str, Any]:
        found = self.catalog().get(name)
        if found is None or found["status"] == "uninstalled":
            raise HostError(f"{name}: not installed")
        return found

    # ---- install, update, uninstall ------------------------------------------------------------------------

    def _artifact(self, wheel: Path) -> tuple[dict[str, Any], dict[str, Any]]:
        """A wheel's manifest, checked as a Worker checks it, and the entry recorded for it."""
        try:
            m = artifacts.wheel_manifest(wheel)
            packages.validate(m, artifacts.module_of(wheel), wheel.name)
            return m, {**artifacts.entry(m, artifacts.wheel_digest(wheel)), "file": artifacts.file_digest(wheel)}
        except (artifacts.ArtifactError, packages.PackageError) as e:
            raise HostError(str(e)) from None

    def _environment(self, wheel: Path, e: dict[str, Any]) -> Path:
        """The package version's own environment, with exactly that wheel's files (checked against the digest)."""
        stored = self.home / "store" / wheel.name
        if not stored.exists():
            shutil.copy2(wheel, stored)
        elif artifacts.file_digest(stored) != e["file"]:
            raise HostError(f"{wheel.name}: another artifact of that name is already in the store")
        env = self.home / "envs" / f"{slug(e['name'])}@{e['version']}"
        if not (env / "bin" / "python").exists():
            subprocess.run(["uv", "venv", "--quiet", "--python", self.python, str(env)], check=True, capture_output=True,
                           env=_clean())
            want = [str(self.sdk)] if self.sdk else []
            got = subprocess.run(["uv", "pip", "install", "--quiet", "--python", str(env / "bin" / "python"), *self.index,
                                  *want, str(stored)], capture_output=True, text=True, env=_clean())
            if got.returncode != 0:
                shutil.rmtree(env, ignore_errors=True)
                raise HostError(f"{e['name']} {e['version']}: its environment could not be made: {got.stderr.strip()[-2000:]}")
        module = artifacts.module_of(wheel)
        check = subprocess.run([str(env / "bin" / "python"), "-c",
                                f"from entelia import artifacts; print(artifacts.installed_digest({module!r}))"],
                               capture_output=True, text=True, env=_clean())
        if check.returncode != 0 or check.stdout.strip() != e["digest"]:
            raise HostError(f"{e['name']} {e['version']}: its environment does not hold the artifact's files "
                            f"({check.stdout.strip() or check.stderr.strip()[-500:]})")
        return env

    def _admitted(self, c: dict[str, Any], m: dict[str, Any], e: dict[str, Any]) -> dict[str, Any]:
        """The entry to record for ``e``: refused if a type is another package's (installed or not: an uninstalled
        package's executors stay), or, for a package recorded here before, unless it reads every state version
        its executors may hold (``artifacts.incompatible``); then its ``states`` keep those (``artifacts.successor``)."""
        taken = {t for n, p in c.items() if n != e["name"] for t in p["current"]["types"]}
        if clash := sorted(t for t in e["types"] if t in taken):
            raise HostError(f"{e['name']}: types already of another package: {clash}")
        before = c.get(e["name"], {}).get("current")
        if before is None:
            return e
        if why := artifacts.incompatible(before, m):
            raise HostError(f"{e['name']} {e['version']} cannot replace {before['version']}: {why}")
        return artifacts.successor(before, e)

    def install(self, wheel: Path) -> dict[str, Any]:
        """Places a package: its artifact in the store and its own environment. Starts nothing (``start``)."""
        wheel = Path(wheel)
        m, e = self._artifact(wheel)
        c = self.catalog()
        if c.get(e["name"], {}).get("status", "uninstalled") != "uninstalled":
            raise HostError(f"{e['name']}: installed already; a new version is an update")
        e = self._admitted(c, m, e)
        env = self._environment(wheel, e)
        old = c.get(e["name"], {})
        c[e["name"]] = {"current": {**e, "wheel": wheel.name, "env": str(env)}, "credential": None, "workers": 0,
                        "config": {}, "status": "installed",
                        "history": [*old.get("history", []), _recorded(e, wheel)]}
        self._save(c)
        return c[e["name"]]

    def update(self, wheel: Path) -> dict[str, Any]:
        """Replaces an installed package by a compatible version: its Workers stop, its credential is disabled (the
        rights held under it revoked), and Workers of the new version start under a new one, as many as before."""
        wheel = Path(wheel)
        m, e = self._artifact(wheel)
        p = self._get(e["name"])
        if (e["version"], e["file"]) == (p["current"]["version"], p["current"]["file"]):
            return p
        if e["version"] == p["current"]["version"]:
            raise HostError(f"{e['name']} {e['version']}: other files under the same version")
        e = self._admitted(self.catalog(), m, e)
        env = self._environment(wheel, e)
        self._retire(e["name"])     # its status stays: what should run (a host that dies here runs the old version)
        c = self.catalog()
        q = c[e["name"]]
        q["current"] = {**e, "wheel": wheel.name, "env": str(env)}
        q["history"].append(_recorded(e, wheel))
        self._save(c)               # from here a host that dies is replaced by one that runs the new version
        if q["status"] == "running":
            self.start(e["name"], q["workers"], q["config"])
        return self.catalog()[e["name"]]

    def uninstall(self, name: str) -> dict[str, Any]:
        """Stops its Workers and disables its credential. Its executors stay, waiting for a Worker; its artifact and
        environment stay in the store, for a restore or a later install."""
        self._get(name)
        c = self.catalog()
        c[name]["status"] = "uninstalled"   # first: a host that dies before the rest does not start it again
        self._save(c)
        self._retire(name)
        return self.catalog()[name]

    def _retire(self, name: str) -> None:
        """Its Workers stop and its credential is disabled (the rights held under it revoked); its status stays."""
        self._fenced()
        self._halt(name)
        c = self.catalog()
        if cred := c[name]["credential"]:
            self._disable(cred)
            c[name]["credential"] = None
            self._save(c)
            self._mine.discard(cred)
            (self.home / "tokens" / f"{cred}.token").unlink(missing_ok=True)

    # ---- Workers -------------------------------------------------------------------------------------------

    def _reconcile(self) -> None:
        """What an earlier host on this home left, made safe before anything runs: every credential it made is
        disabled (the rights held under it revoked, so its Workers, if any live, give up), whether the catalog
        names it (a package of any status) or only its token file does (made, then the host died before it was
        recorded); its token file is removed. Running packages then get credentials of this host's own."""
        c = self.catalog()
        for p in c.values():
            if p["credential"] and p["credential"] not in self._mine:
                self._disable(p["credential"])
                p["credential"] = None
        self._save(c)
        for token in sorted((self.home / "tokens").glob("*.token")):
            cred = token.name.removesuffix(".token")
            if cred in self._mine:
                continue
            self._disable(cred)
            token.unlink()
        self._reconciled = True

    def _disable(self, cred: str) -> None:
        """The credential is disabled. One the Engine does not know (never added, or the store was restored from a
        backup taken before it was: engine.md §18) holds no right: nothing to disable."""
        try:
            self.admin.disable_worker_credential(cred)
        except EnteliaError as e:
            if e.status != 404:
                raise

    def _fenced(self) -> None:
        """At this host's first ``supervise`` (even with no package running) or ``stop``, or before it first runs,
        retires or makes a credential (``start``, ``update``, ``uninstall``), whichever comes first: everything an
        earlier host left is fenced off (``_reconcile``)."""
        if not self._reconciled:
            self._reconcile()

    def _credential(self, name: str) -> str:
        self._fenced()
        c = self.catalog()
        p = c[name]
        if p["credential"]:     # this host's own: _fenced cleared every earlier host's
            return str(p["credential"])
        e = p["current"]
        cred = f"{PREFIX}{slug(name)}@{e['version']}@{e['digest'][:8]}@{secrets.token_hex(3)}"
        if len(cred) > 64:
            cred = f"{PREFIX}{hashlib.sha256(cred.encode()).hexdigest()[:40]}@{secrets.token_hex(3)}"
        token = secrets.token_urlsafe(32)
        path = self.home / "tokens" / f"{cred}.token"
        path.touch(mode=0o600)
        path.write_text(token)
        self.admin.add_worker_credential(cred, hashlib.sha256(token.encode()).hexdigest(), sorted(e["types"]))
        p["credential"] = cred
        self._save(c)
        self._mine.add(cred)
        return cred

    def start(self, name: str, workers: int = 1, config: dict[str, Any] | None = None) -> list[str]:
        """Runs ``workers`` Workers of the package, under its credential (added if it has none). ``config``: the
        Worker configuration (worker_cli: ``lease_ms``, ``max_activations``, …, and the runtime's own keys)."""
        p = self._get(name)
        if workers < 1:
            raise HostError("at least one Worker")
        cred = self._credential(name)
        c = self.catalog()
        c[name].update(workers=workers, config=dict(config or p.get("config") or {}), status="running")
        self._save(c)
        self._procs[name] = [p_ for p_ in self._procs.get(name, []) if p_.poll() is None]
        while len(self._procs[name]) < workers:
            self._procs[name].append(self._spawn(name, cred, len(self._procs[name])))
        return [f"{cred}/{i}" for i in range(workers)]

    def _spawn(self, name: str, cred: str, i: int) -> subprocess.Popen:
        p = self.catalog()[name]
        env_dir = Path(p["current"]["env"])
        (self.home / "config" / f"{cred}.json").write_text(json.dumps(p["config"]))   # the package's, for its credential
        log = (self.home / "logs" / f"{cred}-{i}.log").open("ab")
        return subprocess.Popen(
            [str(env_dir / "bin" / "python"), "-m", "entelia.worker_cli", "--packages", name, self.engine,
             str(self.home / "tokens" / f"{cred}.token"), str(self.home / "config" / f"{cred}.json"), f"{cred}/{i}"],
            stdout=log, stderr=subprocess.STDOUT, env=_clean(), cwd=self.home, start_new_session=True)

    def processes(self, name: str) -> list[subprocess.Popen]:
        return list(self._procs.get(name, []))

    def supervise(self) -> dict[str, int]:
        """Starts again every Worker of a running package that has exited; how many, by package. Whether or not any
        package is running, everything an earlier host left is fenced off first (a host that died uninstalling its
        last package left a credential no running package would fence)."""
        self._fenced()
        restarted: dict[str, int] = {}
        c = self.catalog()
        for name, p in c.items():
            if p["status"] != "running":
                continue
            cred = self._credential(name)       # a host started again: a credential of its own, the old one fenced
            procs = self._procs.setdefault(name, [])
            for i, proc in enumerate(procs):
                if proc.poll() is not None:
                    procs[i] = self._spawn(name, cred, i)
                    restarted[name] = restarted.get(name, 0) + 1
            while len(procs) < p["workers"]:     # its Workers are made anew
                procs.append(self._spawn(name, cred, len(procs)))
                restarted[name] = restarted.get(name, 0) + 1
        return restarted

    def stop(self, name: str, wait_s: float = 30.0) -> None:
        """Stops the package's Workers (SIGTERM: each finishes its activations), then any left (SIGKILL). Physical
        only: their executors continue from their committed state when a Worker takes them again. Workers an
        earlier host left are fenced off first (``_fenced``): a stopped package has none running."""
        self._fenced()
        self._halt(name, wait_s)
        c = self.catalog()
        if name in c and c[name]["status"] == "running":
            c[name]["status"] = "stopped"
            self._save(c)

    def _halt(self, name: str, wait_s: float = 30.0) -> None:
        """Stops the Workers this host runs for ``name``; what should run (the catalog) is unchanged."""
        procs = self._procs.pop(name, [])
        for p in procs:
            if p.poll() is None:
                p.send_signal(signal.SIGTERM)
        deadline = time.monotonic() + wait_s
        for p in procs:
            try:
                p.wait(max(0.0, deadline - time.monotonic()))
            except subprocess.TimeoutExpired:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(p.pid, signal.SIGKILL)    # with the activations it runs in processes of its own
                p.wait()

    def close(self) -> None:
        """Stops every Worker this host started (the catalog keeps what should run, for ``supervise``) and lets the
        home go."""
        for name in list(self._procs):
            self._halt(name)
        self._lock.close()

    # ---- restore -------------------------------------------------------------------------------------------

    def restore_problems(self, types: list[str]) -> list[str]:
        """Before Workers resume on a restored Engine: each type of its executors needs an installed package, and
        each artifact the catalog recorded must still be in the store with its digest."""
        c = self.catalog()
        hosted = {t for p in c.values() if p["status"] != "uninstalled" for t in p["current"]["types"]}
        bad = [f"type {t}: no installed package" for t in sorted(set(types) - hosted)]
        for name, p in sorted(c.items()):
            for h in p["history"]:
                w = self.home / "store" / h["wheel"]
                if not w.exists():
                    bad.append(f"{name} {h['version']}: its artifact is gone from the store")
                elif artifacts.file_digest(w) != h["file"]:
                    bad.append(f"{name} {h['version']}: its artifact in the store is not the recorded one")
        return bad
