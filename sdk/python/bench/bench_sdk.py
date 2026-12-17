"""The SDK's own costs on one workload (sdk.md §6.6): configurations, the first five each a layer over the
one before, against the same ``entelia-server``.

1. ``raw``: Level 0 only. Slot threads acquire, decode the state, build ``[comp]`` by hand,
   commit and release (``EngineClient``).
2. ``c9``: the same loop, the commit built by ``translate`` from a hand-written ``StandardProgram``.
3. ``declarative``: the same loop, the commit built by ``translate`` from a Program API class.
4. ``thread``: the SDK ``Worker`` (``isolation="thread"``) running the declarative program.
5. ``process``: the SDK ``Worker`` (``isolation="process"``) running the declarative program.
6. ``standard-thread``, ``standard-process``: as 4 and 5, the program a ``StandardExecutor``.

Workload: ``executors`` counters, each counting to ``count`` (one increment per commit), on
``slots`` concurrent slots. ``--per-activation 1`` (the default) makes every activation one
acquire, one commit and one release (the Worker modes use ``Budget(commits=1)``); ``--per-activation
N`` lets an activation commit up to ``N`` times, which shows the per-commit cost of a layer.

Reported per configuration: commits per second, the latency of an activation (from the right being
granted to its release being answered) at p50 and p95, and memory: the peak resident set of the
process and, for process slots, of its children (RSS, and PSS, which counts shared pages once).

Each configuration runs in its own process on a fresh store. The store is on ``/dev/shm`` by
default (``--dir``): on a disk, one fsync per transition dominates every figure. Binaries:
``ENTELIA_SERVER_BIN``.

    python sdk/python/bench/bench_sdk.py [--executors 64] [--count 20] [--slots 8] [--per-activation 1]
"""

from __future__ import annotations

import argparse
import json
import os
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any

CONFIGS = ["raw", "c9", "declarative", "thread", "process", "standard-thread", "standard-process"]
TYPE = "bench.count"


# ---- the programs ---------------------------------------------------------------------------------


def programs(count: int):
    from entelia import Program, State, transition
    from entelia.program import StandardProgram, Transition

    class C9Count(StandardProgram[dict]):
        type = TYPE
        failure_contract = "never fails"

        def transition(self, view, x):
            return Transition({"n": x["n"] + 1}) if x["n"] < count else None

        def rest(self, view, x):
            return True

    class CountState(State):
        n: int = 0

    class DeclaredCount(Program[CountState]):
        type = TYPE
        failure_contract = "never fails"

        @transition(when=lambda g: g.state.n < count)
        def step(self, tx):
            tx.state.n += 1

    from entelia import standard

    class StandardState(standard.State):
        n: int = 0

    class StandardCount(standard.StandardExecutor[StandardState]):
        type = TYPE

        @standard.state
        def step(self, ctx):
            if ctx.state.n < count:
                ctx.state.n += 1

    return C9Count(), DeclaredCount(), StandardCount()


# ---- one configuration -----------------------------------------------------------------------------


class Sampler(threading.Thread):
    """Samples the RSS and PSS of this process and its children every 50 ms; keeps the peaks."""

    def __init__(self) -> None:
        super().__init__(daemon=True)
        self.rss = self.pss = self.child_rss = self.child_pss = 0
        self.stop = threading.Event()

    @staticmethod
    def _mem(pid: int) -> tuple[int, int]:
        try:
            text = Path(f"/proc/{pid}/smaps_rollup").read_text()
        except OSError:
            return 0, 0
        vals = {}
        for line in text.splitlines():
            parts = line.split()
            if len(parts) >= 2 and parts[0] in ("Rss:", "Pss:"):
                vals[parts[0]] = int(parts[1])
        return vals.get("Rss:", 0), vals.get("Pss:", 0)

    def _children(self) -> list[int]:
        out = []
        for task in Path(f"/proc/{os.getpid()}/task").iterdir():
            try:
                out += [int(p) for p in (task / "children").read_text().split()]
            except OSError:
                pass
        return out

    def run(self) -> None:
        while not self.stop.wait(0.05):
            r, p = self._mem(os.getpid())
            cr = cp = 0
            for c in self._children():
                a, b = self._mem(c)
                cr, cp = cr + a, cp + b
            self.rss, self.pss = max(self.rss, r), max(self.pss, p)
            self.child_rss, self.child_pss = max(self.child_rss, cr), max(self.child_pss, cp)


def run_one(config: str, url: str, token: str, args: argparse.Namespace) -> dict[str, Any]:
    from entelia import Budget, codec
    from entelia.client import EngineClient
    from entelia.program import translate
    from entelia.wire import Comp
    from entelia.worker import Backoff, Worker

    c9, declared, standard = programs(args.count)
    target = args.executors * args.count
    latencies: list[float] = []
    done = threading.Event()
    lock = threading.Lock()
    commits = [0]

    def counted(k: int) -> None:
        with lock:
            commits[0] += k
            if commits[0] >= target:
                done.set()

    sampler = Sampler()
    sampler.start()
    started = time.perf_counter()
    if config in ("raw", "c9", "declarative"):
        program = c9 if config == "c9" else declared

        def loop(i: int) -> None:
            client = EngineClient(url, token, timeout=60)
            worker = f"bench-{i}"
            while not done.is_set():
                right = client.acquire(worker, lease_ms=30_000, wait_ms=200, types=[TYPE])
                if right is None:
                    continue
                t0 = time.perf_counter()
                k = 0
                for _ in range(args.per_activation):
                    if config == "raw":
                        _, x = codec.decode_typed(right.view.data)
                        steps = [Comp(codec.typed(TYPE, {"n": x["n"] + 1}))] if x["n"] < args.count else []
                    else:
                        c = translate(program, right.view, right.x, right.n)
                        steps = c.steps if c.kind == "step" else []
                    result = client.commit(right, steps)
                    if not steps:
                        break
                    k += 1
                    right = result.right
                client.release(right, retry_after_ms=0 if k else None)
                latencies.append(time.perf_counter() - t0)
                counted(k)

        threads = [threading.Thread(target=loop, args=(i,), daemon=True) for i in range(args.slots)]
        for t in threads:
            t.start()
        done.wait()
        for t in threads:
            t.join()
    else:
        class Timed(Worker):
            def _activate(self, right, slot=None):
                t0 = time.perf_counter()
                super()._activate(right, slot)
                latencies.append(time.perf_counter() - t0)

        def hook(response) -> None:  # a commit with steps, applied (not a rest)
            if response.request.url.path == "/v1/engine/commit" and response.status_code == 200 \
                    and b'"steps":[]' not in response.request.content:
                counted(1)

        client = EngineClient(url, token, timeout=60, hooks=[hook])
        w = Timed(url, [standard if config.startswith("standard-") else declared], client=client, isolation=config.removeprefix("standard-"), max_activations=args.slots, wait_ms=200,
                  backoff=Backoff(0.02, 0.2), idle_retry_ms=1_000,
                  budgets={TYPE: Budget(commits=args.per_activation)})
        t = w.start()
        done.wait()
        w.stop()
        t.join(60)
    elapsed = time.perf_counter() - started
    sampler.stop.set()
    sampler.join()
    lat = sorted(latencies)
    pct = lambda q: lat[min(len(lat) - 1, int(q * len(lat)))] * 1000  # noqa: E731
    return {
        "config": config, "commits": commits[0], "seconds": round(elapsed, 3),
        "commits_per_s": round(commits[0] / elapsed, 1), "activations": len(lat),
        "p50_ms": round(pct(0.50), 2), "p95_ms": round(pct(0.95), 2),
        "mean_ms": round(statistics.fmean(lat) * 1000, 2),
        "peak_rss_mb": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1),
        "children_rss_mb": round(sampler.child_rss / 1024, 1), "children_pss_mb": round(sampler.child_pss / 1024, 1),
        "self_pss_mb": round(sampler.pss / 1024, 1),
    }


# ---- the server -------------------------------------------------------------------------------------


def free_port() -> int:
    import socket

    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def start_server(binary: str, root: Path, executors: int) -> tuple[subprocess.Popen, str, str]:
    import base64

    from entelia import codec

    d = Path(tempfile.mkdtemp(prefix="bench-", dir=root))
    port = free_port()
    (d / "server.toml").write_text(
        f'[store]\npath = "state.db"\n[server]\nlisten = "127.0.0.1:{port}"\n[log]\nlevel = "warn"\nformat = "text"\n')

    def payload(p):
        return [{"msg": base64.b64encode(m).decode(), "count": c} for m, c in p.items()]

    m0 = {"executors": [{"id": k, "data": payload(codec.typed(TYPE, {"n": 0}))} for k in range(executors)],
          "channels": [], "exposure": {}}
    (d / "m0.json").write_text(json.dumps(m0))
    subprocess.run([binary, "init", "--initial", "m0.json", "--config", "server.toml"], cwd=d, check=True,
                   capture_output=True)
    log = open(d / "server.log", "ab")
    proc = subprocess.Popen([binary, "serve", "--config", "server.toml"], cwd=d, stdout=log, stderr=log)
    import httpx

    url = f"http://127.0.0.1:{port}"
    deadline = time.monotonic() + 20
    while True:  # the server writes its tokens as it starts
        try:
            admin = (d / "admin.token").read_text().strip()
            if httpx.get(f"{url}/v1/admin/snapshot", headers={"Authorization": f"Bearer {admin}"},
                         timeout=1).status_code == 200:
                break
        except (httpx.TransportError, FileNotFoundError):
            pass
        assert time.monotonic() < deadline, (d / "server.log").read_text()
        time.sleep(0.05)
    return proc, url, (d / "worker.token").read_text().strip(), d


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--executors", type=int, default=64)
    ap.add_argument("--count", type=int, default=20)
    ap.add_argument("--slots", type=int, default=8)
    ap.add_argument("--per-activation", type=int, default=1)
    ap.add_argument("--configs", default=",".join(CONFIGS))
    ap.add_argument("--dir", default="/dev/shm" if os.path.isdir("/dev/shm") else tempfile.gettempdir())
    ap.add_argument("--one", help=argparse.SUPPRESS)  # internal: run one configuration against --url
    ap.add_argument("--url", help=argparse.SUPPRESS)
    ap.add_argument("--token", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.one:
        print(json.dumps(run_one(args.one, args.url, args.token, args)))
        return
    binary = os.environ.get("ENTELIA_SERVER_BIN")
    if not binary:
        sys.exit("set ENTELIA_SERVER_BIN to an entelia-server binary")
    rows = []
    for config in args.configs.split(","):
        proc, url, token, store = start_server(binary, Path(args.dir), args.executors)
        try:
            out = subprocess.run([sys.executable, __file__, "--one", config, "--url", url, "--token", token,
                                  "--executors", str(args.executors), "--count", str(args.count),
                                  "--slots", str(args.slots), "--per-activation", str(args.per_activation)],
                                 capture_output=True, text=True, timeout=900)
            if out.returncode != 0:
                sys.exit(out.stderr)
            rows.append(json.loads(out.stdout.strip().splitlines()[-1]))
        finally:
            proc.terminate()
            proc.wait(20)
            shutil.rmtree(store, ignore_errors=True)
    load = Path("/proc/loadavg").read_text().split()[:3] if Path("/proc/loadavg").exists() else []
    print(f"# executors={args.executors} count={args.count} slots={args.slots} per_activation={args.per_activation} "
          f"cpus={os.cpu_count()} load={' '.join(load)} store={args.dir}")
    keys = ["config", "commits", "commits_per_s", "p50_ms", "p95_ms", "peak_rss_mb", "children_rss_mb", "children_pss_mb"]
    print("| " + " | ".join(keys) + " |")
    print("|" + "---|" * len(keys))
    for r in rows:
        print("| " + " | ".join(str(r[k]) for k in keys) + " |")
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
