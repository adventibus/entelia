"""``entelia-worker [--packages a,b] <engine-url> <worker-token-file> [config.json] [worker-id]``: a
Worker hosting the programs of the named installed packages (all installed ones by default). It
names their types in acquire, so it is offered only executors it can run. The Worker runtime is
the one the packages' manifests name, else the SDK's ``Worker``. ``entelia-worker --list``: the
installed packages and their types.

``config.json`` is given to the Worker runtime; these keys also set Worker options (sdk.md §6):
``lease_ms``, ``wait_ms``, ``max_activations``, ``isolation`` (default ``"process"``),
``stall_ms`` (or its deprecated name ``activation_limit_ms``), ``max_zombies``, ``health_file``,
``require_failure_contracts``, ``budget`` (the operator's ceiling, a map of ``Budget`` fields) and
``budgets`` (per program type, overriding the program's own). The CLI's Worker is supervised: at
the zombie cap of thread mode it exits with status 75 for its supervisor to restart it."""

from __future__ import annotations

import argparse
import json
import logging
import sys
from pathlib import Path
from typing import Any

from .budget import Budget
from .packages import PackageError, default_worker, hosted, installed, load

log = logging.getLogger("entelia.worker_cli")


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser(prog="entelia-worker", description=(__doc__ or "").split("\n\n")[0])
    ap.add_argument("--packages", help="comma-separated package names (default: every installed package)")
    ap.add_argument("--list", action="store_true", help="list the installed packages and exit")
    ap.add_argument("engine", nargs="?")
    ap.add_argument("token_file", nargs="?")
    ap.add_argument("config", nargs="?")
    ap.add_argument("worker_id", nargs="?")
    a = ap.parse_args(argv)
    try:
        if a.list:
            for p in installed().values():
                print(f"{p.name} {p.version}: {', '.join(p.programs)}")
            return
        if not (a.engine and a.token_file):
            ap.error("engine and token_file are required")
        logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s %(message)s")
        hosting = hosted(a.packages.split(",") if a.packages else None)
        factory = load(hosting.worker) if hosting.worker else default_worker
    except PackageError as e:
        sys.exit(f"entelia-worker: {e}")
    cfg: dict[str, Any] = json.loads(Path(a.config).read_text()) if a.config else {}
    kw: dict[str, Any] = {k: cfg[k] for k in ("lease_ms", "wait_ms", "max_activations", "isolation", "stall_ms",
                                              "activation_limit_ms", "max_zombies", "health_file",
                                              "require_failure_contracts") if k in cfg}
    if "budget" in cfg:
        kw["budget"] = Budget(**cfg["budget"])
    if "budgets" in cfg:
        kw["budgets"] = {t: Budget(**b) for t, b in cfg["budgets"].items()}
    kw.setdefault("isolation", "process")
    kw["supervised"] = True
    if a.worker_id:
        kw["worker_id"] = a.worker_id
    log.info("hosting %s", ", ".join(p.type for p in hosting.programs))
    factory(a.engine, Path(a.token_file).read_text().strip(), hosting.programs, cfg, **kw).run()


if __name__ == "__main__":
    main()
