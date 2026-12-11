"""``entelia-worker [--packages entelia/a,entelia/b] <engine-url> <worker-token-file> <config.json>
[worker-id]``: a Worker hosting the programs of the named installed packages (all installed ones by
default). It names their types in acquire, so it is offered only executors it can run.
``entelia-worker --list``: the installed packages and their types."""

from __future__ import annotations

import argparse
import json
import logging
import sys
from pathlib import Path

from .packages import PackageError, hosted, installed
from .runtime import serve


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser(prog="entelia-worker", description=__doc__.split("\n\n")[0])
    ap.add_argument("--packages", help="comma-separated package names (default: every installed package)")
    ap.add_argument("--list", action="store_true", help="list the installed packages and exit")
    ap.add_argument("engine", nargs="?")
    ap.add_argument("token_file", nargs="?")
    ap.add_argument("config", nargs="?")
    ap.add_argument("worker_id", nargs="?")
    a = ap.parse_args(argv)
    if a.list:
        for p in installed().values():
            print(f"{p.name} {p.version}: {', '.join(p.programs)}")
        return
    if not (a.engine and a.token_file and a.config):
        ap.error("engine, token_file and config are required")
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s %(message)s")
    try:
        programs = hosted(a.packages.split(",") if a.packages else None)
    except PackageError as e:
        sys.exit(f"entelia-worker: {e}")
    cfg = json.loads(Path(a.config).read_text())
    kw = {"worker_id": a.worker_id} if a.worker_id else {}
    logging.getLogger("entelia_std").info("hosting %s", ", ".join(p.type for p in programs))
    serve(a.engine, Path(a.token_file).read_text().strip(), programs, cfg, lease_ms=cfg.get("lease_ms", 3000),
          wait_ms=500, max_activations=8, **kw).run()


if __name__ == "__main__":
    main()
