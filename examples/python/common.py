"""What every reference Worker shares: an ``M0`` builder and a command line.

Run an example against a server in three steps (``README.md``)::

    python counter.py --write-m0 m0.json                 # the example's initial configuration
    entelia-server init --initial m0.json && entelia-server serve
    python counter.py --engine http://127.0.0.1:7400 --token-file worker.token
"""

from __future__ import annotations

import argparse
import base64
import json
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from entelia import codec
from entelia.wire import Payload
from entelia.worker import Worker


def payload_json(p: Payload) -> list[dict[str, Any]]:
    return [{"msg": base64.b64encode(m).decode(), "count": c} for m, c in p.items()]


def m0(executors: Sequence[tuple[str, Any]], channels: Sequence[tuple] = (),
       exposure: dict[str, int] | None = None) -> dict[str, Any]:
    """``M0`` (api.md §6) with executor ``k`` (``gen:k``) holding the typed state ``executors[k]``.

    Channel ``k`` (``init(k)``) is ``(owner of +, owner of −)``, optionally followed by the
    messages waiting for the owner of ``+`` and those waiting for the owner of ``−`` (lists of
    ``str`` or ``bytes``). A message waiting for the owner of ``−`` was written through ``+``: it is ``h(+)``.
    ``exposure`` maps an External API alias to an executor index.
    """

    def waiting(messages: Sequence[str]) -> list[dict[str, Any]]:
        return payload_json(Payload([m if isinstance(m, bytes) else m.encode() for m in messages]))

    return {
        "executors": [{"id": k, "data": payload_json(codec.typed(t, s))} for k, (t, s) in enumerate(executors)],
        "channels": [
            {"id": k, "plus": {"owner": c[0], "payload": waiting(c[3] if len(c) > 3 else [])},
             "minus": {"owner": c[1], "payload": waiting(c[2] if len(c) > 2 else [])}}
            for k, c in enumerate(channels)
        ],
        "exposure": exposure or {},
    }


def main(programs: Sequence[Any], initial: dict[str, Any], description: str) -> None:
    """``--write-m0 PATH`` writes the example's ``M0``; otherwise a Worker runs ``programs`` until
    interrupted (SIGINT or SIGTERM stops it gracefully)."""
    ap = argparse.ArgumentParser(description=description)
    ap.add_argument("--engine", default="http://127.0.0.1:7400", help="the server's URL")
    ap.add_argument("--token-file", default="worker.token", help="the Worker credential")
    ap.add_argument("--worker-id", default=None)
    ap.add_argument("--lease-ms", type=int, default=30_000, help="lease length asked at acquire")
    ap.add_argument("--max-activations", type=int, default=8)
    ap.add_argument("--write-m0", metavar="PATH", help="write the initial configuration and exit")
    args = ap.parse_args()
    if args.write_m0:
        Path(args.write_m0).write_text(json.dumps(initial, indent=2) + "\n")
        return
    token = Path(args.token_file).read_text().strip()
    Worker(args.engine, programs, token=token, worker_id=args.worker_id, lease_ms=args.lease_ms,
           max_activations=args.max_activations).run()
