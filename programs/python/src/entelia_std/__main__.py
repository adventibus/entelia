"""``python -m entelia_std worker <engine-url> <worker-token-file> <config.json> [name]``: a Worker
hosting the standard programs. ``python -m entelia_std gateway <config.json> <port>``: the gateway."""

import json
import logging
import sys
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s %(message)s")


def main(argv: list[str]) -> None:
    if argv[:1] == ["worker"]:
        from .runtime import serve
        from .standard import PROGRAMS
        url, token_file, cfg = argv[1], argv[2], json.loads(Path(argv[3]).read_text())
        kw = {"worker_id": argv[4]} if len(argv) > 4 else {}
        serve(url, Path(token_file).read_text().strip(), PROGRAMS, cfg, lease_ms=cfg.get("lease_ms", 3000),
              wait_ms=500, max_activations=8, **kw).run()
    elif argv[:1] == ["gateway"]:
        from .gateway import Gateway
        server = Gateway(json.loads(Path(argv[1]).read_text())).server(port=int(argv[2]))
        print(f"gateway on {server.server_address}", flush=True)
        server.serve_forever()
    else:
        sys.exit(__doc__)


main(sys.argv[1:])
