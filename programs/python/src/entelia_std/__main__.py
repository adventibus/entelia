"""``python -m entelia_std worker …``: the same as ``entelia-worker …`` (``worker_cli``)."""

import sys

from .worker_cli import main

if sys.argv[1:2] != ["worker"]:
    sys.exit("usage: python -m entelia_std worker [--packages …] <engine-url> <token-file> <config.json> [id]")
main(sys.argv[2:])
