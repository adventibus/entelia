"""The Core realization's system tests (``docs/spec/core-realization.md``): a real ``entelia-server``
per test, every response checked against ``api/openapi.yaml``, every transition replayed on the
oracle (the SDK's fixtures, ``sdk/python/tests/conftest.py``), and the witnesses run by several
Worker processes, any of which may run any witness."""

from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SDK = HERE.parents[1] / "sdk" / "python"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(SDK))

import pytest  # noqa: E402

from tests.conftest import *  # noqa: E402, F403 — the fixtures and hooks of the SDK's tests

from harness import System  # noqa: E402


@pytest.fixture
def system(start_server, tmp_path: Path):
    """``system(m0, workers=3, config=None)``: a server on the oracle and Worker processes. Its
    Workers are stopped before the server's oracle replay, and none may have logged a program
    failure."""
    systems: list[System] = []

    def make(m0: dict, workers: int = 3, config: dict | None = None) -> System:
        server = start_server(m0, {"lease.reaper_interval_ms": 200, **(config or {})}, oracle=True)
        s = System(server, tmp_path / f"system{len(systems)}")
        systems.append(s)
        for _ in range(workers):
            s.start_worker()
        return s

    yield make
    problems = []
    for s in systems:
        problems += s.shutdown()
    assert not problems, problems
