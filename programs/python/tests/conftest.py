"""Fixtures: the SDK's server fixtures (a real ``entelia-server`` behind the recorder, the history
checked on the oracle when the test ends), and a standard deployment on it."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path[:0] = [str(HERE), str(REPO / "sdk" / "python"), str(REPO / "sdk" / "python" / "src"),
                str(REPO / "programs" / "python" / "src")]

from tests.conftest import *  # noqa: E402, F403 — the SDK's fixtures and hooks

from deployment import deployment  # noqa: E402, F401
