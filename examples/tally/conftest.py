"""Tested like the SDK: a real ``entelia-server`` per test and every transition replayed on the oracle
(``sdk/python/tests/conftest.py``). The package itself runs only in the environments the host makes."""

from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SDK = HERE.parents[1] / "sdk" / "python"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(SDK))

from tests.conftest import *  # noqa: E402, F403 — the fixtures and hooks of the SDK's tests
