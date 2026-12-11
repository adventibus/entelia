"""Running the standard programs on a Worker (docs/spec/programs.md §1).

``serve(engine, token, programs, config)`` runs an SDK Worker hosting the programs with two
Worker-side obligations the programs rely on:

- **the current right** (H_NR, programs.md §6.2): the identity ``x`` of the right an activation runs
  under, readable by the program during that activation (``current_right()``). A non-repeatable
  invocation is made only under the right that recorded its intent;
- **exposure of run-time executors** (user-api.md §2.2): a program whose state names an alias
  (``alias_of``) is bound to it with the exposure credential before it runs. Identities of spawned
  executors are the Engine's (``at(η, record, step)``), known to the Worker that holds their right.

Adapters are configured per Worker in a JSON file (``config``); secrets stay there or in files it
names, never in committed data.
"""

from __future__ import annotations

import contextvars
import json
import logging
import threading
from pathlib import Path
from typing import Any, Sequence

import httpx
from entelia.codec import decode_typed
from entelia.worker import Backoff, Worker

log = logging.getLogger("entelia_std")

_right: contextvars.ContextVar[int | None] = contextvars.ContextVar("entelia_std_right", default=None)
_config: dict[str, Any] = {}
_invoked: dict[tuple, Any] = {}  # (x, record key) → result: at most one invocation per right
_lock = threading.Lock()


def current_right() -> int | None:
    return _right.get()


def config() -> dict[str, Any]:
    return _config


def configure(values: dict[str, Any]) -> None:
    _config.clear()
    _config.update(values)


def once(x: int, key: Any, invoke: Any) -> Any:
    """``invoke()`` at most once for ``(x, key)`` in this Worker process: a transition computed
    again under the same right sees the first result (H_NR)."""
    k = (x, json.dumps(key, sort_keys=True))
    with _lock:
        if k in _invoked:
            return _invoked[k]
    result = invoke()
    with _lock:
        return _invoked.setdefault(k, result)


class StdWorker(Worker):
    def __init__(self, engine: str, programs: Sequence[Any], **kw: Any) -> None:
        super().__init__(engine, programs, **kw)
        self._bound: set[str] = set()
        self._exposure = None
        token_file = _config.get("exposure_token_file")
        if token_file:
            self._exposure = httpx.Client(base_url=engine, timeout=30, headers={
                "Authorization": f"Bearer {Path(token_file).read_text().strip()}"})

    def _activate(self, right: Any) -> None:  # noqa: ANN401
        token = _right.set(right.x)
        try:
            self._expose(right)
            super()._activate(right)
        finally:
            _right.reset(token)

    def _expose(self, right: Any) -> None:
        decoded = decode_typed(right.view.data)
        program = self.programs.get(decoded[0]) if decoded else None
        alias_of = getattr(program, "alias_of", None)
        if alias_of is None:
            return
        alias = alias_of(decoded[1])
        if not alias or alias in self._bound or self._exposure is None:
            return
        r = self._exposure.put(f"/v1/exposure/{alias}",
                               json={"executor": right.executor, "worker": right.worker, "right": right.x})
        r.raise_for_status()
        self._bound.add(alias)
        log.info("bound alias %s to %s", alias, right.executor)


def serve(engine: str, token: str, programs: Sequence[Any], cfg: dict[str, Any] | None = None,
          **kw: Any) -> StdWorker:
    """A Worker for ``programs`` with the standard runtime; call ``run()`` or ``start()``."""
    configure(cfg or {})
    kw.setdefault("backoff", Backoff(0.02, 0.5))
    kw.setdefault("idle_retry_ms", 300)
    kw.setdefault("error_retry_ms", 300)
    return StdWorker(engine, programs, token=token, **kw)
