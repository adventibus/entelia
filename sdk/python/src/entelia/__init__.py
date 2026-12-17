"""Entelia Python SDK (docs/spec/sdk.md), at two levels.

- **Standard**, imported from here: a program is a ``State`` and a ``StandardExecutor``, with ``@handle`` for what it
  reads, ``@state`` for what it does in each control state, and ``ctx.commit()`` in between. ``Worker`` runs programs.
- **Raw**, ``entelia.raw``: an ``Executor`` is given an ``Activation`` and commits ``Execution``s, the steps of Formal.

Below them, for tools and tests: ``entelia.wire`` (values), ``entelia.codec`` (program data), ``entelia.client`` (the HTTP
API). ``entelia.testing`` runs programs without an Engine, and with one.
"""

__version__ = "0.1.0"

from .budget import DEFAULT_BUDGET, Budget  # noqa: E402
from .errors import BudgetExceeded, Refusal, RetryLater, StopWorker, Transient  # noqa: E402
from .schema import field  # noqa: E402
from .standard import (  # noqa: E402
    HandlerContext,
    Message,
    StandardExecutor,
    State,
    TransitionContext,
    Unhandled,
    handle,
    on_input,
    on_refusal,
    state,
)
from .wire import Endpoint  # noqa: E402
from .worker import Worker, WorkerFatal, current  # noqa: E402

__all__ = [
    "DEFAULT_BUDGET", "Budget", "BudgetExceeded", "Endpoint", "HandlerContext", "Message", "Refusal", "RetryLater",
    "StandardExecutor", "State", "StopWorker", "TransitionContext", "Transient", "Unhandled", "Worker", "WorkerFatal",
    "current", "field", "handle", "on_input", "on_refusal", "state",
]
