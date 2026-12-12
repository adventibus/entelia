"""Entelia Python SDK (docs/spec/sdk.md), at two levels.

- **Program API** (sdk.md §7), imported from here: a program is a ``State`` class and a
  ``Program`` with ``@handle`` / ``@on_input`` handlers, ``@transition`` bodies building a
  ``Transaction``, ``@invariant`` / ``@initial`` predicates; ``Worker`` runs programs.
- **Raw API**: ``entelia.wire`` (values), ``entelia.codec`` (program data), ``entelia.client``
  (the HTTP API), ``entelia.execution`` (local executions with local legality). The C9 layer the
  Program API compiles to is ``entelia.program`` (sdk.md §4).
"""

__version__ = "0.1.0"

from .declarative import (  # noqa: E402
    ABSENT,
    OWN,
    Fragment,
    Idle,
    Keyed,
    Message,
    Program,
    State,
    Transaction,
    derived,
    field,
    handle,
    initial,
    invariant,
    on_input,
    transition,
)
from .wire import Endpoint  # noqa: E402
from .worker import Worker  # noqa: E402

__all__ = [
    "ABSENT", "OWN", "Endpoint", "Fragment", "Idle", "Keyed", "derived", "Message", "Program", "State", "Transaction", "Worker", "field", "handle",
    "initial", "invariant", "on_input", "transition",
]
