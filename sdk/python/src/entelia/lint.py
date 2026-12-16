"""Checks a program's declarations that the SDK cannot enforce at run time (sdk.md §6.4).

**Failure contract.** Every production program declares what a failure leads to: a refusal
transition (``StandardProgram.refused``, or ``@transition(on_refusal=True)`` in the Program API),
or, without one, a statement of its behaviour in ``failure_contract`` (for example: "a failing
step is retried; the executor is reported stuck, and its callers wait"). The SDK never imposes a
failure state; without a refusal transition the executor stays as it is and is reported ``stuck``.

``failure_contract_problems(programs)`` lists the programs that declare neither; a program
repository's tests call it on every program it ships (``assert not failure_contract_problems(…)``),
and ``Worker(require_failure_contracts=True)`` refuses to host them.
"""

from __future__ import annotations

from collections.abc import Iterable
from typing import Any


def declares_refusal(program: Any) -> bool:
    """The program declares a refusal transition."""
    return bool(getattr(program, "declares_refusal", False))


def failure_contract_problems(programs: Iterable[Any]) -> list[str]:
    """One line per program (instance or class) that declares no failure contract."""
    problems = []
    for p in programs:
        program = p() if isinstance(p, type) else p
        statement = getattr(program, "failure_contract", None)
        if declares_refusal(program):
            continue
        if isinstance(statement, str) and statement.strip():
            continue
        problems.append(f"{getattr(program, 'type', type(program).__name__)}: no failure contract (declare a "
                        "refusal transition, or state 'failure_contract')")
    return problems
