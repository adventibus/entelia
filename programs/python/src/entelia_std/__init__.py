"""The shared library of the standard Entelia packages (docs/spec/programs.md): the SEL protocol,
the program base (``Std``, ``ToolService``), the Worker runtime, the adapters, the contract
checkers, and the package loader. The programs themselves are in the executor packages
(``packages/``), found through the entry point group ``entelia.programs``."""

from .runtime import serve
from .standard import m0

__all__ = ["m0", "serve"]
