"""Standard Core and SEL programs for Entelia (docs/spec/programs.md). Independent of any
application and of physical Worker identities: any Worker hosting ``standard.PROGRAMS`` may run
any of them."""

from .runtime import serve
from .standard import PROGRAMS, m0

__all__ = ["PROGRAMS", "m0", "serve"]
