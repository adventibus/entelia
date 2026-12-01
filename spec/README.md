# Canonical specification

Language-independent definitions every formalization, implementation, and SDK follows.

| Directory | Holds |
|---|---|
| `semantics/` | **normative source of truth** (once designer-approved): D0 constitution, D1 canonical domains, D2 normative operations & traces, baseline inventory, and open-decisions register |
| `types/` | wire JSON encodings of identities, values, events, refs, requests (subordinate to `semantics/`) |
| `operations/` | (superseded pre-v4 stub; see `semantics/baseline-inventory.md`) |
| `sdk/` | every SDK function → the operations it produces (subordinate to `semantics/`) |
| `protocol/` | (superseded pre-v4 stub; see `semantics/baseline-inventory.md`) |
| `stdlib/` | (superseded pre-v4 stub; see `semantics/baseline-inventory.md`) |
