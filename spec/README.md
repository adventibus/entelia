# Canonical specification

Language-independent definitions every implementation and SDK follows ([semantics plan](../docs/plans/0.0.2-semantics.md)).

| Directory | Holds |
|---|---|
| `types/` | identities, values, events, refs, requests |
| `operations/` | every operation: guard, effect, atomic scope, failure |
| `sdk/` | every SDK function → the operations it produces; shared vectors |
| `protocol/` | wire protocol and management API |
| `stdlib/` | standard agents and effects |
