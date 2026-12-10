# Where each decision lives

One source of truth per decision. Other documents link to it instead of restating it.

| Question | Source of truth | Status |
|---|---|---|
| Execution semantics: steps, rights, views, realization, Executable, journal, restore, names, Core contracts; SEL contracts | `adventibus/entelia-formal` `v0.1.1` (`157f1ae`) | released; changed only there |
| Purpose, scope, terminology, Milestone 1 deliverables and exclusions | [`overview.md`](overview.md) | approved in principle; Phase 1 |
| Design criteria, product independence, component boundaries, every implementation choice the formal specification leaves open | [`architecture.md`](architecture.md) | approved in principle; Phase 2 |
| Engine: values, transitions and their transactions, legality, realization, Executable, offers, receipts, restore, concurrency, logical snapshot | [`spec/engine.md`](spec/engine.md) | Phase 3 draft |
| Store contract, logical data model, conformance suite | [`spec/store.md`](spec/store.md) | Phase 3 draft |
| SQLite backend: schema, transactions, durability, backend tests | [`spec/store-sqlite.md`](spec/store-sqlite.md) | Phase 3 draft |
| Scheduling: the Scheduler contract and the default policy `fair` | [`spec/scheduler.md`](spec/scheduler.md) | Phase 3 draft |
| Configuration and composition; the semantics / policy / mechanism split per concern | [`architecture.md`](architecture.md) §0.2, §6 | Phase 3 draft |
| Worker behaviour: K3 loop, leases, lost responses, failures | [`spec/worker.md`](spec/worker.md) | Phase 3 draft |
| API semantics, operation by operation | [`spec/api.md`](spec/api.md) | Phase 3 draft |
| API representation | [`../api/openapi.yaml`](../api/openapi.yaml) | Phase 3 draft; agrees with `spec/api.md` |
| Python SDK public interface | [`spec/sdk.md`](spec/sdk.md) | Phase 3 draft |
| Verification: correspondence, formal runs, oracle, properties, conformance, concurrency, failures | [`spec/verification.md`](spec/verification.md) | Phase 3 draft |
| Encodings (wire, program data, Engine values, store physical) | `architecture.md` §3.13; vectors in `tests/vectors/encoding/`, `tests/vectors/engine/` | Phase 3 draft |
| Formal runs as data | `tests/vectors/runs/` | Phase 3 draft |
| Core semantic realization: witnesses, scenarios, traceability to Core | [`spec/core-realization.md`](spec/core-realization.md) | draft; reviewed before Phase 8 |
| Core and SEL program contracts in this implementation: review, programs, protocol, security, user integration | [`spec/integration-review.md`](spec/integration-review.md), [`spec/programs.md`](spec/programs.md), [`spec/security.md`](spec/security.md), [`spec/user-api.md`](spec/user-api.md) | Milestone 2 Phase 0 draft |
| Core protocol messages (superseded) | [`spec/core-protocol.md`](spec/core-protocol.md) | superseded by `spec/programs.md` §3 |
| Milestone 2 phases, acceptance scenarios, status | [`plans/milestone-2.md`](plans/milestone-2.md), [`plans/milestone-2-status.md`](plans/milestone-2-status.md) | Phase 0 draft; first realization |
| Phases, gates, acceptance criteria, reset procedure | [`plans/milestone-1.md`](plans/milestone-1.md) | draft |

**Four kinds of statement, kept apart.**

- **Formal requirements**: semantics. Cited by section and Lean name; never restated as new rules.
- **Implementation choices**: physical decisions the formal specification leaves open (storage,
  transport, encoding, offers, leases, inbox, receipts). Decided in `architecture.md` §3.
- **Product bindings**: SQLite, HTTP framework, `cbor2`, log exporters. Confined to the adapter
  crates and the SDK; replaceable without changing the Engine (`architecture.md` §0.1).
- **Operational policies**: scheduling, leases, retries, checkpoints, limits. Physical, configurable,
  never part of the semantics; safety holds under every policy (`architecture.md` §0.2).

**Precedence.** Formal specification, then `architecture.md`, then the Phase 3 specifications,
then code. A conflict is a defect of the lower document. If the implementation seems to need a
semantic change, it is reported and decided in `entelia-formal`, never here.
