# Core semantic realization

**Status: draft outline; to be completed before Phase 8.** The requirement is fixed in
[`milestone-1.md`](../plans/milestone-1.md) (acceptance criteria 13–15, Phase 8); this document
will hold its specification.

## Purpose

Milestone 1 shows that the execution infrastructure, unchanged, realizes the compositional
execution environments of Entelia-Core: programs written with the SDK discover, create, connect
and configure one another, and keep their meaning across Worker replacement, failures and restore.
The Engine knows no Registry, Provider or environment.

## To be specified here

1. **Semantic witnesses** — the test-only programs: User and Root-like bootstrap, Generic
   Registry, Generic Provider, leaf executors, shared and environment-specific services,
   session-like environments; each with the Core contract it must satisfy and its test-only
   message contract (illustrative, non-normative).
2. **Scenarios** — the thirteen scenarios of Phase 8, each with its set-up `M0`, Worker placement,
   failures injected, and assertions: logical (oracle) and program-level (composition).
3. **Core runs** — Runs A–E and `AdminRun` (`v0.1.0`), reviewed and realized here where they
   exercise composition.
4. **Traceability matrix** — every applicable definition, program obligation and theorem of Core
   C3–C7 and C9 (and the C9 guarantees P-1–P-7) mapped to scenarios and assertions; contracts
   without a realization scenario listed with the reason.

## Boundary

Witnesses fix no production protocol, encoding, SDK library or SEL contract (Session,
Authorization, Agent, Tool, Workspace, Sandbox). Delegated registry lookup and session-like
environments are composition policies built on Core's contracts, not new Core rules. The tests are
realization and conformance tests under the formal hypotheses, not a proof about the
implementation.
