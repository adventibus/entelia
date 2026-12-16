# Milestone 1 — Entelia execution infrastructure

**Status:** approved (2026-12-07); Phases 0–3 complete, implementation from Phase 4. **Goal:** a reliable, durable execution infrastructure on which
arbitrary programs, written with the SDK, run on Workers connected to an unchanged Engine, with the
semantics of `entelia-formal` `v0.1.0` (`c6e3dbb`). Scope and exclusions:
[`../overview.md`](../overview.md) §6. Design: [`../architecture.md`](../architecture.md).

## Acceptance criteria

1. Any program can be written with the SDK, at Level 1 or Level 2, without changing the Engine.
2. Independent Worker processes connect to the Engine through the standard API.
3. Only executable executors are offered, and while Workers ask for work, every executor that stays
   executable is eventually offered (E12 selection and opportunity fairness); no busy loop on
   exposed executors.
4. Several Workers execute different executors concurrently; a legal commit is never rejected
   because others committed since its observation (D-T at the DEM).
5. Every commit is atomic and applied at most once (D-3); a Worker can learn the outcome of a
   commit whose response it lost (`applied`, `rolled_back`, `not_applied`).
6. After a Worker fails or loses its lease, another Worker continues from the committed state.
7. After the Engine process is killed, every acknowledged commit is present and nothing partial is.
8. Restore replays a journal prefix, increments the generation, ends every right and never reuses
   an allocation name.
9. Conformance is checked: the formal concrete runs replay exactly; random histories agree with the
   independent oracle on logical state after every transition.
10. **Product and policy independence:** a new storage backend, transport, clock, notifier or
    scheduling policy can be added without changing the Engine's execution algorithms — it
    implements a contract (Store, Clock, Notifier, Scheduler) or the API, and passes that
    contract's tests. Shown by: the store conformance suite (SQLite in memory and on file); the
    Scheduler policy-independence tests with three policies; the API interoperability test with a
    Worker written without the SDK; and, as one supporting check, CI confirming that
    `entelia-engine` depends on no database, network, async runtime or framework crate.
11. A developer can install, start a server, and run the reference Workers from the documentation.
12. **Configuration:** every operational policy and parameter is set in the server's configuration
    with validated defaults; none is hard-coded into the execution semantics; the defaults alone
    give a complete system.
13. **Core composition realizability:** programs written with the SDK — test-only semantic
    witnesses of the User and Root bootstrap, the Generic Registry, the Generic Provider and leaf
    executors — construct and reconfigure execution environments dynamically, through ordinary
    local executions only: discovery, provisioning, handover, environment delivery, acceptance
    and execution (C6.4), all four initial environments E0–E3 (C6.1), several independent
    session-like environments exposing different providers and capabilities. No Engine
    specialization: no privileged executor, program-specific endpoint or cross-executor state
    access.
14. **System and Worker independence:** the logical state of environments and executors does not
    depend on which Worker runs them, on Worker replacement or restart, or on how a Worker is
    implemented (an SDK Worker and one written against the API alone interoperate).
15. **Core semantic correspondence:** the realization scenarios of the provisioning, discovery,
    environment delivery, composition, reconfiguration and recovery contracts of Core C3–C7 and
    C9 run on the real Engine, SQLite Store, HTTP API and SDK, are checked by the oracle on logical
    state and separately on program-level and composition properties, and are traced to those
    contracts and the Core runs in a traceability matrix (`spec/core-realization.md`). These are
    conformance and realization tests under the formal hypotheses, not a proof about the
    implementation.

## Phases

Each phase ends with a review gate. After Phase 0, work goes through short-lived branches into
`develop`.

### Phase 0 — Reset and archive

**Done on 2026-12-07, each remote step with the maintainer's approval.** The detailed record
(paths, ref lists, checksums) is kept with the maintainer's off-repository backup, not here.

1. **Working tree.** The previous clone's working tree (staged, unstaged and untracked files) was
   archived as a checksummed tarball and committed on a branch `archive/worktree-2026-12-07`.
2. **Git refs.** A full bundle of every ref, with the stash kept as branch `archive/stash-0`.
3. **Restore test.** A clone from the bundle had every ref of the original; the tarball matched
   the working tree.
4. **Remote inventory.** Release `v0.0.1` and its assets, pull requests, workflows, the three GHCR
   packages (`entelia`, `entelia-engine`, `charts/entelia`) and references from sibling projects
   were recorded.
5. **(R) Rename** `adventibus/entelia` → `adventibus/entelia-archive`: refs, pull requests,
   workflows, the release (assets checked against their recorded digests) and the packages carried
   over.
6. **(R) Complete the archive.** The local-only branches, the `archive/*` branches and the stash
   branch were pushed (no force, no tags, no workflow triggered); every ref was checked against the
   backup.
7. **Dependents: no repinning.** `entelia-app` will be rebuilt on the new Engine and API, keeping
   only its visual and UI/UX design; compatibility with Engine `v0.0.1` is not a requirement.
   `entelia-app` and `entelia-agents` are left unchanged and are not redesigned during Milestone 1.
8. **(R) Packages** stay linked to `entelia-archive`, unchanged. The new project publishes under
   names that do not collide with them, decided at its first release.
9. **(R) New repository** `adventibus/entelia`, public, created empty; this ended GitHub's
   redirect from the old name.
10. **Root commit** on `develop` with only the approved documents and test vectors; `develop` is
    the default branch; `main` is created at the first release (workspace rules). No license yet:
    licensing is a separate, later decision.

No package, image, tag or release was deleted.

**Gate:** the restore test passes; archive refs equal local refs; the inventory is recorded; the
release and the GHCR packages are reachable under the archive; the new repository has one root
commit. Compatibility of legacy dependents with the archived Engine is not part of the gate.

### Phase 1 — Project definition

- **Deliverable:** [`../overview.md`](../overview.md).
- **Gate:** the maintainer approves the document.

### Phase 2 — Architecture

- **Deliverable:** [`../architecture.md`](../architecture.md).
- **Gate:** the maintainer approves the document (approved in principle on 2026-12-07, on a summary).

### Phase 3 — Implementation specifications

- **Deliverables** (drafts written 2026-12-07, uncommitted, for review):
  [`../spec/engine.md`](../spec/engine.md), [`../spec/store.md`](../spec/store.md),
  [`../spec/store-sqlite.md`](../spec/store-sqlite.md), [`../spec/worker.md`](../spec/worker.md),
  [`../spec/api.md`](../spec/api.md) with [`../../api/openapi.yaml`](../../api/openapi.yaml),
  [`../spec/sdk.md`](../spec/sdk.md), [`../spec/scheduler.md`](../spec/scheduler.md),
  [`../spec/verification.md`](../spec/verification.md), `tests/vectors/` (program-data and
  Engine-values encoding vectors; `CEM/Run.lean` transcribed).
- **Gate:** an independent review against the formal baseline finds no blocking issue; every
  operation, table and algorithm names its formal source or its decision; formal requirements,
  implementation choices and product details are kept apart
  ([`../specification.md`](../specification.md)); the open decisions listed in the review report are
  settled.

### Phase 4 — Reference runtime

- **Tasks:** Cargo workspace and CI (including the dependency check of criterion 10);
  `entelia-engine` (types, legality, realization, transitions, Executable, journal, identities,
  restore without checkpoints, the Store, Clock, Notifier and Scheduler contracts, the `fair`
  policy and the test schedulers); `entelia-store-sqlite` (in-memory and file);
  the store conformance suite; `entelia-test-oracle`.
- **Tests:** unit tests per premise and per step rule; store conformance; the formal run vector
  `CEM/Run.lean` on Engine and oracle, and the CEM scenario tests re-expressing `Execution/Run.lean`,
  `Distributed/Run.lean` and `Specialized/Run.lean` ([`verification.md`](../spec/verification.md) §3); property tests over random multi-Worker histories with illegal proposals and
  restores, compared on logical snapshots: ownership, `Replay(M0, J) = M`, `Rel` on held rights
  (D-4), name uniqueness (G3), message accounting (G5), Executable.
- **Acceptance:** criteria 4, 8, 9, 10 at the library level; Scheduler policy-independence tests.

### Phase 5 — Durable runtime

- **Tasks:** checkpoints and restore from them; receipts; durability settings.
- **Tests:** process kills during transitions (failure injection at every write and at fsync);
  acknowledged commits survive; restore from every checkpoint position agrees with the oracle;
  throughput and latency measured and recorded.
- **Acceptance:** criteria 5 (at the library level), 7, 8.

### Phase 6 — Server

- **Tasks:** composition root and configuration file (`architecture.md` §6); Engine API, External
  API with inbox and outbox, admin plane; leases, reaper and the start rule for unleased rights;
  long-poll with re-check; tokens; `init`, `serve`, `verify`, `backup`.
- **Tests:** every response conforms to the OpenAPI document; each response is a legal transition
  per the oracle; zombie commit after lease expiry; lost commit response and outcome query; restore
  during activations; restart with held rights; no busy loop on exposed executors.
- **Acceptance:** criteria 2, 3, 5, 6, 12 over HTTP.

### Phase 7 — Python SDK

- **Gate before implementation (done, see the status file):** a review of `spec/sdk.md` against Core C9.2–C9.4 (the
  StandardProgram Lean definitions as review material, `v0.1.0` normative), and of
  `spec/verification.md` §8 against C9's guarantees P-1–P-7. The Standard Program Model is a
  first-class programming model, not only a translation: program state and its codec, control
  and its projection, typed input, initial state and its validity, `Admit`, handlers, normal
  transitions, `Rest`, the graphs `Rh` and `Rt`, optional invariants and refinement projections,
  and a replaceable program-level schedule (event order, batching, transition choice), distinct
  from Engine scheduling. Runtime checks are told apart from guarantees and author obligations;
  the Level 1 SDK stays. Known items: the final state is `t.state` when a transition is taken
  (`t.state or x_k` replaces falsy states); `Admit` and `Handle` see the same pre-event view;
  single-message channel events against C9's text and the Lean definition; typed spawn's initial
  state and type preservation; `Rest` alternatives exactly as in C9.3. The review confirms that
  an independent Worker can do the same with the standard API alone. No Engine or API change is
  expected; one found is a stop condition.
- **Tasks:** `wire`, `codec` (`cbor2` with the data-model checks and the vectors), `client`,
  `execution` (Level 1), `program` (Level 2, Core C9 translation), `worker` (K3 loop, leases,
  capacity, outcome queries).
- **Tests:** SDK-built executions checked locally and by the Engine; encoding vectors; C9's
  P-1–P-7 as SDK and system tests (several handlers in one commit, handler-only and
  transition-only commits, deferred admission, deferred work, graph conformance and violations,
  invariants, typed spawn, atomic intake, Worker replacement, restore); formal runs reproduced by
  Python Workers over HTTP.
- **Acceptance:** criterion 1.

### Phase 8 — Reference programs, Core semantic realization, system tests

- **Specification first:** `spec/core-realization.md` — the semantic witnesses, their test-only
  message contracts, the scenarios below with their assertions, and the traceability matrix from
  Core C3–C7 and C9 (definitions, obligations, theorems, Lean runs at `v0.1.0`) to scenarios and
  assertions. The Core Lean runs (Runs A–E, `BootstrapRun`) are reviewed and their realization
  scenarios brought into this phase.
- **Tasks:** the reference programs (`architecture.md` §2.6); the semantic witnesses (User and
  Root-like bootstrap, Generic Registry, Generic Provider, leaf executors, shared and
  environment-specific services, session-like environments), written with the SDK, using the
  Standard Program Model where it fits; system tests with several Worker processes, killed
  Workers, a killed server, restores.
- **Scenarios:** (1) dynamic bootstrap: from User and Root only, the system is built by ordinary
  executions; (2) registry creation, registration, unregistration, lookup, refusal, independent
  connection establishment; (3) delegated lookup through an accessible parent registry after a
  local miss — a composition policy, not a Core rule; (4) provider-based creation: typed initial
  state, exact initial capabilities, refusal without creation, handover to the requester, a child
  using a registry other than the provider's; (5) E0–E3; (6) environment delivery, acceptance,
  inheritance, framing, self-referencing registries; (7) independent session-like environments
  with different provider configurations for the same name; (8) a shared provider serving
  requesters of different environments without imposing its own environment; (9) isolation by
  owned endpoints — knowing a name grants nothing — and explicit cross-environment sharing by
  passing an endpoint; (10) reconfiguration: existing connections kept, new lookups follow, names
  change no identity or lifecycle, ending a provider ends no child; (11) Workers replaced and
  re-placed freely, an API-only Worker alongside SDK Workers, no executor bound to a Worker;
  (12) system-wide recovery: a failure during registration, spawn or before environment delivery
  leaves nothing partial and resumes from committed state; restore before a reconfiguration or a
  creation; a late commit after restore is refused; (13) graceful dismantling and observed return
  where Core defines them.
- **Boundary:** witnesses and their message contracts are test-only and non-normative; they fix no
  production protocol, SDK library or SEL contract.
- **Acceptance:** criteria 1–8 and 13–15 end to end; every scenario of `spec/verification.md` §7a
  and §9a.

### Phase 9 — Verification and release gate

- Full suites green locally and in CI; independent review of the milestone against the formal
  baseline; developer documentation (criterion 11); a dev build tried by hand.
- Report to the maintainer. Version number, creation of `main` and tags only on an explicit request
  (workspace rules).

## After Milestone 1: the integration gate

Formal work on Entelia-SEL proceeds in parallel with Milestone 1, from the same `v0.1.0` Core;
neither assumes the other's open decisions. Milestone 1 ends at its own completion gate (Phase 9)
and does not continue into program implementation.

Milestone 1 realizes the Core composition semantics with test-only witnesses (Phase 8). The
production program-level work — the Core program libraries (User, Generic Registry with Root,
Generic Provider, environments, bootstrap `{u, Root}`), the Core protocol and its encodings,
system-level SDK libraries, and the SEL programs (Session, Authorization, Agent, Tool, Workspace,
Sandbox, model and external integrations) — is planned only after the gate, which requires:

1. Milestone 1 complete against its acceptance criteria;
2. the applicable SEL formal contracts complete and approved;
3. a unified review of the Core and SEL program-level contracts;
4. protocol, SDK-library and standard-program implementation specifications based on them.

Milestone 2's scope and order are decided then. The Core mathematical contracts stay
authoritative; deferring their implementation reopens nothing. Until the review, Core protocol
drafts stay non-normative, and no message
format, system API, program architecture or external technology is chosen for them. Workspace,
Sandbox and the like never become Engine primitives.

**Gate status (2026-12-10).** Condition 1: Milestone 1 complete (`milestone-1-status.md`).
Condition 2: Entelia-SEL released in `entelia-formal` `v0.1.1` (`157f1ae`); the maintainer adopted
`v0.1.1` as the baseline of Milestone 2. Conditions 3 and 4 are Phase 0 of
`milestone-2.md` (in [`entelia-sel`](https://github.com/adventibus/entelia-sel/blob/develop/docs/plans/milestone-2.md)).
