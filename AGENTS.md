# Repository rules (`entelia`)

The workspace rules in `../CLAUDE.md` also apply (branches, versions, releases).

## Formal baseline

- The semantics are those of `adventibus/entelia-formal` **0.1.2**, tag `v0.1.2` (`b43a0f2`). This repository implements them and does
  not redesign them. No `formal/` directory, Lean or TLA+ mirrors, or competing specifications here.
- A semantic question is answered from the formal specification. If the implementation seems to
  need a semantic change, stop and report it; do not decide it in code.
- 0.1.2 over `v0.1.1` (`157f1ae`), as the Engine sees it: DEM D13 adds the `forget` transition and
  restorable points (a restore to a forgotten point is refused), with the horizon policy and its
  representation (D-R5, D-R6) and the arrival locality of D-R2 on views; D14 (additivity and
  commutation of commits) and D15 (locality of transitions, distributed executions) are theorems
  about the existing transitions; the CEM Engine API gains `forget` (K4). No other transition,
  state or label changed. The final release `b43a0f2`
  replaces earlier ones of the same version: `a2ff65c` differs from it in SEL10, SEL11, SEL-6 and SEL-18; `1912d7b` only in names and
  text. It says each contract by its name; the labels cited here (E8, D13, K4, SEL10, …) are those of `1912d7b`, mapped to the names in
  Formal's `reports/naming/labels.tsv`. The specification is frozen. Citations of `v0.1.1` (and of `c6e3dbb`, the `v0.1.0` names) stay valid.

## Architecture

- **Type-blind Engine.** The Engine exposes only the DEM transitions: acquire, commit (empty
  included), release, revoke, restore, forget ([`docs/spec/api.md`](docs/spec/api.md)). It never
  interprets messages or types.
- **Root is not the Engine.** User, Root (a Generic Registry), the Generic Provider and every other
  executor are ordinary programs on the public API: no store shortcut, privileged operation or
  special right.
- **Product independence.** `entelia-engine` depends on contracts it defines (Store, Clock,
  Notifier, Scheduler), never on a database, network stack, async runtime or framework. Products are bound in
  adapter crates (`entelia-store-sqlite`, `entelia-server`) and the SDK
  ([`docs/architecture.md`](docs/architecture.md) §0.1).
- **No management primitives.** Create, register, discover, connect and stop are local executions
  of programs, never Engine operations.
- **Scope.** Milestone 1 (complete) is the execution infrastructure (Engine, Store, API, Worker
  SDK), including the complete C9 Standard Program Model in the SDK
  ([`docs/plans/milestone-1.md`](docs/plans/milestone-1.md)). The production Core and SEL programs,
  their protocols and SDK libraries follow the integration gate of that plan, which Milestone 2
  starts with. SEL adds no Engine semantics (`sel.md` SEL0): the Engine stays as it is unless a
  contract is shown unrealizable on it. Scope and exclusions: `docs/overview.md`.
- **Decisions.** Each decision has one source of truth ([`docs/specification.md`](docs/specification.md)).
  Implementation choices are made in `docs/architecture.md`, not in code.

## Branches and versions

- Work goes through `feature/*`, `fix/*`, `docs/*`, `chore/*` into `develop`. `main` holds releases
  only and is created at the first release.
- Never bump versions, rewrite `main`, create or delete tags, or delete branches without an
  explicit maintainer request.
