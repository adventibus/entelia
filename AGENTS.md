# Repository rules (`entelia`)

The workspace rules in `../CLAUDE.md` also apply (branches, versions, releases).

## Formal baseline

- The semantics are those of `adventibus/entelia-formal` **`v0.1.0`** (`main` at `c6e3dbb`). This
  repository implements them and does not redesign them. No `formal/` directory, Lean or TLA+
  mirrors, or competing specifications here.
- A semantic question is answered from the formal specification. If the implementation seems to
  need a semantic change, stop and report it; do not decide it in code.
- `c6e3dbb` is the replacement `v0.1.0` release, which follows the formal naming refactor. It
  replaces `9d3b2d1`, the first `v0.1.0`, which was withdrawn. The semantics did not change: the
  semantic audit found 7,519 of 7,519 constants equal (`reports/naming/audit/` in
  `entelia-formal`). Old → new Lean names are in `reports/naming/correspondence.tsv`. Citations
  here use the `c6e3dbb` names, module paths and labels; the labels are unchanged (two notations were renamed: `TermSide` → `TermCond`, `Ref_E` → `Cre_E`).

## Architecture

- **Type-blind Engine.** The Engine exposes only the DEM transitions: acquire, commit (empty
  included), release, revoke, restore ([`docs/spec/api.md`](docs/spec/api.md)). It never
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
- **Scope.** Milestone 1 is the execution infrastructure (Engine, Store, API, Worker SDK), in the
  phases of [`docs/plans/milestone-1.md`](docs/plans/milestone-1.md), including the complete C9
  Standard Program Model in the SDK. Core and SEL programs, their protocols and SDK libraries come
  after the integration gate in that plan; SEL is formalized in parallel. Scope and exclusions:
  `docs/overview.md`.
- **Decisions.** Each decision has one source of truth ([`docs/specification.md`](docs/specification.md)).
  Implementation choices are made in `docs/architecture.md`, not in code.

## Branches and versions

- Work goes through `feature/*`, `fix/*`, `docs/*`, `chore/*` into `develop`. `main` holds releases
  only and is created at the first release.
- Never bump versions, rewrite `main`, create or delete tags, or delete branches without an
  explicit maintainer request.
