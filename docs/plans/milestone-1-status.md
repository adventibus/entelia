# Milestone 1 — implementation status

The running record of the Milestone 1 implementation ([`milestone-1.md`](milestone-1.md)), kept so
that any session can resume. Updated with every merged increment. Authority, in order:
`entelia-formal` `v0.1.0` (`9d3b2d1`), the approved architecture and specifications, the
acceptance criteria, the plan, then the code.

**Working mode (since 2026-12-08).** Goal-driven: each increment is implemented on a feature
branch with its tests, reviewed independently, and merged into `develop` once verified. Human
approval is required only for the stop conditions of the goal (formal or specification conflict,
architecture or scope change, breaking API change, unresolvable correctness issue, no progress,
destructive repository operation, release).

## Phase 4 — Reference runtime

| # | Increment | PR | State | Verification |
|---|---|---|---|---|
| 1 | Workspace, Engine values, Engine-values encoding (§1) | #1 | merged | 15 encoding vectors both ways; strict decoder; CI with dependency boundary |
| 2 | Local legality `LExec_n` (§4, D3) | #2 | merged | rule tests; 17 formal-run commits; composition and conservation properties; independent review (no blocking) |
| 3 | Realization, `Upd^ρ`, replay (§5, D5) | #3 | in review | rule tests (arrivals, hidden endpoints, renaming, self-targets); the whole formal run end to end (12 observations, 17 records, restore by replay); D-T at the DEM property; mutation check |
| 4 | Contracts and transitions: Store, Clock, Notifier, Scheduler; acquire, commit, empty commit, release, revoke, leases, restore, receipts, Executable (§2–3, §6–8, §10–15) | — | next | |
| 5 | Scheduling policies: `fair`, test schedulers `random`, `adversarial` (`scheduler.md`) | — | | |
| 6 | `entelia-store-sqlite` and the Store conformance suite (`store.md`, `store-sqlite.md`) | — | | |
| 7 | `entelia-test-oracle`; differential and property tests over histories (`verification.md`) | — | | |

Phases 5–8 (durable runtime, server and API, SDK, system verification) follow the plan.

## Decisions taken during implementation

- **`count_limit`** (PR #2): counts are `u64`; an effect beyond `2^64 − 1` is refused before any
  effect, as a representation limit, not a D3 premise. engine.md §4, api.md §3.2, OpenAPI.
- **`empty_execution`** (PR #2): D3's `m ≥ 1`; internal only, a commit routes `[]` to §3.3.
- **Dependency boundary** (PR #1): CI forbids storage drivers, network/HTTP stacks, async
  runtimes, frameworks and cloud SDKs in `entelia-engine`; general-purpose crates are allowed
  when justified. Test-only crates: `serde_json`, `proptest`.
- **Resources trait** (PR #3): realization and replay change the resource state only through
  `realization::change::apply`, over a `Resources` trait implemented in memory (replay, tests)
  and, from increment 4, over a Store transaction.

## Known issues

None open.
