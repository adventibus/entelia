# Milestone 1 — implementation status

The running record of the Milestone 1 implementation ([`milestone-1.md`](milestone-1.md)), kept so
that any session can resume. Updated with every merged increment. Authority, in order:
`entelia-formal` `v0.1.0` (`c6e3dbb`), the approved architecture and specifications, the
acceptance criteria, the plan, then the code.

**Working mode (since 2026-12-08).** Goal-driven: each increment is implemented on a feature
branch with its tests, reviewed independently, and merged into `develop` once verified. Human
approval is required only for the stop conditions of the goal (formal or specification conflict,
architecture or scope change, breaking API change, unresolvable correctness issue, no progress,
destructive repository operation, release).

**Corrective phase (since 2026-12-08).** The maintainer accepted the semantic integrity and
root-cause audit ([`milestone-1-audit.md`](milestone-1-audit.md)) and decided Q1–Q12, recorded
there with the correction sequence. Corrections go through reviewed PRs, each naming the original
contract, the root cause, the affected paths and the regression strategy. PR #25 is closed apart
from its harness fix; PR #23 is reworked on the corrected verification.

**Scope freeze (since 2026-12-08).** The maintainer froze the corrective scope. What remains is the
Engine and Store, the Engine–Worker protocol (first), the SDK's C9 defects and the final
system verification on the existing tests, with every audit finding classified. Q5 is revised to
bounded recovery by finite leases. See "Scope freeze" in the audit.

## Phase 4 — Reference runtime

| # | Increment | PR | State | Verification |
|---|---|---|---|---|
| 1 | Workspace, Engine values, Engine-values encoding (§1) | #1 | merged | 15 encoding vectors both ways; strict decoder; CI with dependency boundary |
| 2 | Local legality `LExec_n` (§4, D3) | #2 | merged | rule tests; 17 formal-run commits; composition and conservation properties; independent review (no blocking) |
| 3 | Realization, `Upd^ρ`, replay (§5, D5) | #3 | merged | rule tests (arrivals, hidden endpoints, renaming, self-targets); replay checks every rule premise; the whole formal run end to end (12 observations, 17 records, restore by replay); D-T at the DEM and `u + α(p)` residual properties; term generated; mutation checks; independent review (no blocking, should-fixes applied) |
| 4 | Store contract; `entelia-store-sqlite`; Store conformance suite (`store.md`, `store-sqlite.md`) | #5 | merged | 32 conformance tests on file and memory stores; SQ-3, WAL, pool, panic, out-of-range tests; deciding an indeterminate commit (unit tests; checked by the reviewer with a fault-injecting VFS against the bundled SQLite); backend mutations caught; independent review (one blocking, fixed and re-reviewed) |
| 5 | Transitions over the Store: Clock, Notifier, Scheduler contracts; acquire, commit, empty commit, release, revoke, leases, restore, receipts, Executable (§2–3, §6–8, §10–15) | #7 | merged | the formal CEM run through the Engine compared literally, `verify` after each transition; premise order; refused commits change nothing; Executable; leases; restore and receipts; external boundary; offer events; random histories with `verify` after each transition, one right at a time and several at once; restore order, heartbeat and leases, delays, counter bound, invalid `M0`, `term` and revival; `verify` also checks records, generations and receipts; mutations caught (the review's five surviving mutants included); independent review (no blocking, should-fixes applied) |
| 6 | Scheduling policies: `fair`, test schedulers `random`, `adversarial` (`scheduler.md`) | #9 | merged | policy independence (random histories under four policies, selections inside `Executable_DEM`, `verify` after each transition; the Engine's random-history and concurrent-rights suites, with leases, under every policy); no logical effect (equal snapshots for the same named script); `fair` order, retry bound, idle exposed executors, no starvation (small); a hostile policy cannot stop the Engine, and a selection outside the list offers nothing; `fair` key reset on revoke, expiry and restore, delays cleared; `fair` mutations caught (the review's surviving mutants included); independent review (no blocking, should-fixes applied). The 10 000-executor starvation test runs with the Phase 5 benchmarks; lost notifications with the server's long-poll (Phase 6) |
| 7 | `entelia-test-oracle`; differential and property tests over histories (`verification.md`) | #10 | merged | `entelia-test-oracle` written from the formal text and Lean only (no Engine code read), replays the formal CEM run exactly; the CEM scenarios re-expressing `Execution/Run.lean` and `Distributed/Run.lean` (`tests/scenarios/`, expectations by hand) and the CEM run replay on Engine and oracle in lockstep; every rejection and the D5 cases unit-tested; differential driver: 12 histories of 200–2000 transitions per run on SQLite memory, file, and a Store that runs every transaction function twice; results and full logical snapshots equal after every transition; P-1–P-5, P-8, P-9, P-10 (membership) checked in the same histories; every coverage case of §4 reached (fixed seed, checked under other seeds); Engine mutants (read residual, dup target, spawn identity, touched on write) caught; independent review (no blocking; should-fixes applied: genuine hidden-dual and change-back counters with a targeted `Return` transition, wrong-worker and wrong-right releases, commits at a lease's end, P-4 across restores with outcomes, P-7 checked directly, at most one notice per transition on every backend; the review's three surviving Engine mutants now caught) |

## Phase 5 — Durable runtime

| # | Increment | PR | State | Verification |
|---|---|---|---|---|
| 8 | Checkpoints and restore from them (engine.md §9), `EngineConfig`; process kills (criteria 5, 7; SQ-1); I/O fault injection (SQ-2) | — | merged #11 | checkpoints at the interval, restore from the latest at or before the prefix, `verify` compares every checkpoint (state and `decl`s) with the replay from `M0`; restore to every position equal with checkpoints every record, every third and none; a wrong checkpoint is found and restore demonstrably starts from it; a checkpoint with wrong `decl`s is found; a checkpoint that fails for want of the store is counted and written later, `Corrupt` is reported; differential suite against the oracle with checkpoints every record and every third; a child process running leased acquires, commits, releases and restores is killed inside every write transaction, after every commit, at every `write` and `sync` call of SQLite (VFS wrapper), and by the parent at random times while it runs: `open` and `verify` pass, every acknowledged transition is there, a new Worker continues; a store without transactions is caught; a VFS wrapper fails every `write` and `sync` of a commit (and a sample of a 6 MB spilling one, and the WAL checkpoint after it): applied, rolled back and indeterminate all occur, crash copies at the fault and after the decision are committed states, an indeterminate commit is decided absent, a fault in the deciding transaction is `Unavailable` and the next decides; removing the deciding transaction is caught |
| 9 | Measurements: throughput, latency, restore time by checkpoint interval; defaults; the 10 000-executor starvation test | — | merged #12 | `measure` example and `docs/measurements/phase-5.md`: one transition ≈ one `fsync` (~1 ms; ~311 activations/s), flat with 4 and 16 Workers (single writer); offered acquire flat from 1 000 to 100 000 executors; restore replay ~2 µs/record, state rewrite dominates with many executors; default checkpoint interval 10 000 records; scheduler defaults kept; `fair` at scale: 10 000 executors, 100 exposed, 16 concurrent acquirers, spawns, messages, External inputs, hints and idle intervals: every wait within the §5 bound (order mutants caught: keys kept or shifted on release, LIFO keys, last-eligible select, unbounded hints; the delay terms are checked by the small `fair` tests); test profile `opt-level = 1`; independent review (no blocking; should-fixes applied: checkpoint cost and writer stall stated, offered-acquire Engine cost stated, measurement directory selectable and its filesystem printed) |

## Phase 6 — Server

| # | Increment | PR | State | Verification |
|---|---|---|---|---|
| 10 | `entelia-server`: composition root and configuration file, Engine, External and admin APIs, leases and reaper, start rule, long-poll with re-check, tokens; `init`, `serve`, `verify`, `backup` | — | merged #13 | every response of the tests checked against `api/openapi.yaml` (status documented, body valid under its schema); every operation's successes and errors (401, 400, 404, 409, 413, 422 with index and premise, 202, 204); a random HTTP workload (offered and named acquires, commits from the view, stale and illegal ones, releases, revokes, restores) agrees with the oracle on every result, error and full snapshot; zombie commit after lease expiry; lost commit response settled by the outcome query; restore during concurrent activations (every acknowledged commit applied or rolled back exactly as the restores cut it); restart with leased and unleased rights under both start rules and lease expiry across a restart; no busy loop on idle exposed executors, and an input wakes a waiting acquire; a long-poll woken by a release; a corrupt store answers `outcome_unknown` and stops the server (removing the stop is caught); the binary: `init` (no overwrite, no store left by an invalid `M0`), `serve` over TCP with token files created 0600, `backup` under load (each copy verifies and holds every commit acknowledged before it), SIGTERM, restart, usage and configuration errors; independent review (no blocking; should-fixes applied: authentication before any parsing (every route tested unauthenticated with bad and oversized bodies, alias traversal, empty alias token), a corrupt stop exits with failure, `max_request_bytes` and `idle_offer_interval_ms` bounded, one waiter per notice with the wake-up passed on (two offers from one commit reach two waiters), admin listings without decoding the journal and in one read (`Engine::inspect`, `journal_page`), waiting acquires end at shutdown, re-check without a notice, every request bound tested; the OpenAPI document lists `400` on every operation with inputs) |

## Phase 7 — Python SDK

| # | Increment | PR | State | Verification |
|---|---|---|---|---|
| 11 | `sdk/python`: `wire`, `codec`, `client` (Level 0), `execution` (Level 1) | #14 | merged | every response in the SDK tests checked against `api/openapi.yaml`; the encoding vectors both ways and every invalid vector rejected, values outside the data model refused; `check` agrees with the Engine on 1 500 generated commits (accepted or refused, the same index and premise, every premise reached, the Engine's view equal to the local one for the ~940 accepted commits with canonical names), and the `Execution` builder's methods give the same answer and view on every one of them; rule tests (premise order of `term`, `count_limit` in `read` and `write`, atomic helpers); every client operation and the error mapping (`Unavailable` only when no connection is made or `store_unavailable`; mocked 5xx and transport failures); accepted request bodies and every response checked against the API document; nesting bound 100 in the codec (vectors); independent review: no blocking issue, should-fix items addressed, 6 surviving mutants now killed; Python 3.11 and 3.13/3.14; CI job (GitHub Actions created no run for #14: every CI step run locally on a clean checkout, see the PR) |
| 12 | `entelia.worker`: the Worker runtime (K3 loop, leases, capacity, failure handling of worker.md §4) | #15 | merged | against a real server: counter and ping-pong programs complete on two Workers, each increment committed once; commits lost on the way or with their answer lost are settled by one outcome query each, resent only when not applied, no duplicate; an acquire whose answer is lost has its unknown right released; heartbeats keep a 2.5 s activation under a 1 s lease; a revoked activation ends and the executor continues; program failures and illegal steps release with doubling hints (illegal steps refused locally, or by the Engine with checks off); unknown types with their hint; capacity bound; a server killed and restarted; a Worker process killed (`SIGKILL`) and replaced; an exposed executor takes inputs and posts outputs after its commit; graceful stop finishes running activations, and a right acquired while stopping is released untouched; mutants caught (no settling, no heartbeat, no unknown-right release, no hint doubling, no local check, no release on stop); independent review: one blocking deadlock (several uncertain acquires settling at once) and four should-fix items fixed — settlers leave the acquire count and are counted, a right is known in the same step it is received, an applied commit with a lost answer continues at `n + 1` with canonical names (worker.md §4.2), a `409` after a lost answer is settled, backoff grows per slot; tests added for each (several lost acquire answers with four slots, a lost commit answer of an exposed executor keeps its outputs, `409` after a lost answer, `possible: false` never resent, backoff growth, the heartbeat seeing a revoke), every Worker test asserts that `stop` returns, and the reviewer's surviving mutants are killed; re-check: no blocking issue, two should-fix items fixed (an outcome `resend` waits for backoff and stops on `stop`, `realization_failed` is not resent; an unexpected acquire failure leaves the count and backs off), tested (every commit answered `500 realization_failed`, a garbled acquire answer before a lost one), and any API-document violation caught inside a Worker thread fails the test |
| 13 | `entelia.program`: the Standard Program Model (sdk.md §4, Core C9): parts, graphs, invariant, projection, replaceable schedule; the C9.3 translation; runtime checks of §4.5; `Execution.spawn_typed`; Level 2 in the Worker | #16 | merged | verification.md §8a against a real server with checks on, **every server test replayed on the independent oracle** (`oracle-replay`: same rights, views, records, final snapshot): exact C9.3 steps (`[read, comp]`/`[comp]`, fragment, final `comp`, none after `term`), `admit`/`handle` on the same pre-event view, falsy final states (`0`, `""`, `[]`); typed input (undecodable never offered, stays pending); mixed intake, batches, custom schedules (batch, external first, reverse) keeping P-2/P-6; handler-only, transition-only (also state-keeping), neither (rest or release), `prefer_rest`; P-1 (typed data after every commit, non-injective `encode` refused); P-2/P-4 graphs and projection (expansion decoded from the commits; out-of-graph handler and transition edges refused, nothing sent); P-3 deferred admission across a restore, deferred work; P-5 atomic intake across a Worker `SIGKILL` inside a handler, an input marked by exactly its record and rolled back with it; P-6 invariants; typed spawn (exact steps, raw/non-initial/undecodable spawns refused, children start initial); P-7 Worker replacement by random kills and restore; 18 translation mutants all killed; independent review: two blocking items fixed — `None` is never a state (refused as initial, written or decoded), and an activation that commits nothing releases with `idle_retry_ms` (a junk input made a Worker re-acquire 1 700 times in 2.5 s; now bounded) — and should-fix items fixed: program functions and schedule hooks get copies of the state (in-place changes cannot hide an edge), a rest while a decodable input waits is refused (K4), a schedule cannot change an input's value; tests added: deferred work and deferred admission across Worker kills, P-6 across a restore, mixed and batched intake with inputs on the server, P-1 per type, bounded acquires; re-check: clear to merge |
| 14 | Formal runs over HTTP; an API-only Worker (stdlib Python, no SDK) interoperating with SDK Workers (criterion 14) | #17 | merged | the CEM vector run and the execution and distributed scenarios replayed step by step through the HTTP API, every record compared with the journal and every refusal as the run expects (0, 3, 7), all on the oracle; the API-only Worker has its own CBOR, takes counter and ping-pong executors alongside an SDK Worker (both commit; each increment once), and runs a Standard Program translated by hand: its commits equal the SDK translation of the same view (`[read, comp, comp, comp, write, comp]`, the input listed), deferred admission across both Workers, a rest; the SDK Worker then the API-only Worker continue from each other's committed state; an API-only activation that commits nothing releases with a hint (asserted on every release); every API-only Relay commit equals the SDK translation of its pre-commit view; the CBOR encoding vectors both ways and the invalid vectors rejected (text keys only, depth 100); independent review: no blocking issue; should-fix items fixed — a failure in the API-only Worker's thread fails the test, the release hint is asserted, a deadline bounds every loop of an activation (a regression fails instead of hanging), the stricter CBOR; mutants: 12 of 12 on the formal-run checks and 30 of 32 on the interop Worker killed, the 2 survivors now killed; a racy hint test of increment 12 fixed (a right acquired while stopping is released without a hint). Still to come in Phase 8: the leaf-service witness run by the API-only Worker alternately with SDK Workers (core-realization scenario 11) |

The Store and its SQLite backend come before the transitions (reordered from the plan's list):
the transitions then run on the real contract from the start, and no in-memory backend outside the
architecture is needed (SQLite in memory serves fast tests).

Phases 5–8 (durable runtime, server and API, SDK, system verification) follow the plan.

## Phase 8 — Reference programs, Core semantic realization, system tests

| # | Increment | PR | State | Verification |
|---|---|---|---|---|
| 15 | Reference Workers (`examples/python`, architecture.md §2.6): counter, ping-pong, spawner, router, a Standard Program dispatcher, ender, exposed echo, recoverable tally, non-conforming Worker, crashing Worker | #19 | merged | each against a real server on the oracle, every response checked against the API document, every Worker free of program failures: a counter's commits then its rest; ping-pong; one commit of spawn, spawn, dup, xfer with the peer channel's canonical name `alloc(x, 0, 4)` written into the children's initial states before the commit, its ends owned by the two children; a router hands each client a fresh, distinct channel to the service and never carries their messages; typed jobs spawned by a Standard Program with graphs and an invariant; return by `xfer e e`, then `term` at `n = 0`, the channel closed by its keeper; External API inputs taken in by one commit and each output posted only after the commit that took its input (K4); a Worker process killed in a handler and a restore to a prefix, each number taken once, in canonical order; illegal commits (`endpoint_not_owned`, `payload_mismatch`, `term` while owning) and stale ones (an old `n`, a released right) refused with nothing applied; a Worker process exiting in an activation, its lease ending the right, the work continued and each step committed once; stable over repeated runs; CI step |
| 15a | SDK support for the witnesses (sdk.md §4.3): `Transition.state` as a function of the execution, for states naming the fragment's canonically allocated channels; a fragment ending in `term` taken only by an activation's first commit, never replaced by a rest | #20 | merged | a registry-like state recording its spawn end `alloc(x, n, 2)`, checks on the resolved state; a dropped `term` rolled back (no step of it left), intake only or nothing at a later commit, `[Term]` at `n = 0`, never a rest; SDK suite |
| 16 | Core witnesses (core-realization.md §3–§4: User, Generic Registry and Root, Generic Provider, Requester, Leaf) and scenarios 1, 2, 4; test-side checks on the journal (an ownership replay of the history; X1, R-1–R-5, V-0–V-2′, refusals) | #21 | merged | three Worker processes per scenario, any of which runs any witness, on the oracle, no program failure logged: the system built from `{u, r}` by Root's Create (E0, E1) and looked up (R-5 at the lookup commit); create, register by `regVia`, unregister, lookup, refusals (name in use, `e₀⁻` reserved, an administrative request not through `e₀⁻`, a missing name), independent connections, the register path's shape and u's retention of `e₀⁺`, R-6 (hypothesis checked, then conclusion); provisioning with 0, 1 and 2 grants, refusal by policy, by condition and at intake, an external request (E2, no handover; an E3 kind dropped), a self-request keeping `g`, a child given a registry other than the provider's by substitution, a registry provisioning ordinarily (Run D), a granted capability used; V-1, V-2 (exact owned set), V-2′ and V-0 on every provisioning commit; the ownership replay equal to the Engine's at every quiet point; mutants caught (an extra capability, `Allow` accepting all, a lookup handing over the entry, a regVia handing over `p`) |
| 17 | Scenarios 5 and 6 (core-realization.md §5): environments by C6.1's four rows (inheritance, substitution, self, framing) and E0–E3, delivery and acceptance (X4.1–X4.3), C6.4's composition unit as one statement | #22 | merged | the environment clause checked at every creation; delivery by each row; the acceptance clause (owned, not an entry, from `Pending(h)` only; a second `env` ignored); persistent access (X4.2) from the delivery on; X4.1 at the delivery commit; answers grounded against the generic policy at the reading commit |
| 18 | Scenarios 7, 8, 9: two session-like environments with different providers under one name (R-5′), a shared provider serving both, isolation by ownership with explicit sharing (compositions of Core registries and providers, not SEL Sessions) | #22 | merged | Env-B made once Env-A has its entries; the configurator creates Env-A's requesters only after the framer has shared it an endpoint once Env-B's exist (a Core action), and an Env-B requester is asserted to commit within an Env-A requester's span (interleaved); Env-B framed by its registry; the same name reaching each environment's provider, children tagged by their provider; the shared provider's children typed `Pending(h)` only; explicit sharing gives exactly the transferred endpoint; naming in a message grants nothing; a commit through an endpoint the actor does not own, sent past the SDK, refused (`endpoint_not_owned`) with nothing applied |
| 19 | Scenarios 3, 10, 13: delegation by policy, reconfiguration, dismantling and the observed return (X4.3) | #22 | merged | the requesters' stages gated by Core actions (`share`/`await`), the reconfiguration driven from `u`; Run E: a leaf child returns every end and ends by `term`, and its provider then provisions again; dismantling with an entry: dropped before its channel is closed, closed after the service returned its end, then the returns and `term` from a closed view; a `term` in the commit of a return refused (Lean `term_refused`, the API's premise `term_view_not_closed`); the return observed by its owner's view; failed hypotheses reported apart from failed conclusions (`HypothesisFailed`); with no failure injected, `u`'s outputs equal its committed reads (checked at every teardown); all scenarios on the oracle |
| 20 | Scenario 11: Worker independence (criterion 14 with the leaf witness) | #22 | merged | the system of scenario 7 under a seeded schedule of failures: Workers killed (between two of their requests, releasing nothing; rights end by expiry), restarted and added, Root's Worker killed at Root's commit (holding Root's right) and replaced, a window with no SDK Worker, rights revoked by the operator; API-only Workers (standard library, on the interop Worker) run the Leaf witness reimplemented against the API document, acquiring leaves by name, and are killed and replaced; the alternation on one leaf made deterministic by phases (no Worker hosting the Leaf between them): API-only, then a Worker hosting only the Leaf that exits after its commit, then API-only again, each continuing from the state the other committed; every API-only computation equal to the SDK's translation of the Leaf witness on the same view; P (i) scenario 7's and 8's structure after the failures; (ii) no Worker identity in the journal, its values, the channels or program states; (iii) commits computed by a Worker that died holding its right refused once the right was revoked or expired (`stale_right`, nothing applied), every transition on the oracle; (iv) after each kill (SDK or API-only), each executor it held (read before and after the kill) shows a committed state; at the end, every state its last committed one, every input to `u` committed by `u`. A test kill exits only once the Worker's other requests in flight are answered and recorded (an applied commit missing from the transcript failed the oracle). Independent review: one blocking flake (the kill of Root's Worker) and should-fix items fixed (both alternation directions, the API-only differential, P (iv) rights read before the kill, hypotheses reported apart, scenario 8 interleaved, Run E, dismantling with an entry, outputs checked when no failure is injected). Found on the way, a limit of the test design, not of the Engine: an output posted after its commit is lost when the right ends in between (K4), and `u`'s reads leave its state unchanged, so the tests read `u`'s answers from its committed reads (core-realization.md §3 updated), and its reports are checked to be among them |
| 21 | Scenario 12: system-wide recovery (reworked from #23 on the recorder) | #30 | merged | a Worker killed, and in a second run the server killed, at four points, each by a one-shot trigger on the executor's next commit that is not a rest, taken by whichever Worker runs it: a registration (Root's Create, and the register path after `u` handed the end to Root), a provisioning commit (after acquire, before commit), between handover and delivery, between delivery and acceptance; after each failure nothing partial is visible and the Engine's state (every endpoint's owner, every program state) is the replay of its retained journal; after recovery each step happened once, X4.1, X4.2, V-1–V-2′ and R-1 hold on the whole history; the dead Worker's computed commit is refused (`stale_right`) once its right ended, nothing applied; a commit held across a server restart is applied under the right issued before it. Restores (no Worker running, so the prefix is checked before re-execution) between delivery and acceptance, before a child's creation, before a reconfiguration and before a lookup answer (Run B); a late commit under a pre-restore right refused. **At arbitrary points** (a seeded schedule): Workers and the server `SIGKILL`ed at random moments, and a Worker killed 0–3 ms into sending a commit (`midway`), until each kind of kill has struck with requests in flight and a Worker kill with a commit in flight (counted from the recorder's log); each request's work completes once; then a restore while Workers run. Every history checked by the recorder's check (verification.md §8b). A server killed inside a commit is SQ-1 (Store level) |

## Phase 9 — Verification and release gate

| # | Item | PR | State | Verification |
|---|---|---|---|---|
| 22 | Developer documentation (criterion 11): getting started in `README.md` (build, install the SDK, `init`, `serve`, a reference Worker, the admin journal, `verify`, `backup`; configuration; the test suites) | #24 | merged | the steps followed literally in a fresh directory: a store from the counter's `M0`, a server, the counter Worker (33 records, ending in a rest), `verify` and `backup` (the copy verified) |

## Corrective phase (audit, scope freeze)

| PR | Change | Audit |
|---|---|---|
| #27 | formal baseline `c6e3dbb` | Q1 |
| #28 | out-of-process recorder; linearizability check on every test server | A1, A4–A7 |
| #29 | test policy `random` through the server configuration | C5, Q8 |
| #30 | scenario 12 on the recorder; arbitrary-point kills | A2, A8, E2 |
| #31, #34, #36, #41 | races; a concurrent workload with an admissible linearization | A9 |
| #32 | SQ-1 kills checked against the oracle | A3 |
| #35 | `limit_exceeded`, a representation limit apart from `illegal_step`; error classes | C1, C3, Q2 |
| #37 | scope freeze; every finding classified | all |
| #38 | Worker right lifecycle: time limit, partition, `ended`, stop paths, finite leases | B1, B6, B′3–B′6, Q5 revised, Q10 |
| #39 | lease-expiry refusal and end in one transaction; guarded restore and revoke | B2–B5, Q6 |
| #40 | SDK C9 state boundary; `None` as a state and an input; `StateAfter` | D1–D4, Q3 |
| #42 | limitations documented where they apply | B′1, B′2, C3, E1, E2 |

**Completion gate, local run on `develop` `f45c986` (2026-12-08):**
- `cargo fmt --check`, `clippy -D warnings`, the Engine dependency check: pass.
- `cargo test --workspace`: 223 passed.
- SDK: 270 passed; 72 recorded histories conform.
- Examples: 10 passed.
- System: 13 passed in each of five runs, two of them under `random` seeds. One earlier run had one
  failure, which was not captured and did not recur.

CI is green on the same commit.

## Scope and gates (maintainer, 2026-12-08)

- **Parallel tracks.** Entelia-SEL is formalized in parallel from the same `v0.1.0` Core; this
  implementation continues Milestone 1 without waiting and assumes none of SEL's open decisions.
- **Deferred past Milestone 1:** production Core programs, the Core protocol and its encodings,
  program-level SDK libraries and system APIs, all SEL programs (Session, Authorization, Agent,
  Tool, Workspace, Sandbox, model and external integrations), the app. Planned after the
  integration gate of `milestone-1.md`. No program-specific Engine endpoint or primitive.
- **In Milestone 1:** the complete C9 Standard Program Model in the SDK, and Core composition
  semantics realized by test-only witnesses (criteria 13–15, Phase 8).
- **Gate before Phase 7:** review of `sdk.md` and `verification.md` §8 against C9.2–C9.4 and
  P-1–P-7 (items in `milestone-1.md` Phase 7). **Done (PR #8, independently reviewed).** Note for
  the formal maintainers, no change requested: C9.2's prose and P-5 speak of "a message
  occurrence", while Lean `InputEvent.channel (p) (m : C)` allows a payload; the SDK defaults to one
  occurrence per event and allows batches as a schedule option inside `B_τ[P]`.
- **Gate before Phase 8:** `spec/core-realization.md` completed (witnesses, scenarios, Core runs,
  traceability matrix). **Done (independent review against `v0.1.0`, 2026-12-08):** every cited Lean
  name checked at `9d3b2d1` (the withdrawn release; mapped to `c6e3dbb` since); corrected: the Core
  runs' scenarios (Run A's use of a granted capability, Run B's non-empty initial table and restore
  before a lookup answer, Run D's ordinary provisioning by a registry, Run E's child-side return and
  `term`), obligation kinds of contract R and P (C5.2(1)–(3), C4.2 rows), X1 through the same
  endpoint, the frame hypotheses of R-5, X4.1, V-2′ and C6.4 checked before their conclusions, C6.4
  stated as one assertion, progress labelled [impl], R-2/V-0 scope (not on extension commits), the
  self-request and the shared provider specified, inputs of a killed Worker stay pending. No Engine
  or API change needed. Notes for the formal maintainers, no change requested: the C12.3 closing
  review's row "Environment correctness (X4.1–X4.3) … run C" overstates (`observed_ownership` is
  applied in no run); the R-5 prose omits the Lean hypothesis `NoOtherMove lw S [q̄, c̄, g, ḡ]`
  (only C12.3 mentions it); C3.5 cites `term_refused` (now `terminate_refused_open_view`), a
  concrete example in `Distributed/Run.lean` (the general result is `D_I`/`d_I`, now
  `ClosedObservedViewExact`/`closed_observed_view_exact`); in C6.1's environment-clause table a
  sentence between the E1 and E2 rows breaks the Markdown table.
- **Stop at the Milestone 1 completion gate;** no automatic continuation into Core or SEL program
  implementation.

## Decisions taken during implementation

- **Formal baseline moved to `c6e3dbb`** (2026-12-08, audit decision Q1): the first `v0.1.0`
  (`9d3b2d1`) was withdrawn; the replacement `v0.1.0` follows the formal naming refactor with
  the same semantics. Every citation, Lean module path and Lean name was mapped (`AGENTS.md`,
  "Formal baseline"); the transcribed runs are unchanged apart from their metadata. No code,
  identifier or API field changed.

- **Engine readings** (increment 5): the `next_seq` bound refuses like `next_right`'s
  (`rights_exhausted`); an executable executor without an offer key is `Corrupt`; a spawned child
  gets `Offerable { Created }` and, when touched by the same commit, `Touched`; `restore` rebuilds
  from `M0` until checkpoints exist (Phase 5); `init` takes the Scheduler to report the `Created`
  events of §12; `set_exposure` requires a live executor and one alias per executor
  (`alias_in_use`), rebinding an alias is allowed; `pending_inputs` and `post_output` apply the
  lease rule of §3.5 (nothing done, the right expired, `stale_right`); `next_seq` at its bound is
  `rights_exhausted` for any transition reporting an offer event; leases are clamped below `2^63`;
  an input listed twice in one commit is taken once. engine.md §13, §16, §17 updated (review of
  PR #7). Engine tests run over
  SQLite in the backend's test crate, so the Engine depends on no driver.
- **Scheduler values are clamped** (increment 6): `key` and `not_before` are stored below `2^63`
  like every Store integer; the Engine clamps a policy's larger values, so no policy can make a
  transition fail (`scheduler.md` §2 rule 2, clarified). Found by the policy-independence test.
- **`count_limit`** (PR #2), **replaced by `limit_exceeded`** (audit C1, decision Q2): counts are
  `u64`. A legal execution with a count beyond `2^64 − 1` is refused before any effect, as a
  representation limit: `422 limit_exceeded {index, limit: count}`, never `illegal_step`. Every
  Engine error has one class (`ErrorClass`, engine.md §17), and D-T at the DEM is stated with its
  listed limits. The SDK raises `RepresentationLimit`, and the Worker logs it as a limit, not as a
  program failure. engine.md §4, §17; api.md §2.1, §3.2; worker.md §4.1, §4.6; sdk.md; OpenAPI.
- **`empty_execution`** (PR #2): D3's `m ≥ 1`; internal only, a commit routes `[]` to §3.3.
- **Dependency boundary** (PR #1): CI forbids storage drivers, network/HTTP stacks, async
  runtimes, frameworks and cloud SDKs in `entelia-engine`; general-purpose crates are allowed
  when justified. Test-only crates: `serde_json`, `proptest`.
- **Resources trait** (PR #3): realization and replay change the resource state only through
  `realization::change::apply`, over a `Resources` trait implemented in memory (replay, tests)
  and, from increment 5, over a Store transaction.
- **Store failure semantics** (increment 4): `store.md` §3 shows the Rust contract — the caller's
  error type `E: From<StoreFault>` in place of the sketch's undefined `Abort`; a failed operation
  poisons the transaction. **Change in meaning** (review of PR #5): `Corrupt` now also covers a
  caller that broke the contract (it was only "stored content violates the format"), and
  `put_exposure` fails on a second alias for one executor (it was a plain upsert); the Engine
  checks `alias_in_use` before writing. Lookups by values of `2^63` or more find nothing instead
  of failing.
- **Indeterminate commits on SQLite** (review of PR #5): reopening the writer did not decide an
  indeterminate commit (the readers keep the WAL index alive), and reads were not held back. The
  store is now marked undecided, and no transaction starts until a deciding no-op commit (a count
  in `application_id`) has overwritten the orphaned WAL frames (`store-sqlite.md` §3). The
  unit tests simulate the flag; the I/O fault itself is tested with SQ-2 (fault-injecting VFS,
  Phase 5).
- **SQLite key texts** (increment 4): order-preserving (`store-sqlite.md` §4); the spec's
  `gen:<k>` texts did not sort in the contract's order.
- **Replay checks premises** (PR #3): `change::apply` checks each Foundation rule's premises for
  the record's actor, so replay, restore and `verify` refuse a journal that is not a legal
  history (engine.md §5.4).

- **Unsafe only in a test-only crate** (increment 8): the workspace forbids `unsafe`. SQ-2 needs a
  SQLite VFS wrapper, which is FFI; it lives in `crates/entelia-sqlite-faults`, `publish = false`,
  with an empty library, the only crate that allows `unsafe`. No shipped crate contains any.
- **Durability is not a setting** (increment 8): `synchronous = FULL` stays fixed
  (`store-sqlite.md` §2). A lower level would weaken the Store's guarantee of durability on `Ok`,
  which is a contract, not a policy. Power loss itself is SQLite's guarantee under that setting and
  is not simulated; process kills and I/O faults are.
- **Checkpoints** (increment 8): `Engine::open_with(…, EngineConfig { checkpoint_interval_records
  })`; a checkpoint is written in its own transaction after the commit that makes it due, and a
  failed one does not fail the acknowledged commit. `verify` replays from `M0` and checks every
  checkpoint (stronger than "from the latest checkpoint"). The default interval is 10 000 records
  (increment 9).
- **Throughput of the SQLite Store** (increment 9): each write transaction commits with its own
  `fsync`, and there is one writer, so a store does about 300 activations per second on an NVMe
  disk however many Workers there are. This is the backend under its durability contract, not an
  Engine limit; group commit in the Store is the remedy, deferred until a deployment needs more.
  Reported for review, not a blocker for Milestone 1.

## Known issues

None open.
