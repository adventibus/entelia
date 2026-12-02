# Decisions — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 2**. Part A: choices this candidate makes, for designer confirmation. Part B: genuinely open decisions, each with a concrete counterexample or competing outcomes; the candidate is written so each can be settled without restructuring it. Part C: revision-1 items that are closed.

---

## Part A — Choices made (confirm or revise)

| # | Choice | Alternatives | Why |
|---|---|---|---|
| A-1 | $\Sigma_X = (N, \mathrm{evN}, \mathcal{I}, \mathrm{Ord}, Q, G)$; $\mathcal{I}$ holds **only open pipes**; results live only as `End` items | revision 1's `Link = Open \| Settled` | annihilation ≠ result destruction; finality is structural because an identity can enter $\mathcal{I}$ only in the operation that allocated it, and joins at most once |
| A-2 | $\mathrm{Ord}$ stored transitively closed; `classify` by membership; `Extend` only on `incomparable` | derive $\prec$ from open pipes (`D-2` c) | cycle refusal is one membership test; no graph search |
| A-3 | `open ∈ Option(Option V)`: silent registration only for root connections, the requester's own `EffectRef` and an interaction joined in the same operation | always deliver an `Arrive` | an `Arrive` on a root connection would be default-rejected and kill the execution; requesters would receive noise |
| A-4 | three item kinds `Arrive`/`Data`/`End` | one kind with flags | they differ operationally (default rejection, finality) |
| A-5 | a reunion by `Transfer` needs an explicit `onJoin`; otherwise refused | default outcome | every Join carries an explicit outcome (see `D-5`) |
| A-6 | `Release`: root connections of a terminated execution close `Ok`, everything else `Cancelled`; its own awaited requests are joined at it | `Cancelled` everywhere | distinguishes normal termination from being killed at $\rho$ (see `D-6`) |
| A-7 | `Collect` at the end of every operation (per-Effect closure), never inside; `WF` inside, `Valid_X` at boundaries | collect per commit | designer note; keeps each Effect's meaning independent of what follows it in a commit; consequence T19.4 |
| A-8 | $\mathrm{Conn}$ is the only reach to existing executions; `call` grant removed; `kill`/`restrict` kept | keep `call` (`D-4` b) | possession is authority; `call` was redundant with it |
| A-9 | a root connection cannot be moved by its holder | movable | would hand $\rho$'s relationship to an execution $\rho$ never connected |
| A-10 | no `Consume` Effect; result consumption = processing `End` | keep `Consume` | it was an internal commit operation |
| A-11 | Transition commits consume the snapshot prefix of every $e^+$ partition; Handler commits one $e^-$ head | Transition consumes one item | responses that arrived together are handled together; later ones stay |
| A-12 | `EngineDefault`: undeclared `Arrive` → `Rejected`; undeclared `Data` → consume only; responses never defaulted | reject data too | rejecting means joining, which on a root connection would end the execution |
| A-13 | refusal mapping: unknown/dead/unconnected → `forbidden`; reversed, missing `onJoin`, root move, self-call → `invalid`; voluntary move of dispatched work → `conflict` | new reasons | no existence leak; closed `RefusalReason` set unchanged |
| A-14 | one `CallContract (in, out)` read bidirectionally | separate signal schema | designer note: one pipe contract |
| A-15 | fresh `Forward` whose `BuildEnv` fails is refused, not a `Failed` interaction | `Failed` | a handover has no new interaction to fail |
| A-16 | forced cancellation is not blocked by `Delivery` | block until resolved | `Kill`/`Withdraw` must always be possible; $\Omega$ is unmanaged |
| A-17 | `Sessions ⊆ ActorId`; external ingress only to Auth-bound executions with matching attribution | per-execution sessions | any number of concurrent user interactions without routing state |

## Part B — Open decisions

### D-1 — Executions created by $\rho$'s own request (blocking)
**Counterexample (T14.3):** $\rho$ creates $A$; $A$ holds $c_A^-$ and $f_A^-$, both with counterpart $\rho$, so $P(A) = P_\rho(A)$ and $A$ is collected at the end of `CreateRoot`. No system execution survives bootstrap; nothing can ever act.

| Option | Rule | Outcome |
|---|---|---|
| (a) | only $\mathrm{rc}(y)$ is a root connection: $P_\rho(y) := P(y) \cap \{\mathrm{rc}(y)^-\}$ | $A$ lives while it owes $c_A$ (it may never resolve: a service); pipes $\rho$ requests count as work; root connectivity and signals unchanged. Traces assume this. |
| (b) | literal rule + a bootstrap-only operation that creates two children and a pipe between them in one operation | keeps the rule literal; needs a special operation and still leaves every later $\rho$-requested execution dead at birth |

### D-2 — Lifetime of order pairs
**Competing outcomes (T5):** after $c: E \to D$ is joined, nothing relates $E$ and $D$.

| Option | Outcome |
|---|---|
| (a) monotone until collection (current text leaves this open) | a later pipe $D \to E$ is refused as `reversed` although no relationship exists; simple, membership-test refusal |
| (b) release pairs no pipe justifies | needs recomputing the closure from open pipes at every join/collection; pairs implied only through a released one disappear |
| (c) no stored order: $\prec$ := transitive closure of open pipes (plus $\rho$) | no extension step at all; every transfer needs a reachability search; `Extend` becomes implicit |

### D-3 — Data unprocessed when an execution is collected
**Counterexamples:** T8.2 — $B$ forwarded its obligation and awaits $d$; when $d$ is joined, $B$ is terminated in the same `Collect` and the result $r$ is discarded unread. T9 — data the requester sent before a refresh is discarded with the old execution.

| Option | Outcome |
|---|---|
| (a) discard (current) | the termination rule stays exactly $P(x) = P_\rho(x)$; an execution must keep some endpoint while it still wants a result |
| (b) a pending `End` counts as work | $B$ lives until it processes $r$; a Transition that returns Rest forever keeps it alive forever |
| (c) any unprocessed item counts as work | no data lost; undeclared `Data` is consumed by default, so this terminates, but signals can delay termination |

### D-4 — Reaching existing executions beyond $\mathrm{Conn}$
**Counterexample:** a long-lived service $S$ created by $\rho$ cannot be called by agents $U_1, U_2$ created elsewhere: neither holds an `EffectRef` into $S$, and an `EffectRef` into $S$ is one specific request, not a reusable capability. Also (T4): handing an obligation to $D$ gives the requester $\mathrm{Conn}(A, D)$ — reach to an execution it never chose.

| Option | Outcome |
|---|---|
| (a) $\mathrm{Conn}$ only (current) | services are reached only by creating fresh executions through bindings; no shared service |
| (b) restore the `call` grant as additional reach | shared services; grants again carry reach separate from possession |
| (c) frozen environment links to existing executions, set by a creator holding $\mathrm{Conn}$ | reach delegated by `BuildEnv` with attenuation; order still checked at use |
| (d) restrict $\mathrm{Conn}$ to pipes the holder requested ($\mathrm{req}(e) = x$) | removes the T4 side effect; transferred requests no longer give reach |

### D-5 — Reunion by `Forward` with an explicit outcome
**Counterexample (T7.2):** requester $E$ forwards $c^+$ to performer $D$ with `onJoin = some(Ok, v)`: $D$ receives `End(Ok, v)` for its own obligation — an `Ok` outcome invented by the requester and delivered to the performer.

| Option | Outcome |
|---|---|
| (a) allow (current) | uniform algebra; odd outcomes possible |
| (b) refuse every `equal` outcome in `Forward` | reunion only via `Resolve`, `Withdraw` and forced operations |
| (c) allow only for $\sigma = -$ | equivalent to `Resolve`; `Forward` adds nothing |

### D-6 — Root outcome of executions ended by a kill cascade
**Competing outcomes (T15.2):** $D$ ended because $B$ was killed; its root pipe reports `Ok` (it terminated) under A-6. Alternative: `Cancelled` whenever the termination was caused within a forced operation — requires tracking the cause in `Collect`.

## Part C — Closed from revision 1

| Revision 1 | Closed by |
|---|---|
| O-1 order instantiation (rank, birth order, ancestry) | dynamic order with extension (D1.2 §4); rank/minRank/birth stamps removed |
| O-2 stored observation | removed (B-6) |
| O-3 drain before move/settle | removed: data stays with the former holder (D1.3 §1) |
| O-4 handover that reunites | `onJoin` (A-5) and `D-5` |
| O-5, O-6 elevation and correlation | withdrawn: user interaction is an ordinary birth with inherited attribution (T10) |
| O-7 fresh handover of the request side | allowed: the fresh holder is incomparable to the performer, so the order is extended |
