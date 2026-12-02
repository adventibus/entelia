# Decisions — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 3**. Part A: choices this candidate makes, for designer confirmation. Part B: open decisions with competing outcomes or counterexamples; the candidate is written so each can be settled without restructuring it. Part C: earlier items now closed.

---

## Part A — Choices made (confirm or revise)

| # | Choice | Alternative | Why |
|---|---|---|---|
| A-1 | $\Sigma_{\mathrm{execution}} = (X, \mathrm{loc}, Q, C, A)$; pipes, order, Effect facts and liveness derived | store order or Effect states | designer note; nothing derivable is stored |
| A-2 | `NF` once at the end of each commit; inside a commit redexes are **inert** (no `Send` or move on a co-located pair) | `NF` after each operation | follows $\mathrm{Commit}(a) \to \mathrm{NF}(\llbracket a \rrbracket \Sigma)$; inertness stops a returned ref from being reused in the same commit (T19.2) |
| A-3 | creation order: place $e^-$, then $e^+$, then issue and place the root pair, then the first event | issue both pairs first | with pair uniqueness, the root pair can only be placed after $e^+$ left $\rho$ |
| A-4 | one event kind `Data(m, s, v)` | separate kinds | requests, responses and signals are payloads |
| A-5 | Handler: `Handle(r, m, c')` removes exactly one head; Transition: `Step(c', ā)` removes nothing | Transition consumes responses | designer note (Handler receives, Transition sends) |
| A-6 | handover reach is $\mathrm{Conn}(x, y) :\iff x \mathrel{R} y$ | either direction; authorization only | possession is the only reach (also gives the forest property, T6) |
| A-7 | root rule: $\rho$ never moves a committed root `EffectRef`; the root `EventRef` only returns to $\rho$, and only as the last ref (`O-5`) | — | keeps root connectivity an invariant |
| A-8 | `Kill` = forced return of every ref of $y$; no cascade | cascade to executors left idle | executors live on their root connection; see `O-6` |
| A-9 | `Collect` discards events still queued | keep until handled | an executor collected after voluntary exit chose to leave them; after `Kill` they are lost |
| A-10 | refusal mapping of D2 §1.2 (unknown/dead/unconnected all `forbidden`) | distinct reasons | no existence leak |
| A-11 | forced return is not blocked by `Delivery` | block | `Kill` must always succeed; $\Omega$ is unmanaged |
| A-12 | fresh handover is a composition, not an operation | `Forward(Fresh)` | pairs come only from `Create` |

## Part B — Open decisions

### O-1 — Observing the end of communication
**Case (T15.1, T17.3):** $B$ returns $c^-$ without a final datum, or $B$ is killed. $A$'s queue gets nothing; only $c^+$ leaves $A$'s view.
| Option | Outcome |
|---|---|
| (a) the view is enough (current) | the Transition sees the ref gone; a Handler-only design cannot react; no cause is known (completion, cancellation, kill look alike) |
| (b) `Join` appends an Engine event `Closed(m, cause)` to the survivor's queue | the Handler is told, with a cause; reintroduces an Engine-made event kind |
| (c) only forced returns append such an event | normal completion stays data-only; kill is distinguishable |

### O-2 — Handler scheduling
While the executor runs Transitions from a handler-designated state $s_h$, a new event arrives. (a) it waits until control returns to $s$ (no nesting); (b) Handlers nest (a stack of return states); (c) the Handler may always run, and designating a new $s_h$ replaces the current one.

### O-3 — Restoration contract
After `Handler` designates $s_h$, must the Transitions return to $s$? (a) required and checked (Transitions from $s_h$ must reach $s$ within a bound — a termination obligation); (b) a convention of the Definition, not enforced; (c) no restoration: $s_h$ simply becomes the new control state.

### O-4 — Transfer authorization and acceptance at commit
**Case:** $\mathrm{Authorize}_{p_D}$ is computed by $D$'s Provider runtime before commit; $D$'s scope is revoked in between.
| Option | Outcome |
|---|---|
| (a) the judgements are pure functions of $(A, R)$ evaluated by the Engine at commit (current text) | always current; Providers must supply deterministic predicates |
| (b) the runtime returns a verdict with a witness (authorization version); commit checks the witness unchanged | asynchronous checks allowed; one more version per authorization |
Also open: whether Definitions may declare acceptance conditions beyond contract compatibility (D1.4 Δ2), and whether a ref may move between executors of different user attributions.

### O-5 — Returning the root connection while other refs remain
**Case:** $B$ owns $c^-$ and $f_B^-$ and commits `Return(f_B⁻)` alone.
| Option | Outcome |
|---|---|
| (a) refused unless it is the last ref (current) | root connectivity is an invariant |
| (b) allowed and acts as self-kill: all other refs are force-returned | one operation to leave; obligations end without a final datum |
| (c) allowed; $B$ lives disconnected from $\rho$ | drops root connectivity; signals can no longer reach $B$ |

### O-6 — Executors that never give their refs back
**Case (T15.2):** after `Kill(D)`, $F$ owns only $f_F^-$ and nothing will ever reach it except signals.
| Option | Outcome |
|---|---|
| (a) only `Kill` by an authority (current) | orphans persist until someone kills them |
| (b) $\rho$'s Bootstrap signals idle executors and kills on policy | policy outside the core semantics |
| (c) an executor owning only its root connection and an empty queue is collected | no orphans; but every long-running executor waiting only for signals dies (the revision-2 bootstrap problem returns) |

### O-7 — Failure during creation
**Case (T19.3):** the requester's authorization or the child's acceptance rejects placing $e^+$ at the requester.
| Option | Outcome |
|---|---|
| (a) the commit is refused; nothing allocated | simplest; failure is indistinguishable from any refusal |
| (b) accepted: $e^-$ returns to $\rho$, $y$ collected, reply reports failure; identities consumed | the designer's earlier sketch; the requester learns only through the reply (it never owned $e^+$) |

### O-8 — Reaching executors one did not create
**Consequence of B-1/A-6:** pipes into an executor $S$ come only from $S$'s creation and from obligations handed along existing pipes; the non-root pipe graph stays a forest (T6). A long-lived service $S$ can therefore serve executors outside its creator's tree only if the creator hands them its single pipe.
| Option | Outcome |
|---|---|
| (a) accept (current) | no shared services; order and uniqueness checks never fail |
| (b) frozen environment links to existing executors, realized as a creation-like operation that issues a pair to an existing executor | shared services; violates "pairs only with fresh executors"; order/uniqueness checks become live |
| (c) services as factories: each client creates its own child of the service Definition | no new rule; state sharing goes through objects or $\Omega$ |

## Part C — Closed

| Earlier item | Closed by |
|---|---|
| rev 2 D-1 (executors created by $\rho$ die at birth) | termination is $P_x = \varnothing$; life on the root connection |
| rev 2 D-2 (order lifetime) | $\prec = R^+$ over current pipes (designer recommendation) |
| rev 2 D-3 (results discarded by implicit termination) | executors end only by returning refs or by `Kill` (A-9 remains) |
| rev 2 D-4 (reach beyond Conn) | becomes `O-8` |
| rev 2 D-5 (reunion with invented outcome) | no outcomes exist; `Return` only |
| rev 2 D-6 (outcome in kill cascades) | no cascade; becomes `O-1`/`O-6` |
| Issue vs Join distinction | `NF` at commit; creation places pairs before normalization; redexes inert |
| completed-data space | none: `Join` leaves $Q$ untouched |
| rev 1 O-1…O-7 | closed in revision 2 |
