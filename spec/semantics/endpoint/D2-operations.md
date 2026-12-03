# D2 — Operational Semantics — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 4**  
Supersedes on approval: [`../D2-operations.md`](../D2-operations.md). Depends on the primitives of [`D1.2-execution.md`](D1.2-execution.md) Part II and the D1.3–D1.6 deltas.

---

## Part 1 — Commit

### 1.1 Operations and commit

An **operation** $a$ is a fixed composition of primitives; $\llbracket a \rrbracket_x : \Sigma \rightharpoonup \Sigma$ (with a reply value) is defined exactly when its legality holds and each primitive in it is defined. A proposal $p = (c', a_1, \ldots, a_n)$ (a Transition `Step`, D1.3 §5) or a single external or management request ($n = 1$) commits as

$$\Sigma \xrightarrow{\mathrm{Commit}(x, p)} \Sigma' := \mathrm{NF}\big(\llbracket a_n \rrbracket_x \circ \cdots \circ \llbracket a_1 \rrbracket_x (\Sigma_c)\big)$$

where $\Sigma_c$ is $\Sigma$ with $C_x := c'$ after fencing, snapshot, control-state (D1.3 §4) and `G_A` checks. The commit is **accepted** iff every $\llbracket a_i \rrbracket$ is defined and $\Sigma'$ satisfies $\mathrm{Valid}$ (D1.2 §3: normal form, acyclicity, uniqueness, root connectivity, initialization); then `rev` is updated once and the receipt recorded. Otherwise it is **refused** and the state is exactly $\Sigma$. A `Handle` commit removes one event and installs a context; it contains no operation.

Conditions on normal form, order, uniqueness and root connectivity are judged **on $\Sigma'$ only**. Intermediate states are constrained only by each primitive's own precondition; operations need no uniform restriction on co-located pairs (commit locality, D1.2 §4.8).

### 1.2 Relations (structure unchanged)

`AuthOK` (worker authentication, external ingress D1.6 Δ1, Engine-internal), receipt lookup, fencing, **`Legal`** (per operation, below), **`Admissible`** (unauthenticated / replay / fresh-legal / fresh-illegal with staged refusal reason) and **`Step`** (= `Commit` plus receipt recording) keep the approved D2 §1.0–§1.2 shape and proof obligations (totality, soundness, completeness, refusal integrity, preservation).

**Refusal reasons:** a target that is unknown, dead or not connected → `forbidden` (identical in all three cases: no existence leak); a negative or no longer valid transfer judgement → `forbidden`; a committed result violating $\mathrm{Valid}$ (cycle, duplicate pipe, live executor without root connection), a proposed move of a ref owned by $\rho$, a root `EventRef` moved to anyone but $\rho$, a ref not owned, a control state violating restoration → `invalid`; handover of a dispatched obligation → `conflict`; snapshot or fence mismatch → `stale`.

### 1.3 Determinacy

Deterministic given the request, except relational `BuildEnv`/`Link` choices in creations (unchanged) and scheduling outside the Engine. Forced returns run in a fixed order of refs.

---

## Part 2 — Creation: the only source of pairs

### `Create(r, target, v)` → $(y, e)$

- **Legal:** $r \in X$; the target is a `Published` Definition reached by typed authorization (former `CreateRoot`) or by a frozen binding of $r$ (former `InvokeBinding`); authorization of $r$ for the creation (Provider judgement); `BuildEnv` succeeds; attribution inherited, or `User(a)` only per D1.5 Δ1; $v \models \mathrm{in}(\mathit{target})$. Otherwise refused, nothing allocated.
- **Realization, $r \ne \rho$** (in this order):
  1. $y := \mathrm{Create}(r, \mathit{init})$;
  2. $e := \mathrm{Issue}(r)$; $\mathrm{Transfer}(e^-, \rho, y)$;
  3. $\mathrm{Transfer}(e^+, \rho, r)$ — judgement $\Sigma \vdash_p \mathrm{Transfer}(e^+, \rho, r)$ (the requester may hold it; the child accepts the requester);
  4. $f := \mathrm{Issue}(r)$; $\mathrm{Transfer}(f^-, \rho, y)$ — the root connection; $f^+$ stays at $\rho$. Placing it after step 3 keeps one pipe per pair of executors;
  5. $\mathrm{Send}(e^+, v)$ by $r$ — the first event: $Q_y(e^-) = [\mathrm{Data}(m, r, v)]$.
- **Realization, $r = \rho$:** step 1; $f := \mathrm{Issue}(\rho)$; $\mathrm{Transfer}(f^-, \rho, y)$; $\mathrm{Send}(f^+, v)$ by $\rho$. One pipe is both the requester connection and the root connection.
- **Failure of a placement.** Steps 2, 3 and 4 are each a placement (D1.2 §4.3: the complement's owner differs from the target) and so each needs the transfer judgement. If one is negative, the remaining steps are skipped and the creation is **aborted**: the Engine applies the `Kill` reduction to $y$ (§3.5, per identity; no authority needed) and $\mathrm{NF}$ joins any issued pair still at $\rho$ and collects $y$.

  | Failing step | State at failure | Abort |
  |---|---|---|
  | 2 ($e^-$ to $y$) | $e$ at $\rho$; $y$ owns nothing | nothing to move; $\mathrm{NF}$ joins $e$, collects $y$ |
  | 3 ($e^+$ to $r$) | $e^-$ at $y$, $e^+$ at $\rho$ | $e^-$ forced back to $\rho$, $e$ joined; $y$ collected |
  | 4 ($f^-$ to $y$) | $e: r \to y$; $f$ at $\rho$ | $e^-$ forced back to $r$, $e$ joined (so $r$ loses the $e^+$ it just received); $\mathrm{NF}$ joins $f$, collects $y$ |
  | $r = \rho$: $f^-$ to $y$ | $f$ at $\rho$ | as step 2 |

  In every case no pipe of the creation survives and $r$ owns nothing new. Open decision `O-2`: whether an aborted creation is an accepted commit with consumed identities and a failure reply, or refuses the whole commit (then the table is never observable).
- **Reply:** `Some(Record{exec: y, pipe: e})` (for $\rho$: `pipe: f`).
- **Pairs:** +2 (+1 for $\rho$). **Allocation:** $y$, $e$, $f$ from $N(r)$ (two for $\rho$). **Order:** $r \mathrel{R} y$, $\rho \mathrel{R} y$. **Frame:** $X$, $N(r)$, $N(y)$, `evN`, the new refs, $Q_y$, $C_y$, $A_y$, runtime entries of $y$.

---

## Part 3 — Operations requested by executors

Common legality: $x \in X$; if $x$ has an environment its scope is active; carried values satisfy `ValidRetainedRefs` and transfer authorization.

### 3.1 `Send(x, r, v)`
- **Legal:** $\mathrm{loc}(r) = x$; the complement is owned by another executor; $v$ satisfies the contract (`in` toward a performer, `out` from it).
- **Effect:** `Send(r, v)`. No allocation; reply `none`. Root signals are `Send(ρ, f⁺, v)`.

### 3.2 `Transfer(x, r, y)` — handover
- **Legal:** $\mathrm{loc}(r) = x$; $y \ne x$ and $y \ne \mathrm{loc}(\bar r)$ (otherwise it is `Return`); $\mathrm{Conn}(x, y)$ — an existing pipe between $x$ and $y$ **in either direction** (`forbidden`, also for unknown or dead $y$); $r$ is not a root ref (`invalid`); for $r = e^-$: $e \notin \mathrm{dom}(\mathrm{Delivery})$ (`conflict`); the transfer judgement $\Sigma \vdash_p \mathrm{Transfer}(r, x, y)$ (`forbidden`).
- **Effect:** `Transfer(r, x, y)`. Events $x$ already received through $r$ stay in $Q_x(r)$. Acyclicity and uniqueness are checked on the commit's result.
- A handover to a **fresh** executor is a composition in one commit: `[Create(x, b, v), Transfer(x, r, y), …]`, connected by the new pipe.

### 3.3 `Return(x, r)` — give a ref back to its complement
- **Legal:** $\mathrm{loc}(r) = x$; a root `EventRef` may be returned (to $\rho$) at any point of the commit.
- **Effect:** `Transfer(r, x, loc(r̄))`; $\mathrm{NF}$ joins the pair. The counterpart's queue keeps every event already delivered; no event is created.
- **Compositions:** completion `[Send(x, e⁻, v), Return(x, e⁻)]`; cancellation `Return(x, e⁺)`; exit — return every ref, the root `EventRef` included, in any order.

### 3.4 Root connectivity at commit
- Refs owned by $\rho$ move only by the initial placement of the creation that issued them, or by `Kill` (D1.2 §4.3). A committed root connection's `EffectRef` therefore stays at $\rho$ for the connection's whole life.
- Root connectivity is judged on the commit's result (D1.2 §3 inv. 7): `[Return(f⁻), Return(e⁻)]` and `[Return(e⁻), Return(f⁻)]` are both accepted if $x$ ends owning nothing; `[Return(f⁻)]` while $x$ keeps $e^-$ is refused (`invalid`) because $x$ would be live without a root connection.

### 3.5 `Kill(x, y)` — logical forced termination
- **Legal (unchanged):** $y \in X$, $y \ne \rho$; $x = \rho$, a `kill` grant, or authorization; otherwise `forbidden` (also for unknown or dead $y$).
- **Effect — per Effect identity, not per ref.** Let $E_y := \{e \mid \mathrm{loc}(e^+) = y \lor \mathrm{loc}(e^-) = y\}$, taken in a fixed order. For each $e \in E_y$:
  1. if the complement of $y$'s ref is owned by another executor $z$, forced `Transfer(r, y, z)` (no `Delivery` block);
  2. if both refs are already at $y$ (a pair returned to $y$ earlier in the same commit, not yet normalized), nothing is moved;
  3. `Join(e)`.

  $y$ then owns nothing and $\mathrm{NF}$ collects it. Counterparts keep their queues and stay alive. No cascade. Every case is defined: no step needs `Transfer(r, y, y)`, and no identity is handled twice.
- **Why per identity.** A per-ref definition is undefined when $y$ already holds both refs: $A$ with $e: A \to B$ commits `[Return(e⁺), Kill(A, B)]`; after the return $B$ owns $e^+$ and $e^-$, and "return each ref to its complement's owner" would need `Transfer(e^±, B, B)`, which §4.3 of D1.2 excludes ($y \ne x$). Per identity, $e$ is simply joined.
- **Why `Kill` joins (a second reduction point).** $\Sigma' = \mathrm{NF}(\llbracket a \rrbracket \Sigma)$ remains the rule for every other reduction; `Kill` is the one operation that also reduces, and only the identities it ends. This is a deliberate design decision (A-14): a forced return can reunite a pair at the killer itself — `Kill(A, B)` with $e: A \to B$ moves $e^-$ to $A$ — and without the join a later operation of the same commit could move $e^-$ on (e.g. `Transfer(e⁻, A, C)`) and revive a pair that was being ended. Re-use is excluded (former `O-5`, closed by the designer's recommendation).
- `Kill` ends the executor **logically**; physical work already dispatched to a worker or to $\Omega$ is stopped, or not, by the runtime (D1.6 Δ3) and is never reported as a logical result. Which executors to kill (e.g. idle ones) is policy of the Bootstrap or a Provider, not core semantics.

### 3.6 `RevokeScope(x, s)`
Unchanged legality; removes $s$; then `Kill` of every live executor whose scope is $s$, in one commit.

### 3.7 Not operations
`Call(Existing)` (use `Send` on the existing pipe), `Forward(Fresh)` (a composition, §3.2), `Resolve`/`Withdraw` (compositions, §3.3), `Consume` and `Reflect` (events are simply handled).

---

## Part 4 — Engine operations

- **`ProviderCommit(w, x, ep, snapRev, mode)`** — D1.3 §5.
- **`EngineDefault(x, r, m)`** — $m$ is the head of $Q_x(r)$ and undeclared: remove it. Nothing else.
- **`NF`** — at the end of every commit (D1.2 §4.7).

## Part 5 — Registry, authority and data operations

`Register`, `Publish`, `Deprecate`, `Retire`, `Preview`, `CreateScope`, `Restrict`, `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject` — unchanged. `GrantAccess`/`RevokeAccess` — for `kill` and `restrict` only.

## Part 6 — Runtime operations

`Authenticate`, `RevokeSession` and external ingress per D1.6 Δ1. `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash` — unchanged, with `Delivery` per D1.6 Δ3.

---

## Part 7 — Summary

| Operation | Allocates | Pairs | Pipe relation $R$ | Queues |
|---|---|---|---|---|
| `Create` ($r \ne \rho$) | $y$, $e$, $f$ | +2 | $r \mathrel{R} y$, $\rho \mathrel{R} y$ | first event at $y$ |
| `Create` ($r = \rho$) | $y$, $f$ | +1 | $\rho \mathrel{R} y$ | first event at $y$ |
| `Send` | — | 0 | — | one event at the counterpart |
| `Transfer` (handover) | — | 0 | one edge moves | none |
| `Return` | — | −1 (by `Join`) | one edge disappears | none |
| `Kill` / `RevokeScope` | — | −$\lvert E_y \rvert$ | edges of $y$ disappear | $y$'s discarded |
| `Handle` / `EngineDefault` | — | 0 | — | one event removed |
