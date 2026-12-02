# D2 — Operational Semantics — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 3**  
Supersedes on approval: [`../D2-operations.md`](../D2-operations.md). Depends on the primitives of [`D1.2-execution.md`](D1.2-execution.md) Part II and the D1.3–D1.6 deltas.

---

## Part 1 — Commit

### 1.1 Operations and commit

An **operation** $a$ is a fixed composition of primitives; $\llbracket a \rrbracket_x : \Sigma \rightharpoonup \Sigma$ (with a reply value) is defined exactly when its legality holds and each primitive in it is defined. A proposal $p = (c', a_1, \ldots, a_n)$ (a Transition `Step`, D1.3 §4) or a single external or management request ($n = 1$) commits as

$$\Sigma \xrightarrow{\mathrm{Commit}(x, p)} \mathrm{NF}\big(\llbracket a_n \rrbracket_x \circ \cdots \circ \llbracket a_1 \rrbracket_x (\Sigma_c)\big)$$

where $\Sigma_c$ is $\Sigma$ with $C_x := c'$ after fencing, snapshot and `G_A` checks. If every $\llbracket a_i \rrbracket$ is defined and the result of $\mathrm{NF}$ satisfies $\mathrm{Valid}$, the commit is **accepted** (`rev` updated once, receipt recorded); otherwise it is **refused** and the state is exactly $\Sigma$. A `Handle` commit removes one event and installs a context; it contains no operation.

Normalization happens **once, at the end of the commit**. Inside the commit, redexes are inert: a ref returned by $a_i$ cannot be sent through or moved by $a_{i+1}$, and an executor that has given everything back is still present but owns nothing to act with.

### 1.2 Relations (structure unchanged)

`AuthOK` (worker authentication, external ingress D1.6 Δ1, Engine-internal), receipt lookup, fencing, **`Legal`** (per operation, defined directly below), **`Admissible`** (unauthenticated / replay / fresh-legal / fresh-illegal with staged refusal reason) and **`Step`** (= `Commit` plus receipt recording) keep the approved D2 §1.0–§1.2 shape and proof obligations (totality, soundness, completeness, refusal integrity, preservation).

**Refusal reasons:** a target that is unknown, dead or not reachable by $\mathrm{Conn}$ → `forbidden` (identical in all three cases: no existence leak); a negative authorization or acceptance verdict → `forbidden`; a cyclic or duplicate placement, a moved root connection, a self-transfer, a ref not owned or inert → `invalid`; handover of a dispatched obligation → `conflict`; snapshot or fence mismatch → `stale`.

### 1.3 Determinacy

Deterministic given the request, except relational `BuildEnv`/`Link` choices in creations (unchanged) and scheduling outside the Engine. Forced returns run in a fixed order of refs.

---

## Part 2 — Creation: the only source of pairs

### `Create(r, target, v)` → $(y, e)$

- **Legal:** $r \in X$; the target is a `Published` Definition reached by typed authorization (former `CreateRoot`) or by a frozen binding of $r$ (former `InvokeBinding`); $\mathrm{Authorize}_{p_r}(A_r, \mathrm{Create}(\mathit{target}))$; `BuildEnv` succeeds; attribution inherited, or `User(a)` only per D1.5 Δ1; $v \models \mathrm{in}(\mathit{target})$. Otherwise refused, nothing allocated.
- **Realization, $r \ne \rho$** (in this order; no normalization in between):
  1. $y := \mathrm{Create}(r, \mathit{init})$;
  2. $e := \mathrm{Issue}(r)$; $\mathrm{Transfer}(e^-, \rho, y)$;
  3. $\mathrm{Transfer}(e^+, \rho, r)$ — the judgement checks $\mathrm{Authorize}_{p_r}(A_r, \mathrm{Hold}(e^+, y))$ and $\mathrm{Accept}_{p_y}(A_y, \mathrm{Partner}(e^-, r))$; acyclicity and uniqueness hold because $y$ is fresh;
  4. $f := \mathrm{Issue}(r)$; $\mathrm{Transfer}(f^-, \rho, y)$ — the root connection ($f^+$ stays at $\rho$; unique because $e^+$ has already left $\rho$);
  5. $\mathrm{Send}(e^+, v)$ by $r$ — the first event: $Q_y(e^-) = [\mathrm{Data}(m, r, v)]$.
- **Realization, $r = \rho$:** step 1, then $f := \mathrm{Issue}(\rho)$; $\mathrm{Transfer}(f^-, \rho, y)$; $\mathrm{Send}(f^+, v)$ by $\rho$. One pipe is both the requester connection and the root connection.
- **Failure of step 3** (the judgement is false) — open decision `O-7`:
  (a) step 3 is undefined, the whole commit is refused, nothing is allocated; or
  (b) cleanup: $e^-$ is returned from $y$ to $\rho$ and no root connection is made; $\mathrm{NF}$ joins $e$ at $\rho$ and collects $y$; the reply reports failure; $y$ and $e$ stay allocated.
- **Reply:** `Some(Record{exec: y, pipe: e})` (for $\rho$: `pipe: f`).
- **Pairs:** +2 (+1 for $\rho$). **Allocation:** $y$, $e$, $f$ from $N(r)$ (two for $\rho$). **Order:** $r \mathrel{R} y$ and $\rho \mathrel{R} y$. **Frame:** $X$, $N(r)$, $N(y)$, `evN`, the new refs, $Q_y$, $C_y$, $A_y$, runtime entries of $y$.

---

## Part 3 — Operations requested by executors

Common legality: $x \in X$; if $x$ has an environment its scope is active; carried values satisfy `ValidRetainedRefs` and transfer authorization.

### 3.1 `Send(x, r, v)`
- **Legal:** $\mathrm{loc}(r) = x$; $r$ not inert; $v$ satisfies the contract (`in` toward a performer, `out` from it).
- **Effect:** `Send(r, v)`. No allocation; reply `none`. Root signals are `Send(ρ, f⁺, v)`.

### 3.2 `Transfer(x, r, y)` — handover
- **Legal:** $\mathrm{loc}(r) = x$, $r$ not inert; $y \ne x$ and $y \ne \mathrm{loc}(\bar r)$ (otherwise it is `Return`); $\mathrm{Conn}(x, y)$ (`forbidden`, also for unknown or dead $y$); $r$ is not a root `EventRef` (`invalid`); for $r = e^-$: $e \notin \mathrm{dom}(\mathrm{Delivery})$ (`conflict`); the judgement of D1.2 §4.3 (`invalid` for cycle or duplicate, `forbidden` for authorization or acceptance).
- **Effect:** `Transfer(r, x, y)`. Events $x$ already received through $r$ stay in $Q_x(r)$.
- A handover to a **fresh** executor is a composition in one commit: `[Create(x, b, v), Transfer(x, r, y), …]`, where $\mathrm{Conn}(x, y)$ comes from the new pipe.

### 3.3 `Return(x, r)` — give a ref back to its complement
- **Legal:** $\mathrm{loc}(r) = x$, $r$ not inert; for a root `EventRef`, the root rule of §3.4.
- **Effect:** `Transfer(r, x, loc(r̄))` → redex → joined by $\mathrm{NF}$. The counterpart's queue keeps every event already delivered.
- **Common compositions:** completion `[Send(x, e⁻, v), Return(x, e⁻)]` — the final datum is in the requester's queue after the pipe is gone; cancellation `Return(x, e⁺)` — the performer sees $e^-$ disappear from its view; exit `Return(x, rc(x)⁻)`.

### 3.4 Root rule
- $\rho$ never moves a committed root connection's $f^+$ (neither `Transfer` nor `Return`; only `Kill` ends a root connection by force).
- $x$ may `Return` its root `EventRef` **only when it is the last ref $x$ owns** at that point of the commit (`invalid` otherwise). Open decision `O-5` lists the alternatives.

### 3.5 `Kill(x, y)`
- **Legal (unchanged):** $y \in X$, $y \ne \rho$; $x = \rho$, a `kill` grant, or $\mathrm{Authorize}$; otherwise `forbidden` (also for unknown or dead $y$).
- **Effect:** for every $r \in P_y$, in order: forced `Transfer(r, y, loc(r̄))` (no root rule, no `Delivery` block). $\mathrm{NF}$ joins every pipe of $y$ and collects $y$. Counterparts keep their queues and stay alive; performers of $y$'s requests see their `EventRef` disappear, requesters see their `EffectRef` disappear. Nothing cascades.

### 3.6 `RevokeScope(x, s)`
Unchanged legality; removes $s$; then `Kill` of every live executor whose scope is $s$, in one commit.

### 3.7 Not operations
`Call(Existing)` (use `Send` on the existing pipe), `Forward(Fresh)` (a composition, §3.2), `Resolve`/`Withdraw` (compositions, §3.3), `Consume` and `Reflect` (events are simply processed by the Handler).

---

## Part 4 — Engine operations

- **`ProviderCommit(w, x, ep, snapRev, mode)`** — D1.3 §4: `Handle(r, m, c')` removes the head event $m$ of $Q_x(r)$; `Step(c', ā)` commits per §1.1.
- **`EngineDefault(x, r, m)`** — $m$ is the head of $Q_x(r)$ and undeclared: remove it. Nothing else.
- **`NF`** — at the end of every commit (D1.2 §4.7).

## Part 5 — Registry, authority and data operations

`Register`, `Publish`, `Deprecate`, `Retire`, `Preview`, `CreateScope`, `Restrict`, `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject` — unchanged. `GrantAccess`/`RevokeAccess` — for `kill` and `restrict` only.

## Part 6 — Runtime operations

`Authenticate`, `RevokeSession` and external ingress per D1.6 Δ1. `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash` — unchanged, with `Delivery` per D1.6 Δ3.

---

## Part 7 — Summary

| Operation | Allocates | Pairs | Order ($R$) | Queues |
|---|---|---|---|---|
| `Create` ($r \ne \rho$) | $y$, $e$, $f$ | +2 | $r \mathrel{R} y$, $\rho \mathrel{R} y$ | first event at $y$ |
| `Create` ($r = \rho$) | $y$, $f$ | +1 | $\rho \mathrel{R} y$ | first event at $y$ |
| `Send` | — | 0 | — | one event at the counterpart |
| `Transfer` (handover) | — | 0 | one edge moves | none |
| `Return` | — | −1 (by `Join`) | one edge disappears | none |
| `Kill` / `RevokeScope` | — | −(refs of $y$) | edges of $y$ disappear | $y$'s discarded |
| `Handle` / `EngineDefault` | — | 0 | — | one event removed |
