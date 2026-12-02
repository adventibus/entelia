# D2 — Operational Semantics — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 2**  
Supersedes on approval: [`../D2-operations.md`](../D2-operations.md). Depends on the algebra of [`D1.2-execution.md`](D1.2-execution.md) Part II and the D1.3–D1.6 deltas.

Notation: $x$ is the acting execution; $\mathrm{hold}^\pm(e)$ the holder of $e^\pm$; "forced cancel of $e$ at $z$" is $\mathrm{Transfer}(e, -, z, \mathrm{none}, \mathrm{some}(\mathrm{Cancelled}, \mathrm{none}))$ performed by the Engine.

---

## Part 1 — Two layers

### 1.1 Algebra layer: operations

An **operation** $a$ is a fixed composition of algebra functions (D1.2 Part II). Its meaning is a partial function
$$\llbracket a \rrbracket_x : \Sigma \rightharpoonup \Sigma \qquad \text{(with a reply value)}$$
defined exactly when its legality holds and every algebra function in it is defined. Every operation ends with **`Collect`** (D1.2 §7), so its result satisfies $\mathrm{Valid}_X$ — this is per-Effect closure. Inside an operation only $\mathrm{WF}$ is required and `Collect` never runs (so, e.g., a Birth's intermediate states may hold an unconnected execution).

Each operation's contract below gives: request domain · authority & legality · identity allocation · exact transformation · deliveries · result · order effect · collection · refusal · frame · determinacy.

### 1.2 Operational layer: commit

$$\Sigma \xrightarrow{\;\mathrm{Commit}(x, p)\;} \Sigma'$$

for a proposal $p = (c', a_1, \ldots, a_n)$ (from a Transition or Handler, D1.3) or a single external/management request ($n = 1$, no context change):

$$\Sigma' = \llbracket a_n \rrbracket_x \circ \cdots \circ \llbracket a_1 \rrbracket_x (\Sigma_c)$$

where $\Sigma_c$ is $\Sigma$ with the consumed items removed and $c_x := c'$ (after fencing, snapshot and `G_A`/`R_h` checks). If every $\llbracket a_i \rrbracket$ is defined the commit is **accepted** and `rev` is updated once (D1.6 Δ4); otherwise it is **refused** and the domain state is exactly $\Sigma$. Because each $\llbracket a_i \rrbracket$ ends with `Collect`, an execution terminated by $a_i$ cannot act in $a_{i+1}$ (it is no longer live): e.g. in `Transfer(e); Invoke(f)` by an execution whose last non-root endpoint was $e$, the `Invoke` is undefined and the whole commit is refused.

### 1.3 Relations (structure unchanged)

`AuthOK` (D1.6 Δ1 for external ingress; worker authentication; Engine-internal), receipt lookup, fencing, **`Legal`** (per operation, defined below directly — never as existence of a step), **`Admissible`** (the four cases: unauthenticated / replay / fresh-legal / fresh-illegal with the staged refusal reason) and **`Step`** (= `Commit` above, plus receipt recording) keep the approved D2 §1.0–§1.2 shape and proof obligations (totality, soundness, completeness, refusal integrity, preservation).

**Staged refusal reasons** (stage 4 authority/liveness, stage 5 operation guards), additions:
- reaching an execution without $\mathrm{Conn}$, or an unknown or dead execution: `forbidden` (never `unknown`: identity probing must not reveal existence);
- a `reversed` order classification, a reunion without explicit outcome, moving a root connection, a self-call: `invalid`;
- moving an obligation with recorded delivery state: `conflict`.

### 1.4 Determinacy

Deterministic given the request, except relational `BuildEnv`/`Link` choices in births (unchanged) and scheduling outside the Engine. Forced cancellations run in $\le_E$ order.

---

## Part 2 — Birth (shared operation)

### 2.1 `Birth(x, init, open, place)` → $(y, c, f)$

Used by `CreateRoot`, `InvokeBinding` and fresh `Forward`.

- **Domain:** $x$ live; `init` = the child's $(p, s, c_0)$, environment, ceiling and attribution (computed by `BuildEnv`, D1.5); `open` = the opening body if the creation identity becomes the request pipe; `place` ∈ {`request`, `identity-only`}.
- **Allocation:** $c := \mathrm{Allocate}(x)$, $f := \mathrm{Allocate}(x)$ (so $f = \mathrm{rc}(y)$); $y := \mathrm{child}(c)$. Additional pipes, if an operation needs them, are allocated the same way — there is no one-pipe-per-birth rule.
- **Transformation (no `Collect` in between):**
  1. `Initialize(y, init)`;
  2. `Split(f, y, none)` — the root connection, registered silently;
  3. if `place = request`: `Split(c, y, some(open))` then, unless $x = \rho$, `Transfer(c, +, x, none, none)` — $\mathrm{classify}(x, y)$ is `incomparable` ($y$ is new), so $\mathrm{Ord}$ is extended with $x \prec y$;
  4. if `place = identity-only`: $c$ stays allocated and unused (finished).
- **Postcondition (the semantic promise of Birth):** $y \notin \mathrm{Born}(\Sigma)$; $y$ initialized (context, environment, attribution, queue, `NextEpoch(y) = 0`, `rev(y) = 0`); $\mathcal{I}(f) = (\rho, y)$; with `request`, $\mathcal{I}(c) = (x, y)$ and $Q(y)(c^-) = [\mathrm{Arrive}(m, x, \mathit{open})]$. None of "an execution without its root connection", "a pipe without its execution", "an uninitialized execution" or "a request `EffectRef` still at $\rho$" exists after Birth.
- **Consequence:** for $x = \rho$ with `place = request`, $y$ holds only $c^-$ and $f^-$, both root-connected, so the closing `Collect` of the enclosing Effect terminates $y$ (open decision `D-1`).

---

## Part 3 — Effects (requested by executions)

Common legality: $x$ live; if $x$ has an environment, its scope is active; every carried value satisfies `ValidRetainedRefs` and transfer authorization.

### 3.1 `CreateRoot(x, k, c_prof, c_ov, λ, scope, A_req, att?, b)`
- **Legal:** typed `Authorized`; scope active; $k$ `Published`; `BuildEnv` succeeds (unchanged); $b \models \mathrm{in}(k)$; attribution: inherited from $x$, or `User(a)` only if $x$ is an authorized Auth-Provider execution and $a \in \mathrm{Sessions}$ (D1.5 Δ1).
- **Realization:** `Birth(x, init, b, request)`; `Collect`.
- **Reply:** `Some(Record{exec: y, interaction: c})`. **Order:** $x \prec y$ added. **Refusal:** any failure → refused, nothing allocated (`G-link-14`). **Frame:** only $y$'s entries, $N(x)$, `evN`, $\mathcal{I}(c), \mathcal{I}(f)$, $\mathrm{Ord}$ change.

### 3.2 `InvokeBinding(x, bid, c_ov, λ_ov, A_req, b)`
- **Legal (structural, else refused):** $x$ has an environment with binding `bid` (`unknown`), invocation `Authorized` (`forbidden`), $b \models \mathrm{in}(\mathrm{target})$ and valid references (`invalid`).
- **Realization — created:** `Birth(x, init, b, request)` with the frozen binding target, attenuated ceiling, child links, inherited attribution; `Collect`. Reply `Some(enc(c))`.
- **Realization — authorized dynamic creation failure** (`BuildEnv` fails or the attenuated ceiling lacks `requires`): $c := \mathrm{Allocate}(x)$; `Split(c, x, none)`; `Transfer(c, +, x, none, some(Failed, Some(enc(reason))))` — `equal` → `Join`: $\mathrm{End}(\mathrm{Failed}, \ldots)$ in $Q(x)(c^+)$; no child; reply `Some(enc(c))`. Accepted failure and refusal stay distinct.
- **Order:** $x \prec y$ added when created; nothing otherwise.

### 3.3 `Call(x, Existing(y), b)`
- **Legal:** $y \neq x$ (no self-call, `invalid`); $\mathrm{Conn}(x, y)$ (`forbidden`, also for unknown/dead $y$); $b \models \mathrm{in}(y)$.
- **Realization:** $e := \mathrm{Allocate}(x)$; `Split(e, y, some(b))`; `Transfer(e, +, x, none, none)`; `Collect`.
- **Order:** `keep` if $x \prec y$; `incomparable` cannot occur for a $\mathrm{Conn}$ target (an existing pipe already orders $x \prec y$, or $x = \rho$); `reversed` impossible likewise. *(If `D-4` admits further ways to reach existing executions, `incomparable` → extend and `reversed` → refuse apply.)*
- **Reply:** `Some(enc(e))`. **Frame:** $N(x)$, `evN`, $\mathcal{I}(e)$, $Q(y)(e^-)$.

### 3.4 `Send(x, e, σ, v)`
- **Legal:** $e^\sigma \in P(x)$; $v \models \mathrm{in}(d)$ if $\sigma = +$, $v \models \mathrm{out}(d)$ if $\sigma = -$, with $d$ the definition of $\mathrm{hold}^-(e)$.
- **Realization:** `Send(e, σ, v)`; `Collect` (no change). No allocation. **Reply:** `none`. **Frame:** `evN` and one partition of the counterpart.
- Root signals are `Send` by $\rho$ through a root connection.

### 3.5 `Forward(x, e, σ, dest, b, onJoin?)` — hand over either endpoint
- **Legal:** $e^\sigma \in P(x)$; not a root connection (`invalid`); for $\sigma = -$: $e \notin \mathrm{dom}(\mathrm{Delivery})$ (`conflict`) and the contract rule of D1.5 Δ4; `dest`:
  - `Existing(y)`: $y \neq x$; $\mathrm{Conn}(x, y)$ (`forbidden`);
  - `Fresh(bid, …)`: frozen binding and `BuildEnv` (as `InvokeBinding`, but failure → refused `invalid`: a handover cannot produce a `Failed` interaction).
- **Realization:** `Existing(y)`: `Transfer(e, σ, y, some(b), onJoin)`. `Fresh`: `Birth(x, init, —, identity-only)` then `Transfer(e, σ, y, some(b), onJoin)`. Then `Collect` — $x$ is terminated if this was its last non-root endpoint (tail call).
- **Order:** by classification: `keep`; `incomparable` → extend (e.g. handing $e^+$ to an execution unrelated to the performer); `reversed` → refused; `equal` (handing $e^-$ to $\mathrm{hold}^+(e)$, or $e^+$ to $\mathrm{hold}^-(e)$) → `Join` with the request's explicit `onJoin`, refused if absent. A transfer payload is never taken as a result.
- **Reply:** `none`, or `Some(enc(y))` for `Fresh`. **Provenance:** a fresh destination is $\mathrm{child}(c)$ of the forwarding operation's own allocation; $e$ and $\mathrm{req}(e)$ never change.

### 3.6 `Resolve(x, e, r)` — final response
- **Legal:** $e^- \in P(x)$; result validation unchanged (an `Ok` value against `out`; references under every outcome); permitted below `requires` after `Restrict` (`S7`).
- **Realization:** `Transfer(e, −, hold⁺(e), none, some(r))` → `equal` → `Join`: $\mathrm{End}(r)$ appended to $Q(\mathrm{hold}^+(e))(e^+)$ after any earlier data; `Delivery(e)` removed; `Collect` (may terminate $x$).
- **Reply:** `none`. No allocation.

### 3.7 `Withdraw(x, e)` — cancellation by the requester side
- **Legal:** $e^+ \in P(x)$; or $e$ already joined with its `End` still in $Q(x)(e^+)$ (`S13`: accepted, nothing changes).
- **Realization:** forced cancel of $e$ at $x$ (whatever $\mathrm{hold}^-(e)$ is): `equal` → `Join` at $x$: $\mathrm{End}(\mathrm{Cancelled}, \mathrm{none})$ in $Q(x)(e^+)$; `Delivery(e)` removed; data already delivered to the former performer stays there; `Collect` (the performer may terminate).
- **Reply:** `none`.

### 3.8 `Kill(x, Existing(y))`
- **Legal (unchanged):** $y$ live, $y \neq \rho$; $x = \rho$, a `kill` grant within $A_x$, or `Authorized`; otherwise `forbidden` (also for unknown/dead $y$).
- **Realization:** for every $e^- \in P(y)$ in $\le_E$ order — root connections included — forced cancel of $e$ at $\mathrm{hold}^+(e)$; then `Collect`: $P_\rho(y) = \varnothing$, so $y$ is released, its awaited requests are cancelled at $y$, and executions left holding only root connections terminate in cascade.
- **Reply:** `none`.

### 3.9 Result consumption is not an Effect
Consuming a result is processing its `End` item inside a commit (D1.3 §2). The former `Consume` Effect does not exist.

---

## Part 4 — Engine operations (internal; not Effects)

### 4.1 `ProviderCommit(w, x, ep, snapRev, mode, c', ā)`
`Commit(x, p)` of §1.2 with: worker authentication and fencing (`stale`), `snapRev = rev(x)` (`stale`), `mode = Transition(prefix)` consuming exactly that prefix of each $e^+$ partition or `Handle(e, m)` consuming exactly that head item of an $e^-$ partition, context typing, `G_A`/`R_h`. Any refused operation refuses all.

### 4.2 `EngineDefault(x, e, m)`
Legal: $x$ live; $(e, -, m)$ is the head of $Q(x)(e^-)$ and not in `Declared_s`. Consumes it; if it is an `Arrive` and $e^- \in P(x)$: `Transfer(e, −, hold⁺(e), none, some(Rejected, none))` → `Join`. Then `Collect`. No allocation.

### 4.3 `Collect`
D1.2 §7, at the end of every operation.

---

## Part 5 — Registry, authority and data operations

- `Register`, `Publish`, `Deprecate`, `Retire`, `Preview` — unchanged (contracts per D1.4 Δ1).
- `CreateScope`, `Restrict`, `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject` — unchanged.
- `GrantAccess` / `RevokeAccess` — unchanged, for `kill` and `restrict` only (D1.5 Δ3).
- `RevokeScope(x, s)` — unchanged legality; realization: remove $s$; for every live $y$ with scope $s$, as `Kill` (forced cancel of every $e^- \in P(y)$); `Collect`.

## Part 6 — Runtime operations

- `Authenticate(x, a)` — legal iff $x$ live, $p_x = \mathrm{Auth}$, `Authorized`; $\mathrm{Sessions}' := \mathrm{Sessions} \cup \{a\}$. Creates no execution.
- `RevokeSession(x, a)` — legal iff $x$ attributed `User(a)` acting through external ingress, or `Authorized`; removes $a$. Ends no execution.
- `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash` — unchanged, with `Delivery` aligned to $P^-$ (D1.6 Δ3); `AssignWorker` recovery mode requires $P^-(x) \neq \varnothing$ beyond root connections.
- External requests follow D1.6 Δ1.

---

## Part 7 — Summary

| Operation | Allocates | Algebra | Order | Deliveries | Result | Collect effect |
|---|---|---|---|---|---|---|
| CreateRoot / InvokeBinding ok | $c$, $f$ | Initialize; Split $f$; Split $c$; Transfer $c^+$ | $x \prec y$ | `Arrive` at $y$ | reply | none (except `D-1` for $x = \rho$) |
| InvokeBinding fail | $c$ | Split; Transfer → Join | — | `End(Failed)` at $x$ | reply + End | none |
| Call | $e$ | Split; Transfer $e^+$ | keep | `Arrive` at $y$ | reply | none |
| Send | — | Send | — | `Data` at counterpart | — | none |
| Forward | ($c$, $f$ if fresh) | [Birth]; Transfer | keep / extend / join / refuse | `Arrive` at dest | — | may terminate $x$ |
| Resolve | — | Transfer → Join | — | `End(r)` at requester side | End | may terminate $x$ |
| Withdraw | — | forced Transfer → Join | — | `End(Cancelled)` at $x$ | End | may terminate performer |
| Kill / RevokeScope | — | forced Transfers → Join | — | `End(Cancelled)` at requesters | End | releases $y$, cascades |
| EngineDefault | — | maybe Transfer → Join | — | maybe `End(Rejected)` | End | may terminate |
| other M/P | — | — | — | — | — | none |
