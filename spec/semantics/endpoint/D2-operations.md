# D2 — Operational Semantics over the Endpoint Algebra

Status: **CANDIDATE — PHASE D**  
Supersedes on approval: [`../D2-operations.md`](../D2-operations.md).  
Depends on: [`D1.2-execution.md`](D1.2-execution.md) (algebra: `Split`, `Send`, `Transfer`, `Join`; `ProcessEvent`; `Collect`) and the deltas of D1.3–D1.6.

Notation: $x$ is the acting execution ($x_{\mathrm{act}}$ of the request); $j$ is the identity allocated for the Effect itself; $e$ is the identity an Effect acts upon. "**Elide**" abbreviates $\mathrm{Split}(x, x, \mathrm{none}, \mathrm{none})$ — allocate $j$ and finish it at once (result-free immediate success). $\mathrm{at}^\pm(e)$ is the execution of $e^\pm$.

---

## Part 1 — Common structure

### 1.1 Pipeline

Every request is evaluated as

**Validate → Realize → Normalize → Collect → Commit**

| Stage | Content |
|---|---|
| Validate | `AuthOK`, receipt lookup, worker fencing, `Legal` (staged; §1.3) |
| Realize | the operation's algebra script (Part 2–5), applied to a tentative state |
| Normalize | each `Split`/`Transfer` classifies its tentative positions: strictly ordered → keep; equal → `Join`; reversed/incomparable → the whole request is refused |
| Collect | `Collect` (D1.2 §7) after every Effect of a batch (`S17d`) |
| Commit | atomic commit of $\Sigma_{\mathrm{dom}}$, `rev` update once per transaction (D1.6 Δ3), receipt if keyed |

A refused request (any stage) leaves $\Sigma_{\mathrm{dom}}$ unchanged and allocates nothing; protocol recording follows `S3-b` exactly as in the approved D2 §1.0–§1.2.

### 1.2 Relations (unchanged)

`AuthOK`, `Legal` (non-circular, per operation), `Admissible` (four cases), `Step`, the reply domain $\mathrm{Reply} ::= \mathrm{Accepted}(\mathrm{Option}(V)) \mid \mathrm{Refused}(\mathrm{RefusalReason})$ and the seven proof obligations (normative/operational totality, soundness, completeness, refusal integrity, preservation, Worker refinement) are those of the approved D2 §1.0.

### 1.3 Staged refusal (unchanged order, two new reasons in stage 5)

(1) `unauthenticated` → (2) replay/`conflict` → (3) fencing `stale` → (4) authority & liveness `forbidden`/`unknown` → (5) operation guards: `stale`, `invalid`, `conflict`, `in_use`, `not_assignable`. New stage-5 conditions:

- **order violation** — a `Split` or keeping `Transfer` whose tentative positions are reversed or incomparable: `invalid`;
- **undrained endpoint** — a voluntary move or join of an endpoint while events of that Effect delivered to the mover are still unprocessed (§2.4, §2.6): `conflict`.

### 1.4 Atomicity and determinacy

Every operation is atomic. All operations are deterministic given the request except: `CreateRoot`, `InvokeBinding` and fresh `Forward` (relational `BuildEnv`/`Link`, unchanged), and the scheduling choices outside the Engine. `CancelAll` and `Collect` use canonical $\le_E$ order.

---

## Part 2 — Class E: Effects

Every accepted Effect performs exactly one `Split` (allocating $j$ or the delegated $e$).

| # | Effect | Realization (algebra script) | Reply |
|---|---|---|---|
| 2.1 | `Call(x, Existing(y), b)` | $e := \mathrm{Split}(x, y, b)$ | `Some(enc(e))` |
| 2.2 | `CreateRoot(x, k, …, b)` | birth $y := \mathrm{child}(e)$; $e := \mathrm{Split}(x, y, b)$ | `Some(Record{exec: y, interaction: e})` |
| 2.3a | `InvokeBinding` — created | birth $y := \mathrm{child}(e)$; $e := \mathrm{Split}(x, y, b)$ | `Some(enc(e))` |
| 2.3b | `InvokeBinding` — dynamic failure | $e := \mathrm{Split}(x, x, \mathrm{none}, \mathrm{some}(\mathrm{Failed}, \mathrm{some}(\mathit{err})))$ | `Some(enc(e))` |
| 2.4 | `Forward(x, e, σ, dest, b)` | Elide; [birth $y := \mathrm{child}(j)$ if `Fresh`]; $\mathrm{Transfer}(x, e, \sigma, y, b, \mathrm{none})$ — must **keep** | `none` / `Some(enc(y))` if `Fresh` |
| 2.5 | `Send(x, e, v)` | Elide; $\mathrm{Send}(x, e, v)$ | `none` |
| 2.6 | `Resolve(x, e, r)` | Elide; $\mathrm{Transfer}(x, e, -, \mathrm{at}^+(e), \mathrm{none}, \mathrm{some}(r))$ — **Joins** | `none` |
| 2.7 | `Withdraw(x, e)` | Elide; if open: forced $\mathrm{Transfer}(e, -, x, \mathrm{some}(\mathrm{Cancelled}, \mathrm{none}))$ — **Joins** at $x$ | `none` |
| 2.8 | `Consume(x, e)` | Elide; remove $\mathcal{I}(e) = \mathrm{Settled}(x, r)$ | `Some(enc(r))` |
| 2.9 | `Kill(x, Existing(y))` | Elide; for $e \in R(y)$ in $\le_E$: forced return of $e^-$ to $\mathrm{at}^+(e)$ with $(\mathrm{Cancelled}, \mathrm{none})$ — each **Joins** | `none` |

Common legality for every Effect: $x \in L$; if $x \in \mathrm{dom}(\mathcal{E})$, its scope is active; every value carried satisfies `ValidRetainedRefs` and transfer authorization; the issuer is never the target of its own delegated Effect ($y \neq x$, so ordinary self-calls do not exist).

### 2.1 `Call(x, Existing(y), b)`
- **Legal:** $y \in \mathrm{dom}(\mathcal{E})$ live; $x \prec y$; $x = \rho \lor \mathrm{GrantOK}(x, y, \mathrm{call})$; $b \models \mathrm{in}(y)$.
- **Frame:** $N(x)$, `evN`, $\mathcal{I}(e)$, $Q(y)$ (one `Arrive`). Live set unchanged ($y$ already live; edge $x \to y$ added).
- **Refusals:** unauthorized or $y$ not live without grant → `forbidden`; $y \notin L$ for $\rho$ → `unknown`; not $x \prec y$ → `invalid`; schema/ref → `invalid`.

### 2.2 `CreateRoot` and 2.3 `InvokeBinding`
Legality, `BuildEnv`, attenuation, structural-vs-dynamic distinction, and the coupled birth of $y$ ($N(y) = 0$, $Q(y) = []$, $\mathcal{K}(y)$, $\mathcal{E}(y)$, `NextEpoch(y) = 0`, `rev(y) = 0`) are **unchanged** from the approved D2 §4.4–§4.5. $x \prec \mathrm{child}(e)$ holds by the order law, so the Split always keeps. The dynamic-failure case is a Split at the issuer with a result: `Settled(x, (Failed, Some(err)))` + `Comp(e)` in $Q(x)$, no child born, never elided (`TF-19`). Unauthorized or structurally invalid invocation is refused (no identity allocated).

### 2.4 `Forward(x, e, σ, dest, b)` — handover of either endpoint
- **Common legal:** $x \in \mathrm{dom}(\mathcal{E})$; $x$ holds $e^\sigma$ ($l^\sigma = \mathrm{Held}(x)$); **drained**: no event with $\mathrm{subj} = e$ in $Q(x)$; the tentative positions after moving $e^\sigma$ to $y$ are strictly ordered (`Forward` never joins: a handover that would reunite the endpoints is refused `invalid` — settling is `Resolve`, cancelling is `Withdraw`).
- **$\sigma = -$ (hand over the obligation):** $e \notin \mathrm{dom}(\mathrm{Delivery})$ (`conflict`); `Existing(y)`: $(x, y, \mathrm{call}) \in G$ within $A_x$; `Fresh(bid, …)`: frozen binding and `BuildEnv` as in the approved D2 §2.2 Case B; contracts per D1.5 Δ3. For `Fresh`, $\mathrm{at}^+(e) \prec x \prec \mathrm{child}(j)$, so it always keeps.
- **$\sigma = +$ (hand over the request):** `Existing(z)`: $(x, z, \mathrm{call}) \in G$; $z \prec \mathrm{at}^-(e)$ required (else `invalid`). `Fresh`: allowed by the algebra only if $\mathrm{child}(j) \prec \mathrm{at}^-(e)$ — whether this can ever hold depends on `O-1`.
- **Postconditions:** $e$, its provenance and the other endpoint are unchanged; $e^\sigma$ becomes `Queued(y, m)` with `Arrive(m, x, e, σ, b)` in $Q(y)$; $j$ is finished. `Collect` may then collect $x$ (tail call) — the moved endpoint keeps $y$ supported (for $\sigma = -$) or keeps the performer supported through $y$ (for $\sigma = +$).
- **Creation provenance vs. moved endpoint:** a fresh destination is $\mathrm{child}(j)$, never derived from $e$.

### 2.5 `Send(x, e, v)` — bidirectional data
- **Legal:** $e \in P_{\mathrm{in}}(x) \cup P_{\mathrm{out}}(x)$; $v \models \mathrm{up}(d)$ if $x$ holds $e^-$, $v \models \mathrm{down}(d)$ if $x$ holds $e^+$, where $d$ is the definition of the current $e^-$ holder.
- **Postconditions:** one `Data(m, x, e, v)` in the queue of the other side's execution; no endpoint change; $j$ finished. Repeated sends never consume the endpoint (multiple messages over one relation).
- The former `Emit(x, i, v)` is `Send` by the $e^-$ holder; downstream `Send` by the $e^+$ holder is new.

### 2.6 `Resolve(x, e, r)` — settlement
- **Legal:** $e \in P_{\mathrm{in}}(x)$; **drained**; result validation as in the approved D2 §2.4 (Ok values against `out(x)`, references under every outcome). Permitted after `Restrict` below `requires(x)` (`S7`).
- **Postconditions:** the Transfer of $e^-$ to $\mathrm{at}^+(e)$ has equal positions → `Join`: $\mathcal{I}(e) := \mathrm{Settled}(\mathrm{at}^+(e), r)$, `Comp(e)` appended to that execution's queue (after any earlier events of $e$ there, e.g. an unadmitted `Arrive` of $e^+$); `Delivery(e)` removed; ghost records $r$; $j$ finished. `Collect` may collect $x$.

### 2.7 `Withdraw(x, e)` — owner-initiated cancellation (`S13`)
- **Legal:** $e \in P_{\mathrm{out}}(x)$, or $\mathcal{I}(e) = \mathrm{Settled}(x, \cdot) \land \mathrm{Pending}(e)$.
- **Open:** forced return of $e^-$ (queued or held, no drain requirement for the forced side) → `Join` at $x$ with $(\mathrm{Cancelled}, \mathrm{none})$: `Settled(x, (Cancelled, none))` + `Comp(e)`; `Delivery(e)` removed. Events of $e$ already delivered to the former holder stay there as data-only (`KeepMsg`), including an unadmitted `Arrive`.
- **Pending:** nothing besides eliding $j$; the settled result and its `Comp` are untouched (`TR-6`, `TF-16`).

### 2.8 `Consume(x, e)` — result consumption
- **Legal:** $(e, r) \in E_{\mathrm{ready}}(x)$ (the `Comp` was processed).
- **Postconditions:** $e$ becomes finished; reply carries $r$. Delayed consumption is allowed indefinitely while $x$ lives.

### 2.9 `Kill(x, Existing(y))`
- **Legal:** unchanged ($y \in L \setminus \{\rho\}$; $\rho$, grant within $A_x$, or `Authorized`).
- **Postconditions:** every obligation at $y$ (queued or held) is cancelled into its requester's side; $y$ loses all support and is collected together with everything only it supported. Results already settled at $y$ are discarded with $y$; pipes whose $e^+$ was at $y$ are annihilated by `Collect` (their performers lose that support).

### 2.10 Derived pattern: elevation (not an operation)

When $U \prec A \prec B$ with pipes $U \to A$ ($e_1$) and $A \to B$ ($e_2$), $B$ can reach $U$ without a reverse pipe:

1. $B$: `Send(B, e_2, v)` with payload `{target: U-identity, corr: k, body: …}` → `Data` in $Q(A)$.
2. $A$'s Handler, seeing `target ≠ A`, relays: `Send(A, e_1, v')` → `Data` in $Q(U)$.
3. $U$ answers downstream along the same pipes: `Send(U, e_1, w)` → $Q(A)$; $A$ relays `Send(A, e_2, w')` → $Q(B)$.

Properties: no new pipe, order and support unchanged, every hop is an ordinary authorized `Send` checked against `up`/`down` schemas. Normative constraints: `target` is routing **data**, never authority; a reply is linked to its question only by a correlation value carried in the payload (`O-6`); $U \prec B$ does **not** imply a pipe chain exists — elevation is possible only along actual open pipes. Whether relaying is done by the Engine automatically or by each Handler explicitly is open (`O-5`); this candidate specifies only the explicit form, which needs nothing beyond `Send`.

---

## Part 3 — Class I: internal transformations and the transaction envelope

### 3.1 `ProviderCommit(w, x, ep, snapRev, mode, c', ē)` (structure unchanged)
Validation as in the approved D2 §3.1 (fencing, strict `snapRev = rev(x)`, exact view and event binding, context typing, $G_A$/$R_h$). With `mode = Event(ev)`, `ProcessEvent(x, ev)` runs **once** (admitting an arriving endpoint, making a result Ready); then $c'$; then each $e_m \in ē$ with Normalize + `Collect` at each boundary (`S17d`). Any refused step refuses the whole batch atomically.

### 3.2 `EngineDefault(x, ev)` — undeclared event
- **Legal:** $x \in L$, `Selectable(Q(x), ev)`, $\mathit{ev} \notin \mathrm{Declared}_{s_x}$.
- **Realization:** `ProcessEvent(x, ev)` once; then
  - `Arrive` that admitted $e^-$: forced return with $(\mathrm{Rejected}, \mathrm{none})$ → `Join` at $\mathrm{at}^+(e)$;
  - `Arrive` that admitted $e^+$: forced return of $e^-$ to $x$ with $(\mathrm{Cancelled}, \mathrm{none})$ → `Join` at $x$;
  - anything else: nothing more.
  Then `Collect`. No identity is allocated (internal), no forwarding authority is invented, no obligation is silently dropped, completion reflection is never skipped (`S8a`, `TF-13`).

### 3.3 `ProcessEvent` alone is not submittable
It is applied only inside `ProviderCommit` and `EngineDefault` (Gate C decision P-1, retained).

---

## Part 4 — Registry and composition operations

`Register`, `Publish`, `Deprecate`, `Retire`, `Preview` — **unchanged** (approved D2 §4.1–§4.3), with `CallContract` per the D1.4 delta.

## Part 5 — Authority and data operations

- `CreateScope` — unchanged.
- `RevokeScope(x, s)` — unchanged legality; realization: remove $s$; for $e \in \bigcup_{F_y.\mathrm{scope} = s} R(y)$ in $\le_E$: forced return of $e^-$ to $\mathrm{at}^+(e)$ with $(\mathrm{Cancelled}, \mathrm{none})$ (each Joins); `Collect`. No identity allocated (management op).
- `Restrict`, `GrantAccess`, `RevokeAccess` — unchanged (they touch $G$ and $\mathcal{E}$ only; no endpoint changes).
- `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject` — unchanged.

## Part 6 — Runtime and recovery operations

`Authenticate`, `RevokeSession`, `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash` — **unchanged**, with `Delivery` keyed by $E$ and aligned to $P_{\mathrm{in}}$ (D1.6 Δ2). `AssignWorker` recovery mode requires $R(x) \ne \varnothing$.

---

## Part 7 — Operation table (summary)

| Operation | Class | Allocates $E$ | Algebra | Endpoint effect | Events | Collect |
|---|---|---|---|---|---|---|
| Call | E | $e$ | Split keep | new pipe $x \to y$ | Arrive@y | no change |
| CreateRoot / InvokeBinding ok | E | $e$ | birth; Split keep | new pipe $x \to \mathrm{child}(e)$ | Arrive@child | no change |
| InvokeBinding fail | E | $e$ | Split join(result) | none (Settled at $x$) | Comp@x | no change |
| Forward | E | $j$ | elide; Transfer keep | one endpoint moved | Arrive@dest | may collect $x$ |
| Send | E | $j$ | elide; Send | none | Data@other side | no change |
| Resolve | E | $j$ | elide; Transfer join(r) | pipe closed | Comp@$e^+$ side | may collect $x$ |
| Withdraw (open) | E | $j$ | elide; forced Transfer join(Cancelled) | pipe closed | Comp@x | may collect former holder |
| Withdraw (pending) | E | $j$ | elide | none | none | no change |
| Consume | E | $j$ | elide; remove result | none | none | no change |
| Kill | E | $j$ | elide; forced Transfers join(Cancelled) | all pipes into $y$ closed | Comp@requesters | collects $y$ |
| ProviderCommit | envelope | per Effect | per Effect | per Effect | per Effect | per boundary |
| EngineDefault | I | none | ProcessEvent; maybe forced Transfer join | maybe pipe closed | maybe Comp | yes |
| RevokeScope | M | none | forced Transfers join(Cancelled) | pipes into scope closed | Comp@requesters | yes |
| other M/P | M/P | none | none | none | none | no |
