# D2 — Unified Normative Operational Semantics

Status: **APPROVED — GATE D2 (Normative Operational Semantics Frozen)**  
Foundation: Approved D1 baseline (`fca1003`: [`D1.0-constitution.md`](D1.0-constitution.md), [`D1.1-domains.md`](D1.1-domains.md), [`D1.2-execution.md`](D1.2-execution.md), [`D1.3-provider.md`](D1.3-provider.md), [`D1.4-registry.md`](D1.4-registry.md), [`D1.5-composition.md`](D1.5-composition.md), [`D1.6-runtime.md`](D1.6-runtime.md)).  
Independent trace witnesses: [`traces/required.md`](traces/required.md) (`TR-1`–`TR-22`) and [`traces/forbidden.md`](traces/forbidden.md) (`TF-1`–`TF-23`). Coverage audit, `Forward` transitivity analysis, `S17d` deferred-collection equivalence, `AF1–AF14` closure map, and proof obligations: [`annex/D2-operations-review.md`](annex/D2-operations-review.md).

D2 defines **one unified transition system** over $\Sigma_{\mathrm{full}} = \Sigma_{\mathrm{dom}} \times \Sigma_{\mathrm{proto}}$ with **one Engine, one logical state, one authority model, one acceptance relation, and one atomic commit boundary**. Its six parts organize a single operational calculus—not independent calculi—reusing approved D1 objects, relations, and transformations without expanding canonical state or introducing a new capability catalogue.

---

## Part 1 — Common Operational Semantics, Acceptance & Transformations

### 1.0 Operational Relations (`AuthOK`, `Legal`, `Admissible`, `Step`) & Proof Obligations

Four non-circular predicates over valid states $\Sigma \in \mathrm{Valid}_{\mathrm{full}}$, requests $q$, post-states $\Sigma'$, and replies $\mathrm{reply}$ define Engine behavior:

- **Canonical Lossless Reply Domain (D1.1 $V$):**
  $$\mathrm{RefusalReason} ::= \mathrm{unauthenticated} \mid \mathrm{forbidden} \mid \mathrm{stale} \mid \mathrm{invalid} \mid \mathrm{unknown} \mid \mathrm{conflict} \mid \mathrm{in\_use} \mid \mathrm{not\_assignable}$$
  $$\mathrm{Reply} ::= \mathrm{Accepted}(\mathrm{val} : \mathrm{Option}(V)) \mid \mathrm{Refused}(\mathrm{reason} : \mathrm{RefusalReason})$$
  Unbounded natural numbers and composite identifiers (`ExecId`, `InteractionId`, `Epoch`, `DefKey`, `ScopeId`, `Result`) use **lossless canonical `String` / `List(String)` / `Record` encodings** in $V$ (never lossy binary64 `Num` for unbounded integers, preserving D1.1 §2.1 & `S9a`; e.g., `PutObject` returns `Some(Ref(o))`, `CreateRoot` returns `Some(Record{exec, interaction})`, `InvokeBinding` returns `Some(enc(i))`, `AssignWorker` returns `Some(encNat(ep))`, void operations return `none`). Only `Ref(O)` values inside `Accepted(Some(v))` replies enter $\mathrm{Roots}_{\mathcal{J}}(\mathrm{Receipts}) := \{v \mid \exists k, c,\; \mathrm{Receipts}(k) = (c, \mathrm{Accepted}(\mathrm{Some}(v)))\}$; `Refused` carries only `RefusalReason` and contributes $\varnothing$ to `Roots`.

- **Authentication & Receipt-Access Prerequisite ($\mathrm{AuthOK}(\Sigma, q)$):** Explicitly verifies caller authentication and binding to the actual acting Execution $x_{\mathrm{act}}$ and operation (§1.2).
- **Independent Fresh-Request Legality ($\mathrm{Legal}(\Sigma, q)$):** Defined explicitly for each fresh operation by its worker fencing (if applicable), D1.2/D1.5 authority, snapshot/event binding, schema/reference validity, and domain preconditions—never circularly via transition existence.
- **Independent Normative Admissibility ($\mathrm{Admissible}(\Sigma, q, \Sigma', \mathrm{reply})$) — Four Mutually Exclusive Cases:**
  1. *Unauthenticated ($\neg \mathrm{AuthOK}(\Sigma, q)$):* $\Sigma' = \Sigma \land \mathrm{reply} = \mathrm{Refused}(\mathrm{unauthenticated})$ (never reads or writes `Receipts`).
  2. *Authorized Replay ($\mathrm{AuthOK}(\Sigma, q) \land \mathrm{key}(q) \in \mathrm{dom}(\mathrm{Receipts})$):* with $(\mathrm{c}_{\mathrm{old}}, \mathrm{rep}_{\mathrm{old}}) := \mathrm{Receipts}(\mathrm{key}(q))$:
     - $\mathrm{content}(q) = \mathrm{c}_{\mathrm{old}} \implies \Sigma' = \Sigma \land \mathrm{reply} = \mathrm{rep}_{\mathrm{old}}$;
     - $\mathrm{content}(q) \ne \mathrm{c}_{\mathrm{old}} \implies \Sigma' = \Sigma \land \mathrm{reply} = \mathrm{Refused}(\mathrm{conflict})$.
  3. *Fresh & Legal ($\mathrm{AuthOK}(\Sigma, q) \land \mathrm{fresh}(q) \land \mathrm{Legal}(\Sigma, q)$):* $(\Sigma', \mathrm{reply})$ satisfies the operation's exact accepted postconditions, common `Collect_full`, `rev` witness update, frame conditions, and `Receipts` recording (if keyed).
  4. *Fresh & Illegal ($\mathrm{AuthOK}(\Sigma, q) \land \mathrm{fresh}(q) \land \neg \mathrm{Legal}(\Sigma, q)$):* $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ and $\mathrm{reply} = \mathrm{Refused}(\mathrm{reason})$ matching the first violated staged guard (§1.2); `Receipts` records $(\mathrm{content}(q), \mathrm{reply})$ iff $q$ is keyed and did **not** fail worker fencing (`stale`, `S3-b` Option A), with all other $\Sigma_{\mathrm{proto}}$ unchanged.
- **Operational Transition ($\mathrm{Step}(\Sigma, q, \Sigma', \mathrm{reply})$):** The single operational transition relation defined across Parts 1–6.

**Formal Proof Obligations (owed by Phases E / C / X — NOT yet proved):**
1. *Normative totality:* $\forall \Sigma \in \mathrm{Valid}_{\mathrm{full}}, q,\; \exists \Sigma', \mathrm{reply},\; \mathrm{Admissible}(\Sigma, q, \Sigma', \mathrm{reply})$.
2. *Operational totality:* $\forall \Sigma \in \mathrm{Valid}_{\mathrm{full}}, q,\; \exists \Sigma', \mathrm{reply},\; \mathrm{Step}(\Sigma, q, \Sigma', \mathrm{reply})$.
3. *Acceptance soundness:* $\mathrm{Valid}_{\mathrm{full}}(\Sigma) \land \mathrm{Step}(\Sigma, q, \Sigma', \mathrm{reply}) \implies \mathrm{Admissible}(\Sigma, q, \Sigma', \mathrm{reply})$.
4. *Acceptance completeness (fresh legal requests):* $\mathrm{Valid}_{\mathrm{full}}(\Sigma) \land \mathrm{AuthOK}(\Sigma, q) \land \mathrm{fresh}(q) \land \mathrm{Legal}(\Sigma, q) \implies \exists \Sigma', v,\; \mathrm{Step}(\Sigma, q, \Sigma', \mathrm{Accepted}(v))$.
5. *Refusal integrity:* $\mathrm{Step}(\Sigma, q, \Sigma', \mathrm{Refused}(r)) \implies \Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.
6. *Invariant preservation:* $\mathrm{Valid}_{\mathrm{full}}(\Sigma) \land \mathrm{Step}(\Sigma, q, \Sigma', \mathrm{reply}) \implies \mathrm{Valid}_{\mathrm{full}}(\Sigma')$.
7. *Faithful-Worker refinement:* Kept strictly distinct from kernel structural safety (`D1.0` §6, `D1.3` §1).

### 1.1 Three Disjoint Operation Classes & Common Transaction Envelope

Every operation entering Engine `Step` belongs to one of three disjoint classes (with `ProviderCommit` in Part 3 serving as the **common transaction envelope** bundling an optional Class I `ProcessEvent`, Context update, and 0..$k$ Class E Effects atomically):

| Class | Operations | Allocates Interaction (`N(x)`)? | Mutates $\Sigma_E$? |
|---|---|---|---|
| **Class E — Execution-Issued Effects** | `Call`, `CreateRoot`, `InvokeBinding`, `Forward`, `Emit`, `Resolve`, `Withdraw`, `Consume`, `Kill` | **Yes** (every accepted Effect allocates $j = (x, N(x))$ via §1.5) | Yes |
| **Class I — Internal Engine Transformations** | `ProcessEvent` (`Admit`, `ConsumeObs`, `Reflect`), `EngineDefault`, `Collect_full` | **No** | Yes (queue/phase/closure) |
| **Class M/P — Management & Runtime Protocol** | *Registry:* `Register`, `Publish`, `Deprecate`, `Retire`, `Preview`; *Authority/Scope:* `CreateScope`, `RevokeScope`, `Restrict`, `GrantAccess`, `RevokeAccess`; *Data:* `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject`; *Runtime:* `Authenticate`, `RevokeSession`, `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash` | **No** (`N` unchanged; preserves `G-reg-14`, `G-exec-5`) | Registry/Data/Runtime: **No**; `Restrict`/`Grant`/`Revoke`: $G$/$\mathcal{E}$ only; `RevokeScope`: `CancelAll ; Collect_full` |

### 1.2 Non-Circular Ingress, Caller Binding, Replay & Staged Refusal Selection (`S3`, `S3-b` Option A)

Three non-circular ingress paths define $\mathrm{AuthOK}(\Sigma, q)$ and bind the authenticated caller to the actual acting Execution $x_{\mathrm{act}}$ and operation:
1. **External keyed request** $q = (\mathrm{actor}, \mathrm{reqId}, x_{\mathrm{act}}, \mathrm{op})$: $\mathrm{AuthOK}$ requires $(\mathrm{actor}, x_{\mathrm{act}}) \in \mathrm{Sessions}$ (binding external caller `actor` to the exact live User execution $x_{\mathrm{act}}$ in `op`; $\mathrm{key}(q) = (\mathrm{actor}, \mathrm{reqId})$, $\mathrm{content}(q) = (x_{\mathrm{act}}, \mathrm{op})$).
2. **Worker-authenticated submission** $q = (w, \mathrm{reqId}?, x, ep, \mathrm{op})$: $\mathrm{AuthOK}$ requires **independent Worker identity authentication** (`G-sec-13`, $w \in \mathrm{dom}(\mathrm{Workers})$ — mere possession of $(x, w, ep)$ never authenticates $w$; if keyed, $\mathrm{key}(q) = (w, \mathrm{reqId})$, $\mathrm{content}(q) = (x, ep, \mathrm{op})$). Worker-hosted executions MUST submit Context updates, declared event consumption, and Class E Effects through `ProviderCommit` (§3.1) — never bypassing `ProviderCommit` by invoking bare `ProcessEvent` or bare Class E Effects directly.
3. **Bootstrap / Engine-internal ingress** ($\kappa_{\mathrm{boot}}$ on $\rho$, internal Class I `ProcessEvent`/`EngineDefault`, and internal Runtime events `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `RecoverCrash`): $\mathrm{AuthOK}$ holds via Engine/bootstrap trust boundary without `Sessions`.

**Staged Deterministic Validation Order (no global priority calculus):**
`(1) AuthOK` (`unauthenticated`, unrecorded) $\to$ `(2) Receipts(key)` lookup (identical replay $\Sigma' = \Sigma$ — **never** granting fresh physical dispatch authorization, `TR-20`/`TF-22`; mismatch `conflict` without overwrite, `TF-2`) $\to$ `(3) Worker fencing` $\mathrm{Assign}(x) = (w, ep)$ (`stale`, unrecorded, `TF-3`/`TF-8`) $\to$ `(4) Authority & liveness` (`forbidden` / `unknown`) $\to$ `(5) Operation-specific structural/snapshot/schema/reference/domain guards` (`stale` / `invalid` / `conflict` / `in_use` / `not_assignable`).

- **Permanent 0.0.2 Receipts (`S3-b` Option A):** `CommittedKeys := dom(Receipts)` is derived; authenticated fresh keyed requests record $(\mathrm{content}(q), \mathrm{reply})$ for both accepted commits and domain refusals (preserving $\Sigma_{\mathrm{dom}}$ and `Valid_data`, `TR-12`, `TR-17`, `TF-4`).

### 1.3 Existing D1 Authority & Reference Contracts (No New Capability Catalogue or `KnownRefs`)

- **Authority (`D1.2` §5 & `D1.5` §1):** Operations reuse strictly:
  1. *Intrinsic interaction rights* derived from $\mathcal{I}$ (`Resolve`/`Emit`/`Forward`: $i \in P_{\mathrm{in}}(x)$; `Withdraw`: $\mathrm{owner}(i) = x \land i \in E_{\mathrm{live}}(x)$; `Consume`: $\mathrm{owner}(i) = x \land i \in E_{\mathrm{ready}}(x)$);
  2. *Frozen bindings* $\mathrm{bid} \in \mathrm{dom}(F_x.B_x)$ (`D1.5` §2–§4);
  3. *Dynamic cross-execution access* $(x, y, r) \in G$ (`S19`);
  4. *Engine `Authorized(Σ, x, op)`* instantiated by D1.5 ceilings $A_x$, active scope ($x \in \mathrm{dom}(\mathcal{E}) \implies F_x.\mathrm{scope}_x \in \mathrm{Scopes}_{\mathrm{active}}$), bootstrap $\rho$, and bound Provider access contracts.
  **An authority ceiling $A_x$ is a ceiling, NOT an access grant:** possessing a capability within $A_x$ bounds what $x$ may exercise or delegate when authorized, but never automatically confers arbitrary target-specific access or delegation authority.
- **Reference Existence & Retention Validation (`ValidRetainedRefs(Σ_t, v)`):** Distinguishes existence ($o \in \mathrm{dom}(\mathrm{Objects})$), retention ($o \in \mathrm{Retained}(\Sigma)$), reference transfer (governed by D1.2 `Authorized` where restricted, conferring zero access rights), and actual resource access (`AccessObject`). Every newly retained value $v \in V$ (message, forwarded payload, observation, result payload under **any** `Outcome`, updated context $c'$, generated initial context $c_{y,0}$, resolved config $\mathrm{cfg}_y$, or `Accepted(Some(v))` reply) MUST satisfy:
  $$\mathrm{ValidRetainedRefs}(\Sigma_t, v) \;:\iff\; \mathrm{Refs}(v) \subseteq \mathrm{dom}(\mathrm{Objects}_{\Sigma_t})$$
  evaluated against pre-state $\Sigma$ (or tentative post-state $\widehat{\Sigma}$ when an operation itself allocates a fresh object, as in `PutObject`), preserving $\mathrm{Valid}_{\mathrm{data}}(\Sigma')$ (`TF-23`).

### 1.4 Minimal Strict Snapshot Validation (`S1`, `S13`, `S15`, `AF3`)

For any live execution $x \in L(\Sigma_X)$, define its observable evaluation view:
$$\mathrm{View}_{\mathrm{eval}}(\Sigma, x) \;:= \; (\mathcal{K}(x),\; P_{\mathrm{in}}(x),\; E_{\mathrm{live}}(x),\; E_{\mathrm{ready}}(x),\; N(x))$$
*(Excludes dynamic authority $A_x$, $G$, `Scopes_active`, and full queue $Q(x)$; `E_live(x)` exposes `Open(l, obs)` and `Pending(r, obs)` identically as `(i, obs)`.)*

- **Unified `rev` update law across all committed transitions:** For every surviving $x \in L(\Sigma_X) \cap L(\Sigma'_X)$, $\mathrm{rev}'(x) := \mathrm{rev}(x) + 1$ iff **any** of: (a) $\mathrm{View}_{\mathrm{eval}}(\Sigma', x) \ne \mathrm{View}_{\mathrm{eval}}(\Sigma, x)$, (b) any event was removed/consumed from $Q(x)$, or (c) $\mathrm{refOf}(x, n)$ changed on an existing queued $\mathrm{MsgEv}(n, \cdot, \cdot) \in Q(x) \cap Q'(x)$; otherwise $\mathrm{rev}'(x) := \mathrm{rev}(x)$.
  - Preserves `S1` (authority-only `Restrict`/`GrantAccess`/`RevokeAccess` leaves `rev(x)` unchanged, `TR-3`).
  - Preserves `S13` (unobserved `Open → Pending` `Resolve` leaves `E_live(x)` and `rev(x)` unchanged, `TR-6` Case B).
  - Fixes `AF3` (every `Event(e)` consumption removes $e$ from $Q(x)$ and advances `rev(x)`, `TF-10`).
- **Strict snapshot validation at `ProviderCommit` (no stale-revision fallback):**
  1. Require strict **`snapRev = rev(x)`** (refused `stale` otherwise);
  2. Require exact evaluation-input binding: for `mode = Step`, $\mathrm{View}_{\mathrm{eval}}(\Sigma, x)$ matches the snapshot's evaluation input; for `mode = Event(e)`, additionally require $e \in Q(x)$, $\mathrm{Selectable}(Q(x), e)$, and matching $\mathrm{evRef}(\Sigma, x, e)$ (with Worker evaluation of `Handler(e)` operating on the **virtual post-`ProcessEvent(Σ, x, e)` view** per D1.3 §1). A worker-supplied revision number alone is never trusted as proof of evaluation input; current authority is always validated separately (`TF-11`).

### 1.5 Common Interaction Realization, Unified Event Processing & `Collect_full`

**Three Total Interaction Realization Constructors (for Class E accepted Effects by $x \in L$ — zero new `Phase` constructors):**
1. **`RealizeOpen(x, dest, body, childSpec)`:** Fresh $j := (x, N(x))$, $N'(x) := N(x) + 1$, fresh $n := \mathrm{evN}$, $\mathrm{evN}' := \mathrm{evN} + 1$.
   - `Existing(y)` ($y \in L$): $\mathcal{I}'(j) := \mathrm{Open}(\mathrm{Queued}(y, n), \mathrm{none})$, $Q'(y) := Q(y) \mathbin{+\!+} [\mathrm{MsgEv}(n, x, \mathrm{Some}(body))]$.
   - `Fresh` (`childSpec = ((p_y, s_y, c_{y,0}), (F_y, A_y))`): $y := \mathrm{child}(j)$ ($y \notin \mathrm{Born}$), $N'(y) := 0$, $\mathcal{I}'(j) := \mathrm{Open}(\mathrm{Queued}(y, n), \mathrm{none})$, $Q'(y) := [\mathrm{MsgEv}(n, x, \mathrm{Some}(body))]$, $\mathcal{K}'(y) := (p_y, s_y, c_{y,0})$, $\mathcal{E}'(y) := (F_y, A_y)$, $\mathrm{NextEpoch}'(y) := 0$, $\mathrm{rev}'(y) := 0$.
2. **`RealizeImmediateResult(x, r)` (for non-elidable immediate results):** Fresh $j := (x, N(x))$, $N'(x) := N(x) + 1$, sets $\mathcal{I}'(j) := \mathrm{Pending}(r, \mathrm{none})$ directly (no `Open` phase), appends $\mathrm{CompEv}(x, j)$ to $Q'(x)$, and records $r$ in ghost settlement history (`TR-19`, `TF-19`).
3. **`RealizeImmediateElided(x)` (ONLY for approved result-free immediate successes with identical observability):** Fresh $j := (x, N(x))$, $N'(x) := N(x) + 1$, sets $\mathcal{I}'(j) := \mathrm{Finished}$ directly, and records $(\mathrm{Ok}, \mathrm{none})$ in ghost settlement history.

**Unified Event Processing (`ProcessEvent(Σ, x, e)` — Class I, zero interaction allocation):**
- **`Selectable(Q(x), e)`:** $e \in Q(x)$, AND: for $e = \mathrm{ObsEv}(n, s, i, b)$, no earlier $\mathrm{ObsEv}(\cdot, \cdot, i, \cdot)$ precedes $e$ in $Q(x)$; for $e = \mathrm{CompEv}(s, i)$, **no** $\mathrm{ObsEv}(\cdot, \cdot, i, \cdot)$ for the same $i$ precedes $e$ in $Q(x)$ (`TF-20`).
- **`ProcessEvent(Σ, x, e)`:** Requires $x \in L \land \mathrm{Selectable}(Q(x), e)$. Sets $Q'(x) := \mathrm{removeOne}(Q(x), e)$ **once**:
  - `MsgEv(n, s, b)` (*Admit*): if $\mathrm{refOf}(x, n) = \mathrm{Some}(i)$, sets $\mathcal{I}'(i) := \mathrm{Open}(\mathrm{Held}(x), \mathrm{obs})$; else $\mathcal{I}$ unchanged (`KeepMsg`).
  - `ObsEv(n, s, i, b)` (*ConsumeObs*): $\mathcal{I}$ unchanged.
  - `CompEv(s, i)` (*Reflect*): transitions $\mathcal{I}(i) = \mathrm{Pending}(r, \mathrm{obs})$ to $\mathcal{I}'(i) := \mathrm{Ready}(r)$.
  *(Reused identically for internal Engine steps, virtual Handler evaluation, `ProviderCommit(Event(e))`, and `EngineDefault` — zero duplicate consumption, `TR-5`, `TF-13`.)*

**Settlement, Deterministic `CancelAll`, `Collect_full`, and Multi-Effect `S17d` Closure:**
- **`Settle(i, r)`:** From $\mathcal{I}(i) = \mathrm{Open}(l, \mathrm{obs})$ with $o := \mathrm{owner}(i)$, $h := \mathrm{holder}(l)$: removes $i$ from `Delivery`; records $r$ in ghost history; if $o \in L$, sets $\mathcal{I}'(i) := \mathrm{Pending}(r, \mathrm{obs})$ and $Q'(o) := Q(o) \mathbin{+\!+} [\mathrm{CompEv}(h, i)]$; else sets $\mathcal{I}'(i) := \mathrm{Finished}$. `Cancel(i) := Settle(i, (Cancelled, none))`.
- **Deterministic `CancelAll(S)`:** Executes `Cancel(i)` over all $i \in S$ in ascending canonical lexicographic order $\le_I$ on $I = X \times \mathbb{N}$ (`TR-22`).
- **`Collect_full(Σ̂)` (1-step idempotent closure):** Let $L^* := \mathrm{Reach}_{\to_{\widehat{\mathcal{I}}}}(\rho)$ and $D^* := \mathrm{dom}(\widehat{N}) \setminus L^*$:
  - For every $i$ with $\mathrm{owner}(i) \in D^*$: $\mathcal{I}'(i) := \mathrm{Finished}$ (**ghost history:** records `(Cancelled, none)` iff $\widehat{\mathcal{I}}(i) = \mathrm{Open}(\cdot, \cdot)$, and **preserves** any already-settled outcome $r$ otherwise, `TR-22`);
  - Restricts $Q, G, \mathcal{K}, \mathcal{E}, \mathrm{Sessions}, \mathrm{Assign}, \mathrm{NextEpoch}, \mathrm{rev}$ to $L^*$;
  - Prunes $\mathrm{Delivery}' := \{(i \mapsto d) \in \widehat{\mathrm{Delivery}} \mid \mathcal{I}'(i) = \mathrm{Open}(\cdot, \cdot)\}$.
- **Multi-effect batch closure (`S17d`):** Batch $\vec{e} = [e_1, \dots, e_k]$ runs sequentially as $\Sigma_0 \xrightarrow{e_1; \mathrm{Collect}_{\mathrm{full}}} \Sigma_1 \cdots \xrightarrow{e_k; \mathrm{Collect}_{\mathrm{full}}} \Sigma_k$; if issuer $x \notin L(\Sigma_m)$ for $m < k$, $e_{m+1}$ fails legality and the **entire batch is refused atomically** ($\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$, `TF-14`). `rev` advances at most once per surviving execution across the net committed transaction.

**Common Frame Agreement:** Every accepted operation modifies **only** its stated Postconditions, common `Collect_full` (where invoked), §1.4 `rev` witness updates, and §1.2 `Receipts` recording (if keyed); all other components of $\Sigma_{\mathrm{full}}$ remain identical.

---

## Part 2 — Execution & Interaction Operations *(Class E Effects)*

*(For worker-hosted executions $x \in \mathrm{dom}(\mathcal{E})$, Class E Effects are submitted inside `ProviderCommit` §3.1; for external callers on User execution $u$ or bootstrap $\rho$, they enter via §1.2.)*

### 2.1 `Call(x, Existing(y), v)` *(Class E, Deterministic)*
- **Legality & Authority:** $x \in L$; $y \in \mathrm{dom}(\mathcal{E})$ (implies $y \in L \setminus \{\rho\}$); ($x = \rho \lor (x, y, \mathrm{call}) \in G$); active scope on $x$; $v \models \mathrm{in}(y)$; $\mathrm{ValidRetainedRefs}(\Sigma, v)$ and reference-transfer authorization per D1.2 `Authorized`.
- **Postconditions:** `RealizeOpen(x, Existing(y), v, ⊥)` $\to i$; `Collect_full`; reply `Accepted(Some(enc(i)))`.
- **Refusals:** Unauthorized or $y \notin L$ without grant (`forbidden`, preventing dead-target leaks `S12`/`AF1`); $y \notin L$ for $\rho$ (`unknown`); schema/ref error (`invalid`).
- **Traces:** `TR-1`, `TF-9`, `TF-23`.

### 2.2 `Forward(x, i, dest, b')` *(Class E — `Existing` Deterministic; `Fresh` Relational on Multi-Target `Link`)*
- **Common Legality:** $x \in \mathrm{dom}(\mathcal{E})$ (zero bypass via $\rho$!); $i \in P_{\mathrm{in}}(x)$ ($\mathcal{I}(i) = \mathrm{Open}(\mathrm{Held}(x), \mathrm{obs})$); **`i ∉ dom(Delivery)`** (`conflict` if `Dispatched` or `Uncertain`, `TF-5`); active scope on $x$; if $b' = \mathrm{Some}(v)$, $\mathrm{ValidRetainedRefs}(\Sigma, v)$ and transfer authorization.
- **Case A — `dest = Existing(y)`:**
  - *Additional Legality & Authority:* $y \in \mathrm{dom}(\mathcal{E})$ (never $\rho$); $(x, y, \mathrm{call}) \in G$; $b'$ satisfies $\mathrm{in}(y)$ (`None` permitted iff $\mathrm{Null} \models \mathrm{in}(y)$); **local output subtyping:** $\mathrm{out}(y) \le_{\mathrm{check}} \mathrm{out}(x)$ (end-to-end requester compatibility derived by transitivity of $\sqsubseteq$, `TF-5`).
  - *Postconditions:* `RealizeImmediateElided(x)` $\to j$; fresh $n' := \mathrm{evN}$, $\mathrm{evN}' := \mathrm{evN} + 1$; set $\mathcal{I}'(i) := \mathrm{Open}(\mathrm{Queued}(y, n'), \mathrm{obs})$ (preserving $i, \mathrm{owner}(i), \mathrm{obs}$); append $\mathrm{MsgEv}(n', x, b')$ to $Q'(y)$ (immediate sender $x$; zero forwarding history); `Collect_full`; reply `Accepted(none)`.
- **Case B — `dest = Fresh(bid, c_ov, λ_ov, A_req)`:**
  - *Additional Legality & Authority:* $\mathrm{bid} \in \mathrm{dom}(F_x.B_x)$ with $b := F_x.B_x(\mathrm{bid})$, $k_y := b.\mathrm{target}$ (survives `Deprecated`); $b'$ satisfies $H(k_y).\mathrm{iface}.\mathrm{call}.\mathrm{in}$; **local output subtyping:** $H(k_y).\mathrm{iface}.\mathrm{call}.\mathrm{out} \le_{\mathrm{check}} \mathrm{out}(x)$ (`TR-7`, `TF-5`); `BuildEnv` succeeds against current $A_x$ yielding `((p_y, s_y, c_{y,0}), (F_y, A_y))` with `ValidRetainedRefs(Σ, cfg_y)` and `ValidRetainedRefs(Σ, c_{y,0})`.
  - *Postconditions:* `RealizeImmediateElided(x)` $\to j$ (**creation provenance** $j = (x, N(x))$, $y := \mathrm{child}(j) \notin \mathrm{Born}$); fresh $n' := \mathrm{evN}$, $\mathrm{evN}' := \mathrm{evN} + 1$; initialize $N'(y) := 0$, $\mathcal{K}'(y) := (p_y, s_y, c_{y,0})$, $\mathcal{E}'(y) := (F_y, A_y)$, $\mathrm{NextEpoch}'(y) := 0$, $\mathrm{rev}'(y) := 0$, $Q'(y) := [\mathrm{MsgEv}(n', x, b')]$; transfer **original obligation $i$** to $\mathcal{I}'(i) := \mathrm{Open}(\mathrm{Queued}(y, n'), \mathrm{obs})$ (`owner(i) → y` keeps $y \in L^*$ even if tail-call `Collect_full` collects $x$); `Collect_full`; reply `Accepted(Some(enc(y)))`.
- **Refusals:** `i ∈ dom(Delivery)` (`conflict`); `i ∉ P_in(x)` or unauthorized (`forbidden`); incompatible output contract / schema / ref / `BuildEnv` failure (`invalid`).
- **Traces:** `TR-7`, `TF-5`, `TF-23`.

### 2.3 `Emit(x, i, v)` *(Class E, Deterministic)*
- **Legality & Authority:** $x \in L$; $i \in P_{\mathrm{in}}(x)$; $\mathrm{ValidRetainedRefs}(\Sigma, v)$ and transfer authorization.
- **Postconditions:** `RealizeImmediateElided(x)` $\to j$; $\mathcal{I}'(i) := \mathrm{Open}(\mathrm{Held}(x), \mathrm{Some}(v))$; fresh $n := \mathrm{evN}$, $\mathrm{evN}' := \mathrm{evN} + 1$; append $\mathrm{ObsEv}(n, x, i, \mathrm{Some}(v))$ to $Q'(\mathrm{owner}(i))$; reply `Accepted(none)`.
- **Traces:** `TR-2`, `TF-23`.

### 2.4 `Resolve(x, i, r)` *(Class E, Deterministic — Complete `Result` Validation)*
- **Legality & Authority:** $x \in L$; $i \in P_{\mathrm{in}}(x)$; validate complete `Result = (out, valOpt)`:
  1. If `out = Ok` and `valOpt = Some(v)`: ($x \in \mathrm{dom}(\mathcal{E}) \implies v \models \mathrm{out}(x)$);
  2. If `out = Ok` and `valOpt = None`: ($x \in \mathrm{dom}(\mathcal{E}) \implies \mathrm{Null} \models \mathrm{out}(x)$);
  3. Under **every** `Outcome` (`Ok`, `Failed`, `Cancelled`, `Rejected`), if `valOpt = Some(v)`: $\mathrm{ValidRetainedRefs}(\Sigma, v)$ and transfer authorization (`TF-23`).
  *(Authorized settlement remains permitted even after `Restrict` drops $A_x.\mathrm{caps}$ below `requires(x)`, `S7` Option A.)*
- **Postconditions:** `RealizeImmediateElided(x)` $\to j$; `Settle(i, r)` (removes $i$ from `Delivery` whether previously `Dispatched`, `Uncertain`, or absent); `Collect_full`; reply `Accepted(none)`.
- **Traces:** `TR-1`, `TR-2`, `TR-4`, `TR-9`, `TF-23`.

### 2.5 `Withdraw(x, i)` *(Class E, Deterministic — `S13`, `AF2`)*
- **Legality & Authority:** $x \in L$; $\mathrm{owner}(i) = x$; $i \in E_{\mathrm{live}}(x)$ ($\mathcal{I}(i) \in \{\mathrm{Open}(\cdot, \cdot), \mathrm{Pending}(\cdot, \cdot)\}$).
- **Postconditions:** Always execute `RealizeImmediateElided(x)` $\to j$:
  - *If $\mathcal{I}(i) = \mathrm{Open}(l, \mathrm{obs})$:* `Cancel(i)` (sets `Pending((Cancelled, none), obs)`, appends `CompEv(holder(l), i)` to $Q(x)$, removes $i$ from `Delivery`, preserving any queued `MsgEv` in $Q(\mathrm{holder}(l))$ per `KeepMsg`) + `Collect_full`.
  - *If $\mathcal{I}(i) = \mathrm{Pending}(r, \mathrm{obs})$:* leave $\mathcal{I}(i) = \mathrm{Pending}(r, \mathrm{obs})$, its `CompEv` in $Q(x)$, and `Delivery` **unchanged** (`TR-6`, `TF-16`).
  Reply `Accepted(none)`.
- **Traces:** `TR-6`, `TR-7`, `TF-16`.

### 2.6 `Consume(x, i)` *(Class E, Deterministic)*
- **Legality & Authority:** $x \in L$; $\mathrm{owner}(i) = x$; $\mathcal{I}(i) = \mathrm{Ready}(r)$.
- **Postconditions:** `RealizeImmediateElided(x)` $\to j$; $\mathcal{I}'(i) := \mathrm{Finished}$; reply `Accepted(Some(enc(r)))`.
- **Traces:** `TR-1`, `TR-2`.

### 2.7 `Kill(x, Existing(y))` *(Class E, Deterministic — `S12`, `AF1`)*
- **Legality & Authority:** $x \in L$; $y \in L \setminus \{\rho\}$; ($x = \rho \lor (x, y, \mathrm{kill}) \in G \lor \mathrm{Authorized}(\Sigma, x, \mathrm{Kill}(y))$). (`Kill` NEVER accepts `Fresh` and NEVER creates executions.)
- **Postconditions:** `RealizeImmediateElided(x)` $\to j$; deterministic `CancelAll(R(y))` ($\le_I$-ordered); `Collect_full`; reply `Accepted(none)`.
- **Refusals:** $y = \rho$ or unauthorized (`forbidden` — dead targets hold no live grants in $G$, closing cross-principal existence oracles `AF1`); $y \notin L$ when authorized (`unknown`).
- **Traces:** `TR-8`, `TR-22`, `TF-9`.

---

## Part 3 — Common Provider Transaction Envelope & Default Event Processing

Context $\mathcal{K}(x)$ is an Engine-owned resource for **all** Providers (`Agent`, `Effect`, `Auth`, `Bootstrap`).

### 3.1 `ProviderCommit(w, reqId?, x, ep, snapRev, mode, c', e⃗)` *(Common Transaction Envelope)*
- **Ingress & Fencing:** Authenticated Worker $w \in \mathrm{dom}(\mathrm{Workers})$ with $\mathrm{Assign}(x) = (w, ep)$ (or Engine-internal for Bootstrap $\rho$), obeying §1.2.
- **Parameters:** `mode ::= Step | Event(e)`, proposed context $c' \in C_{p_x}$, Class E Effect batch $\vec{e} \in \mathrm{Effect}^*$. *(For `Agent`, `Transition_s = None` [Rest] and `Handler_s = None` [Defer] submit no commit; Worker `Handler(e)` evaluation uses the virtual post-`ProcessEvent(Σ, x, e)` view.)*
- **Legality & Structural Validation:**
  1. $x \in L(\Sigma_X)$ with $\mathcal{K}(x) = (p_x, s_x, c_x)$;
  2. **Strict snapshot & event validation (§1.4):** $\mathrm{snapRev} = \mathrm{rev}(x)$, evaluation input matches current $\mathrm{View}_{\mathrm{eval}}(\Sigma, x)$, and for `mode = Event(e)`: $e \in Q(x) \land \mathrm{Selectable}(Q(x), e) \land \mathrm{evRef}$ matches;
  3. **Context typing & references:** $c' \in C_{p_x}$ and $\mathrm{ValidRetainedRefs}(\Sigma, c')$ (`TF-23`);
  4. **Provider structural constraints (`S16`):**
     - `p_x = Agent`: `mode = Step` requires $(c_x.S, c'.S) \in G_A(s_x)$; `mode = Event(e)` requires $(c_x.S, c'.S) \in R_h(s_x)$ and $e \in \mathrm{Declared}_{s_x}$ (`TF-12`).
     - `p_x ∈ {Effect, Auth, Bootstrap}`: satisfies structural context constraints declared by $s_x \in S_{p_x}$ (supporting atomic Effect Provider Context updates alongside `Emit`/`Resolve`, `TR-21`).
  5. **Event & batch legality (`S17d`):** Let $\Sigma_{\mathrm{ev}} := \mathrm{ProcessEvent}(\Sigma, x, e)$ if `mode = Event(e)` (**once**, §1.5) else $\Sigma$; let $\Sigma_0 := \Sigma_{\mathrm{ev}}[\mathcal{K}(x) \mapsto (p_x, s_x, c')]$; every Effect $e_m \in \vec{e}$ MUST be sequentially `Legal` under per-boundary `Collect_full` validating **current** authority (`TF-11`, `TF-14`).
- **Postconditions:** Atomically commit final post-batch state $\Sigma_k$, apply §1.4 `rev` update, record receipt if keyed, reply `Accepted(none)`.
- **Traces:** `TR-1`–`TR-6`, `TR-9`, `TR-21`, `TF-8`, `TF-10`–`TF-12`, `TF-14`, `TF-20`, `TF-23`.

### 3.2 `EngineDefault(x, e)` *(Class I — `S8a`)*
- **Legality:** $x \in L(\Sigma_X)$ with $\mathcal{K}(x) = (p_x, s_x, c_x)$, $\mathrm{Selectable}(Q(x), e)$, and $e \notin \mathrm{Declared}_{s_x}$.
- **Postconditions:** Let $\mathrm{held}? := (e = \mathrm{MsgEv}(n, \cdot, \cdot) \land \mathrm{refOf}(x, n) = \mathrm{Some}(i))$. Execute `ProcessEvent(Σ, x, e)` **once** (§1.5); if $\mathrm{held}?$ holds, additionally execute `Settle(i, (Rejected, none))` + `Collect_full`; apply §1.4 `rev` update; reply `Accepted(none)`.
- **Frame Delta:** $\mathcal{K}(x)$ unchanged; zero interaction allocated; zero implicit forwarding.
- **Traces:** `TR-5`, `TF-13`, `TF-20`.

### 3.3 Provider Recovery, Auth & Bootstrap Composition
- **Effect Provider execution & recovery (`S5`):** Normal external execution MUST commit `BeginExternalDispatch` (§6.4) before physical execution in $\Omega$ becomes possible. Authorized recovery computation for an `Uncertain` interaction $i$ runs on an ordinary assigned worker `(w', ep')` under the Provider's recovery contract (without calling `BeginExternalDispatch`, leaving `Delivery(i) = Uncertain`) and submits the verified outcome via `ProviderCommit` containing `Resolve(i, r)` (`TR-9`). Administrative termination uses `Kill` or `RevokeScope` (never fabricating `Ok(v)`, `TF-7`).
- **Auth & Bootstrap:** Root $\rho$ ($\kappa_{\mathrm{boot}}$) spawns system executions (Auth and User-proxy executions) via `CreateRoot`; an authenticated Auth execution verifies external credentials in $\Omega$ (`CONTRACT`) and invokes `Authenticate(x, actor, u)` (§6.1) strictly targeting a valid User-proxy execution (`p_u = Auth`, D1.3 §3).

---

## Part 4 — Registry & Composition Operations

### 4.1 `Register(x, k, iface, (p, rawSpec))` *(Class M/P, Deterministic — Leaves $\Sigma_E$ Unchanged)*
- **Legality & Authority:** $\mathrm{Authorized}(\Sigma, x, \mathrm{Register}(k, \mathrm{iface}, (p, \mathrm{rawSpec})))$; `Register_p(rawSpec)` yields $s \in S_p$; $d := (\mathrm{iface}, (p, s))$ is a well-formed `Definition` ($\mathrm{Consistent}_p$, zero runtime `Ref(O)` in `defaults` and $s$, `TF-15`); AND either $k \notin \mathrm{dom}(H)$ or ($k \in \mathrm{dom}(H) \land \mathrm{Status}(k) \ne \mathrm{Retired} \land H(k) =_{\mathrm{Def}} d$).
- **Postconditions:** If $k \notin \mathrm{dom}(H)$: $H'(k) := d$, $\mathrm{Status}'(k) := \mathrm{Registered}$; if identical non-retired: $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ (idempotent, status unchanged). Reply `Accepted(Some(enc(k)))`.
- **Refusals:** Unauthorized (`forbidden`); malformed/`Ref(O)` (`invalid`); mismatched content or `Retired` key (`conflict`).
- **Traces:** `TR-13`, `TF-15`.

### 4.2 `Publish(x, k)`, `Deprecate(x, k)`, `Retire(x, k)` *(Class M/P, Deterministic — Leaves $\Sigma_E$ Unchanged)*
- **Authority:** $\mathrm{Authorized}(\Sigma, x, \mathrm{op}(k))$ (per D1.2 §5 & Registry contract).
- **Legality & Postconditions (strictly monotonic):**
  - `Publish(x, k)`: Legal iff $k \in \mathrm{dom}(H) \land \mathrm{Status}(k) = \mathrm{Registered}$ → $\mathrm{Status}'(k) := \mathrm{Published}$ (`unknown` if missing; `conflict` otherwise).
  - `Deprecate(x, k)`: Legal iff $k \in \mathrm{dom}(H) \land \mathrm{Status}(k) = \mathrm{Published}$ → $\mathrm{Status}'(k) := \mathrm{Deprecated}$ (`unknown` if missing; `conflict` otherwise).
  - `Retire(x, k)`: Legal iff $k \in \mathrm{dom}(H) \land \mathrm{Status}(k) \in \{\mathrm{Registered}, \mathrm{Deprecated}\} \land \neg \mathrm{InUse}(k)$ → $\mathrm{Status}'(k) := \mathrm{Retired}$ (`in_use` if $\mathrm{InUse}(k)$; `conflict` if `Published`/`Retired`; `unknown` if missing).
  Reply `Accepted(none)`.
- **Traces:** `TR-13`, `TR-14`, `TF-15`.

### 4.3 `Preview(x, req)` *(Class M/P, Pure Read-Only)*
- **Legality & Authority:** $\mathrm{Authorized}(\Sigma, x, \mathrm{Preview}(\mathrm{req}))$; evaluates `BuildEnv` purely (`S18a/b`) returning `Accepted(Some(enc(previewEnv)))` or `Refused(reason)` with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.
- **Traces:** `TR-13`.

### 4.4 `CreateRoot(x, k_y, c_prof, c_ov, λ, scope, A_req, v_init)` *(Class E, Relational on Multi-Target `Link`)*
- **Legality & Authority:** $x \in L$; $\mathrm{Authorized}(\Sigma, x, \mathrm{CreateRoot}(k_y, \mathrm{scope}, A_{\mathrm{req}}))$; $\mathrm{scope} \in \mathrm{Scopes}_{\mathrm{active}}$; $k_y \in \mathrm{Catalogue}(\mathcal{R})$ (`Published`); `BuildEnv` succeeds against $\mathrm{Catalogue}(\mathcal{R})$ and current parent ceiling $A_{\mathrm{parent}}$ (producing `((p_y, s_y, c_{y,0}), (F_y, A_y))` with `ValidRetainedRefs(Σ, cfg_y)` and `ValidRetainedRefs(Σ, c_{y,0})`); $v_{\mathrm{init}} \models H(k_y).\mathrm{iface}.\mathrm{call}.\mathrm{in}$ and `ValidRetainedRefs(Σ, v_init)`.
- **Postconditions:** `RealizeOpen(x, Fresh, v_init, ((p_y, s_y, c_{y,0}), (F_y, A_y)))` $\to i$ ($y = \mathrm{child}(i)$); reply `Accepted(Some(Record{exec: enc(y), interaction: enc(i)}))`.
- **Refusals:** Any auth/scope/`BuildEnv`/schema/ref failure is refused atomically with zero partial state (`G-link-14`).
- **Traces:** `TR-1`, `TR-13`, `TR-14`, `TF-15`, `TF-23`.

### 4.5 `InvokeBinding(x, bid, v, c_ov, λ_ov, A_req)` *(Class E, Relational on Multi-Target `Link`)*
- **Distinction — Unauthorized / Structurally Invalid Invocation (Refused, $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$):** Refused if $x \notin \mathrm{dom}(\mathcal{E})$, $F_x.\mathrm{scope}_x \notin \mathrm{Scopes}_{\mathrm{active}}$, $\mathrm{bid} \notin \mathrm{dom}(F_x.B_x)$ (`unknown`, `G-link-12`), caller lacks binding invocation authority (`forbidden`), $v \not\models H(k_y).\mathrm{iface}.\mathrm{call}.\mathrm{in}$, or $\neg \mathrm{ValidRetainedRefs}(\Sigma, v)$ (`invalid`).
- **Authorized Invocation Outcomes** (with $b := F_x.B_x(\mathrm{bid})$, $k_y := b.\mathrm{target}$ — **succeeds even if $\mathrm{Status}(k_y) = \mathrm{Deprecated}$** — evaluating `BuildEnv` against current $A_x$ and $A_y := A_x \wedge A_{\mathrm{scope}} \wedge b.\mathrm{capLimit} \wedge A_{\mathrm{req}}$, requiring `Published` targets in $F_x.\mathrm{childCandidates}_x \cap \mathrm{Catalogue}(\mathcal{R})$ for *new* child bindings and `ValidRetainedRefs(Σ, cfg_y)`/`c_{y,0}`):
  - *Creation succeeds:* `RealizeOpen(x, Fresh, v, ((p_y, s_y, c_{y,0}), (F_y, A_y)))` $\to i$ ($y = \mathrm{child}(i)$); reply `Accepted(Some(enc(i)))`.
  - *Authorized dynamic creation failure (`G-exec-15`, `G-sched-3`):* When attenuated ceiling $A_y$ drops below $\mathrm{requires}(k_y)$ or dynamic child `BuildEnv` fails: **`RealizeImmediateResult(x, (Failed, Some(err)))`** $\to i$ (directly initializes `Pending((Failed, Some(err)), none)` + `CompEv(x, i)`, **no `Open` phase**, **no child born**, `TR-19`, `TF-19`); reply `Accepted(Some(enc(i)))`.
- **Traces:** `TR-1`, `TR-14`, `TR-19`, `TF-11`, `TF-15`, `TF-19`, `TF-23`.

---

## Part 5 — Authority & Data Operations *(Class M/P — Zero Interaction Allocation)*

### 5.1 `CreateScope(x, s)` & `RevokeScope(x, s)` *(Deterministic — D1.5 §1.2)*
- **`CreateScope(x, s)`:** Legal iff $\mathrm{Authorized}(\Sigma, x, \mathrm{CreateScope}(s))$ and $s \notin \mathrm{Scopes}_{\mathrm{active}}$ (`conflict` if active) → $\mathrm{Scopes}'_{\mathrm{active}} := \mathrm{Scopes}_{\mathrm{active}} \cup \{s\}$; reply `Accepted(Some(enc(s)))`.
- **`RevokeScope(x, s)`:** Legal iff $\mathrm{Authorized}(\Sigma, x, \mathrm{RevokeScope}(s))$ and $s \in \mathrm{Scopes}_{\mathrm{active}}$ (`unknown` if inactive) → $\mathrm{Scopes}'_{\mathrm{active}} := \mathrm{Scopes}_{\mathrm{active}} \setminus \{s\}$, deterministic `CancelAll` ($\le_I$-ordered) over $\bigcup_{F_y.\mathrm{scope}_y = s} R(y)$, `Collect_full`; reply `Accepted(none)`.
- **Traces:** `TR-8`, `TR-22`.

### 5.2 `Restrict(x, y, A_lim)` *(Deterministic — `S7` Option A, `S1`)*
- **Legality & Authority:** $y \in \mathrm{dom}(\mathcal{E})$; ($x = \rho \lor (x, y, \mathrm{restrict}) \in G \lor \mathrm{Authorized}(\Sigma, x, \mathrm{Restrict}(y, A_{\mathrm{lim}}))$). Permitted even when $(A_y \wedge A_{\mathrm{lim}}).\mathrm{caps} \nsupseteq \mathrm{requires}(y)$.
- **Postconditions:** $\mathcal{E}'(y) := (F_y,\; A_y \wedge A_{\mathrm{lim}})$; prune any $(y, z, r) \in G$ no longer permitted within $A'_y$; reply `Accepted(none)`.
- **Frame Delta:** $\Sigma_X$ (except pruned $G$), $\mathcal{K}$, $F_y$, `Assign`, `Delivery`, and **`rev(y)` unchanged** (`S1`).
- **Traces:** `TR-3`, `TR-4`, `TF-10`, `TF-11`, `TF-21`.

### 5.3 `GrantAccess(x_gr, x_rec, y, r)` & `RevokeAccess(x_rev, x_rec, y, r)` *(Deterministic — `S19`)*
- **`GrantAccess`:** Legal iff $x_{\mathrm{gr}}, x_{\mathrm{rec}}, y \in L$; $r$ is not an intrinsic interaction-derived right (`resolve`/`emit`/`forward`/`withdraw`/`consume`); $x_{\mathrm{gr}}$ holds explicit delegation authority $\mathrm{Authorized}(\Sigma, x_{\mathrm{gr}}, \mathrm{GrantAccess}(x_{\mathrm{rec}}, y, r))$ (non-amplifying: bounded by $x_{\mathrm{gr}}$'s own authority/grants — mere ceiling possession is insufficient); $r$ lies within recipient $x_{\mathrm{rec}}$'s current ceiling $A_{x_{\mathrm{rec}}}$ and active scope; target $y$'s access contract permits $r$ → $G' := G \cup \{(x_{\mathrm{rec}}, y, r)\}$; reply `Accepted(none)`.
- **`RevokeAccess`:** Legal iff $(x_{\mathrm{rec}}, y, r) \in G$ and ($x_{\mathrm{rev}} = \rho \lor x_{\mathrm{rev}} = x_{\mathrm{rec}} \lor x_{\mathrm{rev}} = y \lor \mathrm{Authorized}(\Sigma, x_{\mathrm{rev}}, \mathrm{RevokeAccess}(x_{\mathrm{rec}}, y, r))$) → $G' := G \setminus \{(x_{\mathrm{rec}}, y, r)\}$; reply `Accepted(none)`.
- **Traces:** `TR-8`, `TR-15`.

### 5.4 `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject` *(Deterministic — Leaves $\Sigma_E$ Unchanged)*
- **`PutObject(x, o, meta)`:** Legal iff $\mathrm{Authorized}(\Sigma, x, \mathrm{PutObject}(o, \mathrm{meta})) \land o \notin \mathrm{Allocated}_O$ (`conflict` if $o \in \mathrm{Allocated}_O$, preventing GC'd ID reuse) → $\mathrm{Objects}'(o) := \mathrm{meta}$, $\mathrm{Allocated}'_O := \mathrm{Allocated}_O \cup \{o\}$; reply `Accepted(Some(Ref(o)))` (validated against tentative post-state $\widehat{\Sigma}$ where $o \in \mathrm{dom}(\mathrm{Objects}')$!).
- **`PinObject(x, o)` / `UnpinObject(x, o)`:** Legal iff $\mathrm{Authorized}(\Sigma, x, \mathrm{Pin}/\mathrm{Unpin}(o)) \land o \in \mathrm{dom}(\mathrm{Objects})$ → $\mathrm{Pins}' := \mathrm{Pins} \cup \{o\}$ (resp. $\mathrm{Pins} \setminus \{o\}$, idempotent); reply `Accepted(none)`.
- **`GCObject(x, o)`:** Legal iff $\mathrm{Authorized}(\Sigma, x, \mathrm{GCObject}(o)) \land o \in \mathrm{dom}(\mathrm{Objects}) \land o \notin \mathrm{Retained}(\Sigma)$ (`in_use` if retained; any `Ref(o)` in an `Accepted(Some(v))` reply in 0.0.2 permanent `Receipts` stays permanently in `Roots_J ⊆ Retained(Σ)`) → $\mathrm{Objects}' := \mathrm{Objects} \setminus \{o\}$ (preserving $o \in \mathrm{Allocated}_O$); reply `Accepted(none)`.
- **`AccessObject(x, o, mode)`:** Legal iff $x \in L \land o \in \mathrm{dom}(\mathrm{Objects}) \land \mathrm{Authorized}(\Sigma, x, \mathrm{AccessObj}(o, \mathrm{mode}))$ (possession of `Ref(o)` alone is insufficient, `TF-18`) → authorizes issuance-time physical access handle in $\Omega$ (`CONTRACT`, D1.6 Part III); $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$; reply `Accepted(none)`.
- **Traces:** `TR-16`, `TR-17`, `TF-4`, `TF-17`, `TF-18`.

---

## Part 6 — Runtime & Recovery Operations *(Class M/P — $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ Identically)*

### 6.1 `Authenticate(x, actor, u)` & `RevokeSession(caller, actor, u)` *(Deterministic)*
- **`Authenticate(x, actor, u)`:** Legal iff $\mathrm{Authorized}(\Sigma, x, \mathrm{Authenticate}(\mathrm{actor}, u))$ (Auth Provider execution or $\rho$) AND $u \in L(\Sigma_X)$ is an authorized **User-proxy execution** ($p_u = \mathrm{Auth}$, D1.3 §3 — cannot bind external callers directly to arbitrary Agent/Effect executions) → $\mathrm{Sessions}' := \mathrm{Sessions} \cup \{(\mathrm{actor}, u)\}$; reply `Accepted(none)`.
- **`RevokeSession(caller, actor, u)`:** Legal iff $((\mathrm{caller} = (\mathrm{actor}, u) \in \mathrm{Sessions}) \lor \mathrm{Authorized}(\Sigma, \mathrm{caller}, \mathrm{RevokeSession}(\mathrm{actor}, u)))$ → $\mathrm{Sessions}' := \mathrm{Sessions} \setminus \{(\mathrm{actor}, u)\}$; reply `Accepted(none)`. *(Never terminates $u$; physical client disconnect in $\Omega$ alters neither `Sessions` nor $\Sigma_{\mathrm{dom}}$, `G-ev-4`.)*
- **Traces:** `TR-1`, `TR-10`.

### 6.2 `RegisterWorker(w, offers, provides)` & `DisconnectWorker(w)` *(Deterministic)*
- **`RegisterWorker(w, offers, provides)`:** Requires independent Worker identity authentication (`G-sec-13`) and $w \notin \mathrm{dom}(\mathrm{Workers})$ → $\mathrm{Workers}'(w) := (\mathrm{offers}, \mathrm{provides})$; reply `Accepted(none)`.
- **`DisconnectWorker(w)`:** Legal iff $w \in \mathrm{dom}(\mathrm{Workers})$ → removes $w$ from `Workers`, removes all $(x \mapsto (w, \cdot))$ from `Assign`, and for every $(i \mapsto \mathrm{Dispatched}(x, w, ep)) \in \mathrm{Delivery}$: transitions `NonRepeatable` to `Uncertain` and removes repeatable entries; reply `Accepted(none)`.
- **Traces:** `TR-9`, `TR-10`, `TF-8`.

### 6.3 `AssignWorker(x, w)` & `ReleaseAssignment(x, w, ep)` *(Scheduling Relational / Release Deterministic)*
- **`AssignWorker(x, w)` (reused for ordinary work AND authorized recovery/settlement — zero new state):**
  - *Legal:* $x \in L$, $x \notin \mathrm{dom}(\mathrm{Assign})$, $w \in \mathrm{dom}(\mathrm{Workers})$, $\mathrm{impl}(x) \in \mathrm{Workers}(w).\mathrm{Offers}$, AND the requirements of the **actual authorized computation** are satisfied by both worker and current ceiling:
    - *Ordinary execution work:* $\mathrm{requires}(x) \subseteq \mathrm{Workers}(w).\mathrm{Provides} \cap A_x.\mathrm{caps}$; OR
    - *Authorized recovery / settlement work (when $R(x) \ne \varnothing$, including `Uncertain` interactions, even if `Restrict` dropped $A_x.\mathrm{caps}$ below original `requires(x)`):* $\mathrm{requires}_{\mathrm{rec}}(x) \subseteq \mathrm{Workers}(w).\mathrm{Provides} \cap A_x.\mathrm{caps}$ (Provider contract's recovery/settlement capability requirements — never bypassing `Restrict` for new work, which remains gated by §6.4!).
  - *Postconditions:* $ep := \mathrm{NextEpoch}(x)$, $\mathrm{Assign}'(x) := (w, ep)$, $\mathrm{NextEpoch}'(x) := ep + 1$; reply `Accepted(Some(encNat(ep)))`. *(Refused `not_assignable` otherwise.)*
- **`ReleaseAssignment(x, w, ep)`:** Legal iff authenticated worker $w$ (or Engine scheduler) and $\mathrm{Assign}(x) = (w, ep)$ → removes $x$ from `Assign`, transitions any `NonRepeatable` `Dispatched(x, w, ep)` to `Uncertain`, and removes repeatable `Dispatched(x, w, ep)` entries; reply `Accepted(none)`.
- **Traces:** `TR-4`, `TR-9`.

### 6.4 `BeginExternalDispatch(w, reqId?, x, ep, i)` *(Deterministic — Dispatch Authorization Boundary)*
- **Ingress & Replay:** Authenticated Worker $w \in \mathrm{dom}(\mathrm{Workers})$ obeying §1.2; **replaying an existing receipt returns cached `Accepted(none)` with $\Sigma' = \Sigma$ and NEVER grants fresh authorization to execute physically in $\Omega$ (`TR-20`, `TF-22`)**.
- **Legality & Full Dispatch-Boundary Authority:**
  1. Fencing: $\mathrm{Assign}(x) = (w, ep)$;
  2. Exact interaction ownership: $i \in P_{\mathrm{in}}(x)$ ($\mathcal{I}(i) = \mathrm{Open}(\mathrm{Held}(x), \cdot)$);
  3. **Current execution authority & capabilities:** $x \in \mathrm{dom}(\mathcal{E}) \implies (F_x.\mathrm{scope}_x \in \mathrm{Scopes}_{\mathrm{active}} \land \mathrm{requires}(x) \subseteq A_x.\mathrm{caps} \cap \mathrm{Workers}(w).\mathrm{Provides} \land \mathrm{Authorized}(\Sigma, x, \mathrm{ExternalDispatch}(i)))$ — **post-assignment `Restrict` blocks `BeginExternalDispatch` (`TF-21`)**;
  4. **No recorded active/uncertain dispatch:** `i ∉ dom(Delivery)` (blocks re-execution of `Uncertain` `NonRepeatable` or already-`Dispatched` work, `TF-6`).
- **Postconditions:** Durably commits $\mathrm{Delivery}'(i) := \mathrm{Dispatched}(x, w, ep)$ **before** physical execution in $\Omega$ becomes possible; reply `Accepted(none)`.
- **Traces:** `TR-2`, `TR-9`, `TR-20`, `TF-6`, `TF-21`, `TF-22`.

### 6.5 `RecoverCrash` *(Deterministic)*
- **Legality:** Always legal on valid durable pre-state $\Sigma \in \mathrm{Valid}_{\mathrm{full}}$.
- **Postconditions:** Preserves $\Sigma'_{\mathrm{dom}} := \Sigma_{\mathrm{dom}}$, $\mathrm{Sessions}' := \mathrm{Sessions}$, $\mathrm{NextEpoch}' := \mathrm{NextEpoch}$, $\mathrm{rev}' := \mathrm{rev}$, $\mathrm{Receipts}' := \mathrm{Receipts}$; sets $\mathrm{Workers}' := \varnothing$, $\mathrm{Assign}' := \varnothing$; in `Delivery`, preserves `Uncertain`, converts `NonRepeatable` `Dispatched` entries to `Uncertain`, and removes repeatable `Dispatched` entries; reply `Accepted(none)`.
- **Traces:** `TR-18`.
