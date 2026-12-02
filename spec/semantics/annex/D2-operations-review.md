# D2 Review Annex — Operational Coverage, Contract Analysis, Equivalence & Proof Obligations

Status: **NON-NORMATIVE REVIEW ANNEX** (accompanies [`spec/semantics/D2-operations.md`](../D2-operations.md), [`traces/required.md`](../traces/required.md), and [`traces/forbidden.md`](../traces/forbidden.md)).  
Role: Audits complete operational coverage across all 20 components of $\Sigma_{\mathrm{full}}$ and all 3 operation classes, reports the exact D1 derivability boundary for `Forward` output-contract preservation, analyzes `S17d` deferred-collection equivalence, maps all `AF1–AF14` findings and all 13 regression counterexamples, and lists formal proof obligations owed by Phases R / E / C / X.

---

## 1. Integrated Operational Coverage Over $\Sigma_{\mathrm{full}}$

| Part | Class | Operations | Primary Components Mutated | Determinacy | Traces |
|---|---|---|---|---|---|
| **1. Common Envelope & Transformations** | Shared | `AuthOK`, Replay/Receipts, `ValidRetainedRefs`, strict `rev` witness, `RealizeOpen`/`RealizeImmediateResult`/`RealizeImmediateElided`, `ProcessEvent`, `Settle`/`CancelAll`, `Collect_full` | `Receipts`, `rev`, plus composed deltas | Deterministic per chosen op | `TR-1`, `TR-5`, `TR-6`, `TR-11`, `TR-12`, `TR-19`, `TR-20`, `TR-22`, `TF-1`–`TF-4`, `TF-8`, `TF-10`, `TF-19`, `TF-20`, `TF-22`, `TF-23` |
| **2. Execution & Interaction** | **Class E** (allocates $j$) + **Class I** (`ProcessEvent`) | `Call`, `Forward` (`Existing` & `Fresh`), `Emit`, `Resolve`, `Withdraw`, `Consume`, `Kill` | `N`, `evN`, `I`, `Q`, `G`, `K`, `E`, `Sessions`, `Assign`, `NextEpoch`, `Delivery`, `rev` | Deterministic (`Fresh` `Forward` relational on multi-target `Link`; queue selection relational under `Selectable`) | `TR-1`, `TR-2`, `TR-6`–`TR-8`, `TR-22`, `TF-5`, `TF-9`, `TF-16`, `TF-20`, `TF-23` |
| **3. Common Provider Envelope & Default** | **Envelope** (`ProviderCommit`) + **Class I** (`EngineDefault`) | `ProviderCommit` (all Providers: `Agent`, `Effect`, `Auth`, `Bootstrap`), `EngineDefault`, Recovery & Auth/Bootstrap composition | `K`, $\Sigma_X$, `E`, `Delivery`, `rev` | Deterministic given Worker submission (Worker/queue relational) | `TR-1`–`TR-6`, `TR-9`, `TR-21`, `TF-6`–`TF-8`, `TF-10`–`TF-14`, `TF-20`, `TF-23` |
| **4. Registry & Composition** | **Class M/P** (Reg/Preview) + **Class E** (Spawn) | `Register`, `Publish`, `Deprecate`, `Retire`, `Preview`; `CreateRoot`, `InvokeBinding` | `H`, `Status` (zero $\Sigma_E$ change); `N`, `evN`, `I`, `Q`, `K`, `E`, `NextEpoch`, `rev` on spawn | Deterministic (except relational `Link` on valid multi-target matches) | `TR-1`, `TR-13`, `TR-14`, `TR-19`, `TF-11`, `TF-15`, `TF-19`, `TF-23` |
| **5. Authority & Data** | **Class M/P** (zero `N` alloc) | `CreateScope`, `RevokeScope`, `Restrict`, `GrantAccess`, `RevokeAccess`, `PutObject`, `PinObject`, `UnpinObject`, `GCObject`, `AccessObject` | `Scopes_active`, `E` ($A_x$ only), `G`, `Objects`, `Allocated_O`, `Pins` (+ `CancelAll ; Collect_full` on `RevokeScope`) | Deterministic | `TR-3`, `TR-4`, `TR-8`, `TR-15`–`TR-17`, `TR-22`, `TF-4`, `TF-10`, `TF-11`, `TF-17`, `TF-18`, `TF-21` |
| **6. Runtime & Recovery** | **Class M/P** ($\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$) | `Authenticate`, `RevokeSession`, `RegisterWorker`, `DisconnectWorker`, `AssignWorker`, `ReleaseAssignment`, `BeginExternalDispatch`, `RecoverCrash` | `Sessions`, `Workers`, `Assign`, `NextEpoch`, `Delivery` | Deterministic (`AssignWorker` scheduling relational) | `TR-1`, `TR-4`, `TR-9`, `TR-10`, `TR-18`, `TR-20`, `TF-6`, `TF-8`, `TF-21`, `TF-22` |

---

## 2. D1 Derivability Report — `Forward` Output-Contract Preservation (Gate D2 Review §3)

**Soundness is 100% derivable from approved D1 without expanding $\Sigma_{\mathrm{full}}$:**
- Every live execution $w \in \mathrm{dom}(\mathcal{E})$ has a unique declared output schema $\mathrm{out}(w) := H(F_w.k_w).\mathrm{iface}.\mathrm{call}.\mathrm{out}$.
- At initial call of $i$ to $x_0$ (with requester expectation $B_r$), D1.5 `Compatible` ensures $\mathrm{out}(x_0) \sqsubseteq B_r$.
- Requiring $\mathrm{out}(x_{m+1}) \le_{\mathrm{check}} \mathrm{out}(x_m)$ at every `Forward` hop (`D2` §2.2) yields $\mathrm{out}(x_k) \sqsubseteq \cdots \sqsubseteq \mathrm{out}(x_0) \sqsubseteq B_r$ by soundness of $\le_{\mathrm{check}}$ (`S18b`) and transitivity of $\sqsubseteq$ (`D1.1` §3.2). When final holder $x_k$ calls `Resolve(i, (Ok, Some(v)))` with $v \models \mathrm{out}(x_k)$, $v \models B_r$ holds unconditionally.

**Precise Missing Information (Reported Explicitly Per §3 — No D1 Amendment Proposed Unless Requested):**
- Because approved D1 does not store a per-interaction `expectedOut : 𝒯` in $\mathcal{I}$ (and after a tail-call `Fresh` forward, initial callee $x_0$ may already be collected/pruned from $\mathcal{E}$), **non-monotonic re-widening across hops** is not derivable from $\Sigma_{\mathrm{full}}$: e.g., if $u$ expects `Union(Int, String)` via $x_0$ (`out(x_0) = Union(Int, String)`), $x_0$ forwards to $x_1$ (`out(x_1) = Int`), and $x_1$ tries to forward to $x_2$ (`out(x_2) = String`), $\mathrm{out}(x_2) \sqsubseteq \mathrm{out}(x_0)$ holds but $\mathrm{out}(x_2) \not\sqsubseteq \mathrm{out}(x_1)$.
- **Adopted D2 position (zero D1 expansion):** Enforce the sound D1-derivable monotonic rule $\mathrm{out}(y) \le_{\mathrm{check}} \mathrm{out}(x)$. Only if non-monotonic multi-hop re-widening is ever required as a product feature would an explicit D1.2 amendment adding `expectedOut : 𝒯` per interaction be needed.

---

## 3. `S17d` Deferred Physical Collection Equivalence Analysis

Under `D2` §1.5, a multi-effect batch $\vec{e} = [e_1, \dots, e_k]$ executes as $\Sigma_0 \xrightarrow{e_1; \mathrm{Collect}_{\mathrm{full}}} \Sigma_1 \cdots \xrightarrow{e_k; \mathrm{Collect}_{\mathrm{full}}} \Sigma_k$.
- *Counterexample against naive end-of-batch collection (`TF-14`):* If $a$ holds only its final obligation `i` and submits `[Resolve(a, i, (Ok, v)), Call(a, Existing(b), args)]`, boundary 1 makes $a \notin \mathrm{Reach}(\rho)$; naive deferred collection would erroneously permit Effect 2 (or self-resurrection).
- *Equivalence proof obligation (Phase E/C, `FC1`):* Deferring physical pruning (`Q, G, K, E, Sessions, Assign, NextEpoch, rev, Delivery`) to transaction end is equivalent to per-boundary `Collect_full` **iff** every intermediate step $e_{m+1}$ evaluates issuer liveness, target liveness, and grant liveness against the live reachable set $L_m := \mathrm{Reach}_{\to_{\widehat{\mathcal{I}}_m}}(\rho)$ (treating $z \notin L_m$ as dead and interactions owned by $z \notin L_m$ as `Finished`).

---

## 4. Regression Counterexample & `AF1–AF14` Verification Matrix

| Regression Item (§10) / Audit Finding | Normative Rule in `D2-operations.md` | Positive & Negative Traces |
|---|---|---|
| Immediate failed creation without `Open` & non-elidable immediate result | §1.5 `RealizeImmediateResult` + §4.5 `InvokeBinding` | `TR-19`, `TF-19` |
| `Fresh` `Forward` (distinct `i`, `j`, `y = child(j)`) + output contract preservation | §2.2 Case B + $\mathrm{out}(y) \le_{\mathrm{check}} \mathrm{out}(x)$ | `TR-7`, `TF-5` |
| Declared & undeclared event processing without duplicate consumption (`AF6`) | §1.5 `ProcessEvent` reused once by §3.1 & §3.2 | `TR-5`, `TF-13` |
| Completion attempting to overtake preceding observation of same interaction | §1.5 `Selectable(Q(x), e)` across all paths | `TR-2`, `TF-20` |
| `Pending` withdrawal after unobserved completion race (`S13`, `AF2`) | §1.4 `View_eval` / `EvalInput` + §2.5 `Withdraw` | `TR-6`, `TF-16` |
| Authority restriction after assignment but before external dispatch | §6.4 full authority check at `BeginExternalDispatch` | `TF-21` |
| Receipt replay of accepted external-dispatch intent | §1.2 + §6.4 idempotent replay (no fresh physical auth) | `TR-20`, `TF-22` |
| Authorized recovery of `Uncertain` interaction (`S5`, `AF8`) | §3.3 + §6.3 reused `AssignWorker` + §2.4 fenced `Resolve` | `TR-9`, `TF-6`, `TF-7` |
| Non-Agent Provider Context update | §3.1 unified `ProviderCommit` for all Providers | `TR-21` |
| Invalid / unauthorized `Ref(O)` & absent success payload in contexts, results, replies | §1.3 `ValidRetainedRefs` + §1.0 `Roots_J` + §2.4 | `TR-17`, `TF-4`, `TF-23` |
| Cancellation & collection of multiple obligations preserving settled outcomes | §1.5 deterministic $\le_I$ `CancelAll` + ghost preservation | `TR-8`, `TR-22` |
| `AF1` (`KILL` leak), `AF3` (`rev` ABA), `AF4`/`AF11`/`AF14` (fencing), `AF9` (Core), `AF12` (receipts) | §1.2, §1.4, §2.7, §4.1–4.5, §5.2–5.4, §6.2–6.5 | `TR-3`, `TR-4`, `TR-11`–`TR-18`, `TF-1`–`TF-3`, `TF-8`–`TF-12`, `TF-14`, `TF-15`, `TF-17`, `TF-18` |

---

## 5. Remaining Formal Verification Obligations (Phases R / E / C / X — Not Yet Proved)

| Obligation | Verification Method | Owning Phase |
|---|---|---|
| Guarantee-to-obligation matrix (177+ rows) & `S10` historical v2.5 theorem reuse/divergence map | Audit Matrix | **Phase R** |
| Defined disposition, acceptance soundness, acceptance completeness, refusal integrity, frame preservation, `Valid_full` preservation, `S17d` deferred-collection equivalence, and `Forward` output-subtyping transitivity | `PROVED` (Lean) | **Phase E / C** |
| Live epoch fencing (`AF4`/`AF14`), `DisconnectWorker`/`ReleaseAssignment` recovery, `NonRepeatable` crash safety (`AF8`), and context-mutating handlers (`M5`) | `MODEL_CHECKED` (TLA+) | **Phase E** |
| Executable Lean oracle parity, Rust Core differential conformance against all 45 traces (`TR-1`–`TR-22`, `TF-1`–`TF-23`), triaged mutations, `MemStore` receipt durability (`AF12`), and Provider/Store/Workspace fault injection | `TESTED` / `CONTRACT` | **Phase X / Post-X** |
