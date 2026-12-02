# D2 Forbidden Traces — Independent Negative Witnesses

Status: **APPROVED — GATE D2 (Normative Forbidden Behaviors)**  
Accompanies: [`spec/semantics/D2-operations.md`](../D2-operations.md).  
Rule: Every trace or transition outcome below MUST be **impossible** (refused or unreachable) under every conforming formalization, oracle, and implementation. Each witness follows directly from `D2-operations.md` and guards a constitutional law, security boundary, or audit finding (`AF1–AF14`).

---

### `TF-1` — Cross-Caller Receipt Probing (Confidentiality Breach, `S3`)
- **Scenario:** `Receipts((actor_1, "req-1"))` exists with `Accepted(Some(secret_val))`. Unauthenticated caller or `actor_2` without `(actor_1, u) ∈ Sessions` submits `(actor_1, "req-1")`.
- **Forbidden:** Returning `Accepted(Some(secret_val))` or `Refused(conflict)` (leaking key existence).
- **Required:** Refused `unauthenticated` **before** `Receipts` lookup, leaving `Receipts` unchanged.

### `TF-2` — Reused `RequestKey` With Mismatched Content Treated as Replay or Overwriting Receipt (`D1.0` Law 9, `AF12`)
- **Scenario:** `Receipts((actor_1, "req-42")) = (content_10, Accepted(Some(i)))`. Caller submits `(actor_1, "req-42")` with `content_99 ≠ content_10`.
- **Forbidden:** Replaying `Accepted(Some(i))`, executing `content_99`, mutating $\Sigma_{\mathrm{dom}}$, or overwriting `Receipts((actor_1, "req-42"))`.
- **Required:** Refused `conflict`; $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ and `Receipts((actor_1, "req-42"))` preserved identically.

### `TF-3` — Recording Receipts on Authentication Failure or Fresh Stale-Worker Rejection (`S3-b` Option A)
- **Scenario:** (a) Unauthenticated request `(actor_bad, "r1")` fails auth; (b) unauthenticated worker or authenticated worker with stale `(x, w_1, ep)` submits a fresh keyed request `(w_1, "r2")`.
- **Forbidden:** Inserting either key into `Receipts`.
- **Required:** Refused (`unauthenticated` / `stale`) with `Receipts' = Receipts`.

### `TF-4` — Bogus `ObjectId` in Recorded Refusal Breaking `Valid_data` (§1.2, §2.4)
- **Scenario:** Authenticated request carries `o_bogus ∉ dom(Objects)` in `ReqContent` and is recorded as `Refused(invalid)` in `Receipts`.
- **Forbidden:** Including `o_bogus` in `Roots_J(Receipts)` or `Retained(Σ')`, violating `Retained(Σ') ⊆ dom(Objects')`.
- **Required:** Only `Accepted(Some(v))` replies enter `Roots_J`; `Valid_data(Σ')` holds unconditionally.

### `TF-5` — `Forward` on Dispatched/Uncertain Interaction or Violating Output Contract (§2.2)
- **Scenario:** (a) `x` holds `i ∈ P_in(x)` with `Delivery(i) = Dispatched(x, w_1, 0)` or `Uncertain` and submits `Forward(x, i, dest, b')`; (b) `x` holds `i ∈ P_in(x)` (`i ∉ dom(Delivery)`) with `out(x) = Int` and submits `Forward` to `y` (or `Fresh` `k_y`) with `out(y) = String` (`out(y) ⋢ out(x)`).
- **Forbidden:** Accepting either transfer, clearing `Delivery(i)`, changing `owner(i)`, or violating the original requester's output expectations.
- **Required:** Refused (`conflict` in (a); `invalid` in (b)); $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ and `Delivery` preserved.

### `TF-6` — Re-Executing an `Uncertain` `NonRepeatable` External Effect (`S5`, `AF8`)
- **Scenario:** Payment Effect `y` holds `i ∈ P_in(y)` with `Delivery(i) = Uncertain` and newly assigned worker `Assign(y) = (w_2, 1)`. Worker `w_2` submits `BeginExternalDispatch(w_2, y, 1, i)` to re-run the external payment.
- **Forbidden:** Transitioning `Delivery(i)` from `Uncertain` to `Dispatched(y, w_2, 1)` or authorizing re-execution.
- **Required:** Refused `conflict`; `Delivery(i)` stays `Uncertain`.

### `TF-7` — Administrative Fabrication of `Ok(v)` on Uncertain External Effect (`S5`)
- **Scenario:** `Delivery(i) = Uncertain` on `NonRepeatable` interaction `i`. An administrator without verified Provider `Resolve` attempts to settle `i` with `(Ok, Some(v))`.
- **Forbidden:** Any Engine operation fabricating `Ok(v)` administratively for an uncertain external effect.
- **Required:** Only authorized cancellation (`Kill` / `RevokeScope` → `Cancelled`) or verified fenced Provider `Resolve` is permitted.

### `TF-8` — Unauthenticated Worker or Stale-Epoch Report Mutating State (`G-sec-13`, `G-disp-6`, `AF4`, `AF11`, `AF14`)
- **Scenario:** (a) Unauthenticated caller presents a valid `(x, w_1, 0)` fencing tuple without Worker identity authentication; (b) authenticated `w_1` submits `ProviderCommit` or `BeginExternalDispatch` with stale `(w_1, 0)` after `DisconnectWorker(w_1)` or `ReleaseAssignment(x, w_1, 0)`.
- **Forbidden:** Accepting either submission, mutating $\Sigma_{\mathrm{dom}}$ or `Delivery`, or overwriting a newer `Assign(x) = (w_2, 1)`.
- **Required:** Refused (`unauthenticated` in (a); `stale` in (b)) with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ and `Receipts' = Receipts`.

### `TF-9` — Unauthorized `KILL` Probing Dead Target, Resurrecting Dead Execution, or Creating Execution (`S12`, `AF1`)
- **Scenario:** (a) `y ∈ Dead`; unauthorized caller `z` submits `Kill(z, Existing(y))` or `Call(z, Existing(y), v)`; (b) caller attempts `Kill(Fresh)` or targets `y ∈ Dead` to resurrect `y`; (c) caller submits `Kill(x, Existing(ρ))`.
- **Forbidden:** Succeeding as an unauthorized no-op (existence oracle `AF1`), birthing an execution on `Kill`, resurrecting `y`, or killing $\rho$.
- **Required:** Refused `forbidden` with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.

### `TF-10` — Missing `rev` Increment on Handler Commit (`AF3`) or Spurious `rev` Increment on Authority-Only `Restrict` (`S1`)
- **Scenario:** (a) Agent `a` commits `ProviderCommit(Event(e))` with `c' = c, e⃗ = []` (consuming `e` from `Q(a)`) while leaving `rev'(a) = rev(a)`; (b) `Restrict(admin, a, A')` (authority-only narrowing) increments `rev'(a) = rev(a) + 1`.
- **Forbidden:** Both (a) (enables handler ABA `AF3`) and (b) (violates `S1`).
- **Required:** `rev(a)` follows §1.4 exact witness law.

### `TF-11` — Stale-Authority Commit After `Restrict` (`S1`, `S7`)
- **Scenario:** Agent `a` computes on snapshot `rev(a) = 3` proposing an Effect requiring cap `"write"`. Before commit, `Restrict(admin, a, {"read"})` removes `"write"` from `A_a` (`rev(a)` stays `3`). `a` submits the `"write"` proposal with `snapRev = 3`.
- **Forbidden:** Accepting the proposal because `snapRev = rev(a)` matched.
- **Required:** Refused `forbidden` against **current** $A'_a$ ($\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$).

### `TF-12` — Agent Invalid State-Graph Jump (`S16`)
- **Scenario:** Buggy Worker submits `ProviderCommit(w_a, a, ep, rev(a), Step, (S_bad, v'), [])` where `(c_a.S, S_bad) ∉ G_A(s_a)` (or `∉ R_h(s_a)` for `Event(e)`).
- **Forbidden:** Committing `(S_bad, v')` into $\mathcal{K}(a)$.
- **Required:** Refused `invalid` ($\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$).

### `TF-13` — Duplicate Event Removal or `EngineDefault` Dropping Obligation / Skipping `Reflect` / Inventing Forwarding (`S8a`, `AF6`)
- **Scenario:** (a) `ProviderCommit(Event(e))` or `EngineDefault(a, e)` removes `e` twice or removes an adjacent event; (b) `EngineDefault` drops a `MsgEv` carrying `EventRef(i)` without settling `(Rejected, none)`, implicitly forwards `i`, or drops `CompEv(s, j)` without reflecting `j` → `Ready`.
- **Forbidden:** Any of (a)–(b).
- **Required:** Unified `ProcessEvent` runs **once**; `MsgEv` with `EventRef(i)` settles `(Rejected, none)`; `CompEv` reflects to `Ready`.

### `TF-14` — Multi-Effect Batch Continuing or Self-Resurrecting After Unreachability Boundary (`S17d`)
- **Scenario:** Agent `a` holds only its final obligation `i ∈ P_in(a)` and submits `[Resolve(a, i, (Ok, v)), Call(a, Existing(b), args)]` (or attempts self-resurrection).
- **Forbidden:** Executing Effect 2 after boundary 1 made `a ∉ Reach(ρ)`, or partially committing Effect 1.
- **Required:** Entire batch refused atomically ($\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$).

### `TF-15` — Registry Immutability, Monotonicity, Retirement, `Deprecated` New Linking & `Ref(O)` Violations (`S2`, `S4c`, `AF9`)
- **Scenario:** (a) `Register` with runtime `Ref(o)` in `defaults` or $S_p$; (b) `Register` with mismatched content on existing `DefKey` or re-registering a `Retired` key; (c) `Publish` on `Published`/`Deprecated`/`Retired` key; (d) `Retire(k)` while `InUse(k)` holds; (e) `CreateRoot` or new child binding in `InvokeBinding` linking a `Deprecated` key.
- **Forbidden:** Accepting any of (a)–(e).
- **Required:** Refused (`invalid` / `conflict` / `in_use`) with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.

### `TF-16` — `Withdraw` Overwriting Already-Settled `Pending` Result (`S13`, Settlement Finality)
- **Scenario:** Interaction `i` already settled to `Pending((Ok, Some(v)), obs)`. Requester `x` submits `Withdraw(x, i)`.
- **Forbidden:** Overwriting `I(i)` with `Pending((Cancelled, none), obs)` or discarding `(Ok, Some(v))`.
- **Required:** `I(i)` stays `Pending((Ok, Some(v)), obs)` unchanged.

### `TF-17` — Garbage-Collecting a Retained Object or Reusing a GC'd `ObjectId` (`S4`, `AF9`)
- **Scenario:** (a) `GCObject(x, o)` while `o ∈ Roots_C(Σ_C) ∪ Roots_J(Receipts) ∪ Pins` (including permanently retained 0.0.2 reply references); (b) `PutObject(x, o, meta')` where `o ∈ Allocated_O \ dom(Objects)`.
- **Forbidden:** Deleting retained `o` or re-allocating previously GC'd `o`.
- **Required:** Refused (`in_use` / `conflict`) with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.

### `TF-18` — Access From Mere `Ref(O)` Possession or Bypassing Engine Authorization (`D1.0` Law 3, `G-data-5`)
- **Scenario:** Execution `x` holds a value containing `Ref(o)` without `Authorized(Σ, x, AccessObj(o, mode))` and requests `AccessObject(x, o, mode)`, or a Provider/Worker attempts direct mutation of $\Sigma_{\mathrm{dom}}$ (or bypasses `ProviderCommit`).
- **Forbidden:** Authorizing access solely from `Ref(o)` possession, mutating $\Sigma_{\mathrm{dom}}$ outside Engine `Step`, or bypassing `ProviderCommit`.
- **Required:** Refused `forbidden`; all logical mutations pass exclusively through Engine `Step`.

### `TF-19` — Eliding Non-Elidable Immediate Result Directly to `Finished` (§1.5, §4.5)
- **Scenario:** `InvokeBinding(a, bid, v)` fails dynamic ceiling check (`(Failed, Some(err))`) and attempts to set `I'(i) := Finished` directly (skipping `Pending` / `CompEv`) or attempts `Allocate` followed by `Settle` without an `Open` phase.
- **Forbidden:** Dropping observable failure `(Failed, Some(err))` via elision, or entering an undefined `Allocate ; Settle` state.
- **Required:** Uses `RealizeImmediateResult(a, (Failed, Some(err)))` (`Pending` + `CompEv`, never `Open`, never elided to `Finished`).

### `TF-20` — Completion Overtaking Preceding Observation of Same Interaction (§1.5, §3.1, §3.2)
- **Scenario:** `Q(a)` contains `ObsEv(n, e, i, Some(v))` strictly before `CompEv(e, i)` for the same interaction `i`. Direct `ProcessEvent(a, CompEv(e, i))`, `ProviderCommit(Event(CompEv(e, i)))`, or `EngineDefault(a, CompEv(e, i))` attempts to select `CompEv(e, i)` first.
- **Forbidden:** Reflecting `CompEv(e, i)` while an earlier `ObsEv(n, e, i, Some(v))` for the same `i` remains queued.
- **Required:** Fails `Selectable(Q(a), CompEv(e, i))`; refused `invalid`.

### `TF-21` — External Dispatch After Post-Assignment `Restrict` (§6.4)
- **Scenario:** Effect `y` (`requires = {"net"}`) is assigned `Assign(y) = (w_1, 0)`. Admin runs `Restrict(admin, y, ∅)` removing `"net"` from `A_y.caps`. Worker `w_1` then submits `BeginExternalDispatch(w_1, y, 0, i)` relying solely on its existing assignment `(w_1, 0)`.
- **Forbidden:** Committing `Delivery(i) := Dispatched(y, w_1, 0)` because `Assign(y) = (w_1, 0)` still holds.
- **Required:** Refused `forbidden` against current $A'_y$; `i ∉ dom(Delivery)`.

### `TF-22` — Receipt Replay Authorizing Second Physical External Execution (§1.2, §6.4)
- **Scenario:** `BeginExternalDispatch(w_1, "disp-1", y, 0, i)` committed `Delivery(i) = Dispatched(y, w_1, 0)`, then `DisconnectWorker(w_1)` transitioned `Delivery(i) := Uncertain`. Replaying `(w_1, "disp-1")` attempts to reset `Delivery(i) := Dispatched(...)` or authorize a second physical execution in $\Omega$.
- **Forbidden:** Mutating `Delivery(i)` from `Uncertain` back to `Dispatched`, or treating cached `Accepted(none)` replay as fresh permission to re-execute in $\Omega$.
- **Required:** Replay leaves $\Sigma' = \Sigma$ (`Delivery(i)` stays `Uncertain`); fresh dispatch with a new `RequestId` is refused `conflict` (`TF-6`).

### `TF-23` — Invalid or Unauthorized `Ref(O)` / Absent Success Payload in Context, Results, Messages, Observations, or Replies (§1.3, §2.4)
- **Scenario:** (a) Execution `x` submits `Resolve(x, i, (out, Some(Ref(o_bad))))` (under any `Outcome`), `Emit(x, i, Ref(o_bad))`, `Call(x, Existing(y), Ref(o_bad))`, `ProviderCommit(..., c' = Ref(o_bad), [])`, or returns `Accepted(Some(Ref(o_bad)))` where `o_bad ∉ dom(Objects)` or transfer is unauthorized; (b) execution `x` with `Null ⊭ out(x)` submits `Resolve(x, i, (Ok, None))`.
- **Forbidden:** Accepting any nonexistent/unauthorized `Ref(O)` into $\Sigma_{\mathrm{dom}}$ or an `Accepted(Some(v))` reply, or accepting `(Ok, None)` when `out(x)` requires a concrete value.
- **Required:** Refused (`invalid`/`forbidden`) with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$ and `Valid_data(Σ')` preserved.
