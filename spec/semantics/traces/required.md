# D2 Required Traces — Independent Positive Witnesses

Status: **APPROVED — GATE D2 (Normative Trace Witnesses)**  
Accompanies: [`spec/semantics/D2-operations.md`](../D2-operations.md).  
Rule: Every trace below follows directly from the normative rules in `D2-operations.md` and MUST be admissible under every conforming formalization (Lean), bounded model (TLA+), oracle, and implementation.

---

### `TR-1` — End-to-End Lifecycle: Non-Circular Bootstrap → Auth → User → Agent → Effect → Resolve → Reflect → Consume → Collect
1. Start at $\Sigma_{\mathrm{full},0}$ ($\rho = []$, `Sessions = ∅`, `NextEpoch(ρ) = 0`, `rev(ρ) = 0`).
2. Bootstrap $\rho$ (no `Sessions` prerequisite, §1.2) executes `CreateScope(ρ, s_sys)`, `Register`/`Publish` for `auth:v1`, `user:v1`, `agent:v1`, `effect:v1`; workers authenticate and `RegisterWorker`.
3. $\rho$ executes `CreateRoot` for `auth:v1` (`u_auth = [0]`) and `user:v1` (`u = [1]`); fenced `auth` worker verifies credentials in $\Omega$ and invokes `Authenticate(u_auth, actor_1, u)` → `(actor_1, u) ∈ Sessions`.
4. Keyed external request `(actor_1, "r1", u, CreateRoot(agent:v1, ...))` spawns `a = [1, 0]` (`i_a = (u, 0)`, `NextEpoch(a) = 0`, `rev(a) = 0`) and records `Receipts((actor_1, "r1"))`.
5. `AssignWorker(a, w_a)` (`ep = 0`); `ProviderCommit(w_a, a, 0, snapRev = 0, Event(MsgEv), c', [InvokeBinding(a, "tool", args)])` invokes `ProcessEvent` once (admitting `i_a`), updates `K(a)`, and spawns Effect `e = [1, 0, 0]` (`i_e = (a, 0)`). `rev(a)` becomes `1`.
6. `AssignWorker(e, w_e)` (`ep = 0`); `ProcessEvent` admits `i_e`; `BeginExternalDispatch(w_e, e, 0, i_e)` commits `Delivery(i_e) = Dispatched(e, w_e, 0)`; `ProviderCommit(w_e, e, 0, ..., [Resolve(e, i_e, (Ok, Some(v)))])` settles `i_e` → `Pending`, appends `CompEv(e, i_e)` to `Q(a)`, removes `i_e` from `Delivery`, and collects `e` (`e ∈ Dead`).
7. `ProviderCommit(w_a, a, 0, ..., Event(CompEv(e, i_e)), c'', [Consume(a, i_e), Resolve(a, i_a, (Ok, Some(out)))])` reflects `i_e` → `Ready`, consumes `i_e` → `Finished`, resolves `i_a` → `Pending` + `CompEv(a, i_a)` in `Q(u)`, and collects `a` (`a ∈ Dead`).
8. **Expected:** `Valid_full(Σ')`, `a, e ∈ Dead`, `u ∈ L`, `I(i_e) = Finished`, `Delivery = ∅`.

### `TR-2` — Effect Progress Observation (`Emit`) Causal Ordering Before `Resolve`
1. Effect `e` holds `i ∈ P_in(e)` owned by `a`, with `Assign(e) = (w_e, 0)` and `Delivery(i) = Dispatched(e, w_e, 0)`.
2. `Emit(e, i, v_1)` then `Emit(e, i, v_2)` append `ObsEv(n_1, e, i, Some(v_1))` then `ObsEv(n_2, e, i, Some(v_2))` to `Q(a)`.
3. `Resolve(e, i, (Ok, Some(v_3)))` appends `CompEv(e, i)` strictly after `ObsEv(n_2)` and removes `i` from `Delivery`.
4. `a` processes `ObsEv(n_1)`, then `ObsEv(n_2)`, then `CompEv(e, i)` via `ProcessEvent` (each satisfying `Selectable(Q(a), e)`).
5. **Expected:** Exact causal sequence `ObsEv(n_1) < ObsEv(n_2) < CompEv(i)` observed and reflected without overtaking.

### `TR-3` — `Restrict` Preserves `S1` Snapshot Witness (`rev` Unchanged) & Permits Still-Authorized Commit
1. Live Agent `a` has `rev(a) = 3`, `A_a.caps = {"read", "write"}`, `Assign(a) = (w_a, 1)`.
2. Worker `w_a` evaluates `Transition` on `snapRev = 3` proposing an authorized `"read"` Effect.
3. Admin runs `Restrict(admin, a, {"read"})`: `A'_a.caps = {"read"}`; `View_eval(a)` is unchanged so **`rev'(a) = 3`** (`S1`).
4. `ProviderCommit(w_a, a, 1, snapRev = 3, Step, c', [read_effect])` succeeds (`snapRev = rev(a)` and current `A'_a` authorizes `"read"`).

### `TR-4` — `Restrict` Below `requires(x)` (`S7` Option A): No Auto-Kill, Blocks New Work, Preserves Authorized Recovery & Settlement
1. Live execution `y` has `requires(y) = {"gpu"}`, `A_y.caps = {"gpu"}`, `Assign(y) = (w_1, 0)`, holding `i ∈ P_in(y)`.
2. `Restrict(admin, y, ∅)` sets `A'_y.caps = ∅`. `y` stays in `L(Σ_X)`, `Assign(y)` is untouched, and `ProviderCommit` with `Resolve(y, i, (Ok, v))` still succeeds.
3. If `ReleaseAssignment(y, w_1, 0)` or `DisconnectWorker(w_1)` clears `Assign(y)` while `y ∈ L`: ordinary execution assignment (`requires(y) = {"gpu"}`) is refused `not_assignable` because `"gpu" ∉ A'_y.caps`, while authorized recovery/settlement assignment (when $\mathrm{requires}_{\mathrm{rec}}(y) \subseteq A'_y.\mathrm{caps} \cap \mathrm{Provides}(w_2)$) remains available without bypassing §6.4 `BeginExternalDispatch` restriction (`TF-21`).

### `TR-5` — Multi-Effect `S17d` Closure & Declared/Undeclared Event Processing Without Duplicate Consumption
1. Agent `a` holds final obligation `i ∈ P_in(a)` and commits `[Emit(a, i, v_1), Resolve(a, i, (Ok, v_2))]`: boundary 1 keeps `a ∈ L`, boundary 2 completes before `Collect_full` collects `a`. **Expected:** `Accepted`; `a ∈ Dead`.
2. Declared `MsgEv`, `ObsEv`, `CompEv` processed via `ProviderCommit(Event(e))` call `ProcessEvent` **once** (no duplicate removal from `Q(a)`).
3. Undeclared `MsgEv(n, s, b)` carrying `EventRef(j)` processed via `EngineDefault(a, e)` calls `ProcessEvent` **once** (admitting `j`) and settles `j` as `(Rejected, none)` + `Collect_full`; undeclared `CompEv(s', k)` calls `ProcessEvent` **once** (reflecting `k` → `Ready`).

### `TR-6` — `Withdraw` on `Open` vs. `Pending` After Unobserved Completion Race (`S13`, `AF2`, §1.4)
1. **Case A (`Open`):** Requester `x` holds `i ∈ E_live(x)` with `I(i) = Open(Queued(y, n), none)`. `Withdraw(x, i)` allocates `j = (x, N(x))` → `Finished`, settles `i` → `Pending((Cancelled, none), none)`, appends `CompEv(y, i)` to `Q(x)`, removes `i` from `Delivery`, and leaves `MsgEv(n, x, b)` in `Q(y)` (`KeepMsg`).
2. **Case B (`Pending` after unobserved completion race):** Agent `a` (`rev(a) = 4`) begins evaluating `Transition` on `View_eval(a)` where `i ∈ E_live(a)` (`Open(Held(y), none)`), proposing `Withdraw(a, i)`. Concurrently, `y` executes `Resolve(y, i, (Ok, Some(v)))`, transitioning `I(i)` to `Pending((Ok, Some(v)), none)` and appending `CompEv(y, i)` to `Q(a)`. Because `View_eval(a)` (including `E_live(a)`) is unchanged, `rev(a)` remains `4` (strict `snapRev = rev(a)` matches!). `ProviderCommit(w_a, a, ep, snapRev = 4, Step, c', [Withdraw(a, i)])` is **`Accepted`**: withdrawal Effect allocates `j = (a, N(a))` → `Finished`, while **`I(i)` stays `Pending((Ok, Some(v)), none)`** and `CompEv(y, i)` stays in `Q(a)` unchanged!

### `TR-7` — `Existing` & `Fresh` `Forward` (Distinct Provenance vs. Obligation + Output Contract Preservation) & `KeepMsg` (`S14`, §2.2)
1. **`Existing` Forward:** `x` holds `i ∈ P_in(x)` (`owner(i) = u`, `i ∉ dom(Delivery)`). Target `y ∈ L` has `out(y) ≤_check out(x)` and `(x, y, call) ∈ G`. `Forward(x, i, Existing(y), Some(b'))` allocates `j = (x, N(x))` → `Finished`, transfers `i` to `Open(Queued(y, n'), obs)` (preserving `owner(i) = u`), appends `MsgEv(n', x, Some(b'))` to `Q(y)` (immediate sender = `x`), zero forwarding history.
2. **`Fresh` Tail-Call Forward:** `x` holds its ONLY obligation `i ∈ P_in(x)` (`owner(i) = u`, `i ∉ dom(Delivery)`) and frozen binding `bid → k_y` with `out(k_y) ≤_check out(x)`. `Forward(x, i, Fresh(bid, ...), Some(b'))` allocates `j = (x, N(x))` → `Finished` (**creation provenance** `y = child(j)`, `parent(y) = x`), initializes `y` (`N'(y)=0`, `K'(y)`, `E'(y)`, `NextEpoch'(y)=0`, `rev'(y)=0`), transfers **original obligation `i`** into `Q'(y) = [MsgEv(n', x, Some(b'))]` (`I'(i) = Open(Queued(y, n'), obs)`). `Collect_full` collects `x` (`x ∈ Dead`) while **`y` survives in `L*`** via `owner(i) = u → y`!
3. Subsequent `Withdraw(u, i)` while `y` has another obligation leaves `MsgEv(n', x, Some(b'))` in `Q(y)` with `refOf(y, n') = none`; `ProcessEvent` consumes the ref-less `MsgEv` cleanly.

### `TR-8` — `Kill`, `RevokeScope` & Dynamic `GrantAccess` Pruning (`S12`, `S19`)
1. `GrantAccess(ρ, u, a, kill)` adds `(u, a, kill) ∈ G`; `Kill(u, Existing(a))` cancels `R(a)` in $\le_I$ order, collects `a`, and prunes `(u, a, kill)` from `G` plus `a` from `Q, K, E, Assign, NextEpoch, rev, Delivery`.
2. `RevokeScope(ρ, s)` removes `s` from `Scopes_active`, cancels all obligations of executions in `s` in $\le_I$ order, and collects them atomically.

### `TR-9` — `NonRepeatable` Worker Crash, Reused `AssignWorker` & Authorized Provider Recovery `Resolve` (`S5`, §6)
1. Payment Effect `y` (`NonRepeatable`) holds `i ∈ P_in(y)`, `Assign(y) = (w_1, 0)`, and commits `BeginExternalDispatch(w_1, y, 0, i)` → `Delivery(i) = Dispatched(y, w_1, 0)`.
2. `DisconnectWorker(w_1)` (or `ReleaseAssignment(y, w_1, 0)`) clears `Assign(y)` and sets `Delivery(i) := Uncertain` while `y ∈ L` and `Σ_dom` stay intact.
3. Authenticated worker `w_2` obtains ordinary assignment `AssignWorker(y, w_2)` → `Assign(y) = (w_2, 1)`, `NextEpoch(y) = 2` (`Uncertain` does not block assignment!).
4. `w_2` performs read-only Provider recovery against $\Omega$ (without calling `BeginExternalDispatch`) and submits `ProviderCommit(w_2, y, 1, ..., [Resolve(y, i, (Ok, Some(receipt)))])`.
5. **Expected:** `Accepted`; `I(i) = Pending((Ok, Some(receipt)), none)`; `i ∉ dom(Delivery)`.

### `TR-10` — Session Revocation vs. Physical Disconnect & Repeatable Effect Crash Retry (`G-ev-4`, `G-disp-8`)
1. `RevokeSession(u, actor_1, u)` removes `(actor_1, u)` from `Sessions` without terminating `u`; `Authenticate(u_auth, actor_2, u)` allows continuation on `u`.
2. `Idempotent` Effect `y` with `Delivery(i) = Dispatched(y, w_1, 0)`: `DisconnectWorker(w_1)` clears `Assign(y)` and removes `i` from `Delivery`. `AssignWorker(y, w_2)` (`ep = 1`) and `BeginExternalDispatch(w_2, y, 1, i)` succeed cleanly.

### `TR-11` — Authenticated Replay & Durable Accepted Receipt (`S3`, `AF12`)
1. Authenticated `(actor_1, "req-10", u, CreateRoot(...))` commits `(y, i)` and records `Receipts((actor_1, "req-10")) = (content, Accepted(Some(Record{exec, interaction})))`.
2. Replaying `(actor_1, "req-10")` with identical `content` (even after `y` finishes and dies) returns cached `Accepted(...)` with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.

### `TR-12` — Authenticated Domain Refusal Recorded in `Receipts` & Retried With New `RequestId` (`S3-b` Option A)
1. Authenticated `(actor_1, "req-20", u, Retire(u, k))` while `InUse(k)` holds → `Refused(in_use)`, $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$, and `Receipts((actor_1, "req-20")) := (content, Refused(in_use))`.
2. After `¬ InUse(k)`: replaying `(actor_1, "req-20")` returns cached `Refused(in_use)`; submitting new `(actor_1, "req-21", u, Retire(u, k))` succeeds (`Status'(k) = Retired`).

### `TR-13` — Monotonic Registry Lifecycle, Idempotent Re-Register & Pure `Preview` (`S2`, `S11`, `S18`)
1. `Register(ρ, k, iface, (p, s))` → `Registered` (`Σ_E` unchanged); identical `Register` → idempotent `Accepted` (`Registered`).
2. `Publish(ρ, k)` → `Published`; identical `Register` → idempotent `Accepted` (stays `Published`).
3. `Preview(ρ, req)` returns `Accepted(Some(enc(previewEnv)))` with $\Sigma'_{\mathrm{dom}} = \Sigma_{\mathrm{dom}}$.

### `TR-14` — Frozen Binding Survives `Deprecate` & Blocks `Retire` Until Execution Ends
1. Root `a` links `"svc" → k` while `Published`; `Deprecate(ρ, k)` sets `Status(k) = Deprecated`.
2. `InvokeBinding(a, "svc", args)` **succeeds**; once `a` and its children die (`¬ InUse(k)`), `Retire(ρ, k)` sets `Status(k) = Retired`.

### `TR-15` — Dynamic Cross-Execution `GrantAccess` & `RevokeAccess` (`S19`)
1. `GrantAccess(ρ, a, b, call)` adds `(a, b, call) ∈ G` (`rev` unchanged); `Call(a, Existing(b), args)` succeeds.
2. `RevokeAccess(ρ, a, b, call)` removes `(a, b, call)` from `G`; subsequent `Call(a, Existing(b), args)` is refused `forbidden`.

### `TR-16` — Structural Object Retention (`Roots_C` + `Pins`) & Safe `GCObject` (`S4`)
1. `PutObject(ρ, o_1, m_1)` and `PutObject(ρ, o_2, m_2)` insert into `Objects` and `Allocated_O`.
2. `o_1` referenced in live context `c_a`, `o_2` pinned via `PinObject(ρ, o_2)`.
3. After `a` dies (no receipt reply holds `Ref(o_1)`), `GCObject(ρ, o_1)` removes `o_1` from `Objects` while preserving `o_1 ∈ Allocated_O`; after `UnpinObject(ρ, o_2)`, `GCObject(ρ, o_2)` removes `o_2` from `Objects` while preserving `o_2 ∈ Allocated_O`.

### `TR-17` — Reply-Retained Object Permanence & Recorded Refusal With Bogus `ObjectId` Preserving `Valid_data`
1. Accepted keyed request `(actor_1, "req-obj", u, PutObject(u, o_3, m_3))` records `Accepted(Some(Ref(o_3)))` in `Receipts`: `o_3 ∈ Roots_J(Receipts) ⊆ Retained(Σ)` permanently in 0.0.2 (cannot be GC'd).
2. Authenticated `(actor_1, "req-bad", u, Call(u, Existing(b), Ref(o_bogus)))` where `o_bogus ∉ dom(Objects)`: refused `invalid` and recorded in `Receipts` as `(content, Refused(invalid))`. `o_bogus ∉ Retained(Σ')`, preserving `Valid_data(Σ')`!

### `TR-18` — Engine Crash & `RecoverCrash` (`G-dur-1`–`G-dur-10`, `AF12`)
1. State $\Sigma$ has live executions, `Delivery(i_1) = Dispatched(e_nr, w_1, 0)` (`NonRepeatable`), `Delivery(i_2) = Dispatched(e_id, w_2, 0)` (`Idempotent`), `Sessions`, `NextEpoch`, `rev`, `Receipts`.
2. `RecoverCrash` preserves $\Sigma_{\mathrm{dom}}$, `Sessions`, `NextEpoch`, `rev`, `Receipts`; sets `Workers' = ∅`, `Assign' = ∅`, `Delivery'(i_1) = Uncertain`, and removes `i_2` from `Delivery`. `Valid_full(Σ')` holds.

### `TR-19` — Immediate Failed Creation Without `Open` Phase & Non-Elidable Result Path (§1.5, §4.5)
1. Live execution `a` invokes frozen binding `InvokeBinding(a, "gpu_tool", args)` after `Restrict(admin, a, ∅)` removed `"gpu"` from `A_a.caps` (so dynamic `A_y.caps ⊉ requires(k_y)`).
2. `RealizeImmediateResult(a, (Failed, Some(err)))` allocates `i = (a, N(a))`, sets `I'(i) := Pending((Failed, Some(err)), none)` directly (**never entering `Open`**, **no child execution born**), appends `CompEv(a, i)` to `Q'(a)`, and records `(Failed, Some(err))` in ghost settlement history.
3. Subsequent `ProcessEvent(a, CompEv(a, i))` transitions `I(i)` to `Ready((Failed, Some(err)))`, and `Consume(a, i)` transitions `I(i)` to `Finished` returning `Accepted(Some(enc((Failed, Some(err)))))`.

### `TR-20` — Receipt Replay of Accepted `BeginExternalDispatch` Intent (§1.2, §6.4)
1. Authenticated worker `w_1` (`Assign(y) = (w_1, 0)`) submits keyed `BeginExternalDispatch(w_1, "disp-1", y, 0, i)`: commits `Delivery(i) := Dispatched(y, w_1, 0)` and records `Receipts((w_1, "disp-1")) = (content, Accepted(none))`.
2. Replaying identical `(w_1, "disp-1")` returns cached `Accepted(none)` with **$\Sigma' = \Sigma$** (idempotent acknowledgment of the original commit; even if `i` later became `Uncertain`, replay does not alter `Delivery(i)` or grant fresh dispatch authorization).

### `TR-21` — Non-Agent Provider Context Update via Unified `ProviderCommit` (§3.1)
1. Effect execution `e` ($\mathcal{K}(e) = (\mathrm{Effect}, s_e, c_0)$) with `Assign(e) = (w_e, 0)` holds `i ∈ P_in(e)`.
2. Worker `w_e` submits `ProviderCommit(w_e, e, 0, snapRev = rev(e), Step, c_1, [Emit(e, i, v_prog)])` updating durable logical context $c_0 \mapsto c_1 \in C_{\mathrm{effect}}$ (e.g., storing external correlation token) atomically alongside `Emit(e, i, v_prog)`.
3. **Expected:** `Accepted`; `K'(e) = (Effect, s_e, c_1)`, `ObsEv` delivered to `owner(i)`, `rev(e)` incremented, surviving subsequent worker crash/reassignment.

### `TR-22` — Deterministic Cancellation & Collection of Multiple Obligations Preserving Previously Settled Outcomes (§1.5, §2.7)
1. Execution `a` holds three `Open` obligations $i_1, i_2, i_3 \in R(a)$ (`i_1 <_I i_2 <_I i_3`) from owners $u_1, u_2 \in L$, and owns two child interactions: `j_1` (still `Open` on child `c_1`) and `j_2` (already settled `Pending((Ok, Some(v)), none)` from child `c_2`).
2. `Kill(ρ, Existing(a))` executes `CancelAll({i_1, i_2, i_3})` in canonical $\le_I$ order (deterministically appending `CompEv(a, i_1)`, `CompEv(a, i_2)`, `CompEv(a, i_3)` to their owners' queues) and runs `Collect_full`:
   - `a` and `c_1` become `Dead` (`Q, K, E, G, Assign, NextEpoch, rev, Delivery` pruned);
   - `I'(j_1) = Finished` (ghost history records `(Cancelled, none)`);
   - `I'(j_2) = Finished` (**ghost history preserves already-settled `(Ok, Some(v))`**, never overwriting with `Cancelled`!).
