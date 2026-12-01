# Formal verification — working status (temporary)

Working note for the 0.0.2 verification. Delete once the work is committed and the README and property map are
updated.

Branch `0.0.2-dev`. Only v2.4 is in the tree; earlier specs are in the git history.

---

## 0. v2.4 progress (Lean, `formal/lean/Entelia/Model/`)

| File | Content | State |
|---|---|---|
| `Types`, `Ops`, `Semantics` | Σ, boxes, refs, events; 23 atomic rules (`Step`), `closeSubtree`, `Reach` | done |
| `ModelChecks.lean` | executable runs: user → agent → worker ask/answer/end; KILL mid-question; refusals | done, all `#guard` pass |
| `Frame`, `Locations` | how each primitive moves resources (`At`, `Live`), `Conserved.change` | done |
| `Invariant` | `Inv` = conservation + well-formed boxes + identity/lifecycle shape; `inv_init` | done |
| `Preserve`, `Close` | one preservation theorem per rule, including KILL / native end | done |
| `GlobalValidity` | `inv_step`, **`structural_validity` (T1, structural part)**, **`resource_conservation`**, **`effect_ref_correspondence` (T2)** | done |
| `Guarantees` | step guarantees: finished never reopens, creation ref held, children never outlive the parent, KILL ends the subtree, ended is final, **an ended execution requests nothing** (no authority after end), **delegation attenuates** | done |
| `Causal` | ghost resolution record `res`; `Causal` = completions and Ready results match `res`, held ⇒ unresolved, `res` ⇒ born; one preservation lemma per rule (including KILL / native end) | done |
| `Integrity` | `causal_step`, `GlobalInv = Inv ∧ Causal`, **`global_validity_full` (T1, full)**, `completion_matches_resolution`, `ready_matches_resolution`, `held_unresolved`, **`outcome_immutable`**, `consumed_is_resolved` | done |
| non-vacuity (`ModelChecks.lean`) | `run_reachable` / `run_globalInv` (ask, answer, orderly end), `kill_reachable` (KILL mid-question), `run2_reachable` / `run2_globalInv` (grant delegation, ignore, forwardQ, admit, emit, observe, the three refusals, forward, resolveQ, reflect, STOP control): **all 23 rules fire on reachable states** where `GlobalInv` holds | done |
| `Actors` | who acts: `ActorStep` (a principal's own steps), `ProtoStep` (the engine's fixed rules); frame lemmas — counters (`ctr_other`), `P_in` (`PinSub`), Ready results (`ActorStep.ready`, `ProtoStep.ready`), queued messages by identity (`ActorStep.keepMsg`, `ProtoStep.keepMsg`) | done |
| `Safety` | `StepSafety` (valid, authorized sends and grants, authorized ends, finality, immutable outcomes, fin monotone), **`system_safety`**, `SafeRun`, **`runs_safe`** | done |
| `Agent` (T4) | `Req` (with `kill`, `spawn` with intent); validation `applyReq` = each rule's guard, `applyReq_actor`; **batch commit** (`applyReqs_chain`, `applyReqs_append_none`); `View` = the whole context `X` (no queue); `Program` (`t : View → Ctx × Req*`, `R_t`, `R_h`, `declared`/`accepts`/`h`, `h_e`/`t_H`/`μ`); `AgentStep` = `OutsideRequest` (non-agent, proposed id) / `intake` (non-agent) / `Internal` (proto, start, `Commit` with revision, `Handle`, `EngineHandle` in any receiving state, `EngineDefault`) — **no `world` bypass** | done |
| agent theorems | **`agent_refines_execution`**, **`agent_global_validity`**, `agent_runs_safe`; isolation: **`agent_effect_requires_transition`**, **`agent_input_requires_handler`**, **`agent_message_requires_handler`**, **`agent_consume_requires_transition`**; `view_queue_independent`, `transition_deterministic`, `commit_atomic`, `invalid_proposal_no_commit`, **`rest_no_commit`**, `state_follows_graph`, `commit_other`, `ended_no_commit`, `AgentStep.rev_le`; `default_never_invents_success`, `forwardQ_keeps_request`, `retry_creates_nothing`, `spawn_records_intent`, `intent_stable`; handling: `runH_steps_le`, `handling_terminates`, `Phi_restores`, `engine_handling_contract` | done |
| agent non-vacuity | `agent_run` (start, a commit creating a worker, engine handling), **`async_run`** (ask → rest while Live → user answers → reflect → resume on the Ready result → consume, `async_rests_while_waiting`, `async_resumes`, `async_run_valid`) | done |
| `Durability` (T6, abstract store) | `Pending` = (agent, revision, view, proposal), `CommitsPending`; `runtime_refines`, `recovery_preserves_validity`, `runtime_runs_safe`, **`stale_after_commit`** (no context assumption: covers context-preserving sends and ABA), `pending_commits_its_proposal`, `reexecution_preserves_identity`, `crash_transparent` | done |
| recovery non-vacuity | `crash_run`, `crash_run_valid`, `crash_run_no_duplicate` | done |
| `Progress` (T7, Lean part) | conditional enabledness (`completion_reflectable`, `queued_resolvable`, …); `ProtocolIdle` + `protocolIdle_no_pending`; **`EngineIdle` + `engine_idle_only_deferred`** | done; fairness, scheduling and starvation stay for TLA⁺ |
| `Authority` | **`sent_authorized`** (every newly queued message / control / observation was sent by a receiving principal with a valid ref for its target), **`end_authorized`** (an execution ends only by its own finish, its native ancestor's end, or a KILL with control authority) | done |
| `Uniformity` (T3) | `Sys.mapK` (relabel kinds), every do-function commutes, **`step_uniform`**, `reach_uniform` | done |
| `Expressiveness` (T8) | **`message_passing`**, **`dynamic_spawn`**, **`request_response`** (from any state), `await` / `awaitAll` with `*_rests` / `*_resumes` | done |
| `Concurrent` (T5, every size) | the concurrent engine over the abstract store: leases + epochs, snapshots, `CCommit` (compare-and-swap on the agent's view), crashes, expiries, idempotent dispatch; **`concurrent_refines`**, `concurrent_validity`, **`commit_is_evaluated`**, `stale_view_never_commits`, **`dispatch_committed`**, **`dispatch_at_most_once`**; runs `conc_run`, `arrival_keeps_evaluation_run`, `stale_abort_run` | done |
| `Liveness` (T7, every size) | `WeakFair`, `wf_leads_to`; **`completion_eventually_reflected`**, `eventref_eventually_settled`, **`intent_eventually_dispatched`**; scheduling: **`alternation_no_starvation`** (both sides) | done |
| review of `2bacf81` | per-execution leases + revision CAS (`concurrent_no_aba`); `independent_commit_keeps_view` (agents in parallel, no global lock); engine handling validates with `applyReqE` and settles its own failures (`applyReqsE_noNewReady`); `consume_not_twice`, `kill_not_twice`, `beginEnd_not_twice`; `consumes_valid` (awaitAll commits); `queued_eventref_leaves` (renamed: leaves the queue, not "resolved") | done |
| T7 on agent runs, SDK fencing | `undeclared_message_leaves` (weak fairness of the engine default); ended executions cannot act (`ended_requests_nothing`, `kill_not_twice`); worker-instance epochs are TLA⁺-level | done |
| review of `e9747fb` | Ending agents: declared messages get the engine default (`IsEnding`, `ending_not_blocked`); paper counts and scope limits fixed | done |
| TLA⁺ (T5, T7) | `tla/AbstractV24.tla`, `tla/DurableV24.tla`: leases + epochs + CAS on the view version, crashes, expiries, transactional outbox, idempotent provider, fenced worker reports, endless messages with alternation; **`Refines`**, `DispatchCommitted`, `OutboxCommitted`, `AtMostOnce`, `EndedClosed`, `FencedAfterEnd`; liveness `RequestsExecuted`, `Reflected`, `EventsHandled`, `Completes` — 3 runs, 1.26 M states, 5 reach witnesses, **13 / 13 mutations detected** | done (model-checked at the stated sizes) |
| mutation audit | `lean/mutations-model.sh`: 42 single-rule weakenings (23 execution, 13 agent/runtime, 6 concurrent/liveness); caught only if the mutated definition still builds and a *theorem* fails — **42 / 42 caught by proof** | done |
| v2.5 (semantics step 01) | M1 end value (`EndValue.lean`), M21 withdraw and KILL of an ended target (`Cancellation.lean`), M4 SendRefs in the view (`SendRefs.lean`), M5 concurrent handler commit (`CHCommit`, `handler_commit_is_evaluated`); every earlier theorem re-checked; `formal/execution/v2.5.md` | done |
| Core (semantics step 02) | `Entelia/Core/Core.lean`: Σ_Core, `CoreStep`, C1, C3–C9, M2 | done |
| mutation audit (v2.5) | **49 / 49 caught by proof** (7 new: end value ×3, withdraw ×3, handler commit) | done |
| TLA⁺ re-check (v2.5) | 3 / 3 runs, 5 / 5 reach witnesses, 13 / 13 mutations; models unchanged (no asks, values abstracted) | done |
| reference model (steps 04–05) | `reference/runtime/kernel` (the Lean definitions compiled; every operation proved to be a `Step`), driver, `agent:general` reference program, five scenario groups passing (`reference/scenarios`) | done |
| paper | `paper/entelia-model.tex` rewritten for v2.4: Part I the model, Part II the definitions as in Lean, Part III the theorems with Lean names, non-vacuity and mutation audit; updated for the review of `d307633` (14 pages, clean build). | done |
| retire earlier specs | the v2.1/v2.2 Lean files, their mutation scripts, `Checks.lean`, the v2.1 TLA⁺ models, `veil/` and the v2.1 paper sections are removed (git history keeps them) | done |

Agent layer: there is no catch-all step. An agent-system step is an outside principal's own request or intake, or an
internal step of the engine; the isolation theorems show no one acts as an agent.

Audit: all 1887 declarations of `Entelia.Model` / `Entelia.ModelChecks` depend only on `propext`, `Classical.choice`,
`Quot.sound` (checked with `Lean.collectAxioms` over the environment); no `sorry`. `lake build` builds
all Model files and `ModelChecks`.

Model refinements found while proving:
- the close delivers completions from each surviving owner's own `P_out` (duplicate-free), instead of from a list of
  held refs;
- the engine-default `resolveQ` rule resolves a queued EventRef without admitting it (core.md §3);
- from the review of `d307633` (counterexamples in the Lean agent layer, not changes to the design): `t` did not see
  `P` (no asynchronous resume) → `View`; `world` let anyone act as an agent → actor/protocol split; a Send that keeps
  the context could be committed twice → revisions; `admit` needed Active, so engine handling could not run in
  Stopped/Ending → *receives* in `Step`, Active in the agent/actor layer.

## 0.1 Review of `d307633` — plan (v2.5 of the agent layer)

The execution model stays as it is. The review found the agent layer weaker than core.md §8–§10; these items make the
Lean agent model say exactly `X = I × L × S × D × P`, `t : X → X × Req*`, `h`, and "every agent step goes through `t`,
`h` or a named engine rule". Terminology: there is no Promise; `P = P_out × P_in` is the **reference space** (the
agent's EffectRefs and EventRefs, read from the engine).

| # | Pri | Item | Change | Theorems | State |
|---|---|---|---|---|---|
| A1 | P0 | `t` reads the whole context | `View` = (id, life, ctx, `P_in`, `P_out` with Live/Ready results, next id), built from Σ, never stored; `t : View → Ctx × Req*`, `h : Event → View → Ctx` | `view_queue_independent`; a reflected result changes the view (`reflect_changes_view`) | done |
| A2 | P0 | no bypass of the program | `world` replaced by `ext`: only a non-agent principal's own steps (`ActorStep`) and the engine's protocol rules (`ProtoStep`: join, reflect, observe, control, ignore of non-messages, finish, native end); agents get `kill` as a request | `agent_effect_requires_transition`, `agent_input_requires_handler`, `agent_consume_requires_transition` | done |
| A3 | P0 | engine handling in every receiving state; default policy | `admit` guard weakened to *receives* in `Step` (the Active-only restriction moves to the actor and handler rules); `engineHandle` needs only *receives*; `engineDefault`: an undeclared message with an EventRef is forwarded to the parent, or resolved **Failed** if that is impossible; one without is ignored | default policy theorems; `engineHandle` in Stopped/Ending in a run | done |
| A4 | P0 | stale proposals | per-agent commit revision `rev`; a pending proposal stores (agent, revision, view, proposal); commit needs the same revision and view; every commit increments the revision | `stale_pending_rejected` (no `t(c) ≠ c` assumption: covers a Send that keeps the context, and ABA), `rev_monotone`, `pending_commits_its_proposal` | done |
| A5 | P1 | request identity | an outside principal's request carries its proposed id `n`; accepted only if `n = ctr p` | `retry_creates_nothing` | done |
| A6 | P1 | origin and forward | origin of an event = the owner of its EventRef (derived, no new field); `forwardQ` keeps EventRef, body and origin; `forward` from `P_in` moves only the EventRef | `forwardQ_preserves_request` | done |
| A7 | P1 | native intent | a native execution is created with its intent (operation and arguments, abstract `V`), recorded in Σ and never changed | `native_intent_recorded`, `intent_immutable` | done |
| A8 | P1 | idle | `ProtocolIdle` (today's `Idle`) vs `EngineIdle` (no internal agent-system step); deferral is the program's `accepts` | `engine_idle_only_deferred` | done |
| A9 | P1 | async resume run | request → rest → completion → reflect → resume → consume, one concrete agent | `async_resume_run` and its `GlobalInv` | done |
| A10 | P1 | naming and paper | `PStat` → `EStat` (EffectRef state); paper: T4 contract, T6 "abstract-store recovery", "conditional enabledness", the two idles, `SystemSafety` vs `GlobalInv` | — | done |
| — | P2 | T5, T8 | TLA⁺ refinement; general expressiveness | later | later |

## 2. Design — now in `core.md` v2.4

The design reviewed in this note is written up as [`core.md`](execution/core.md) v2.4, which is the reference from now on. Its
sections:
- §1 two worlds and five layers;
- §2 executions and identity;
- §3 effects, events, refs and atomic operations;
- §4 conservation;
- §5 authority;
- §6 lifecycle, ending, failure, KILL;
- §7 global validity and ACID;
- §8 the agent model;
- §9 event handling;
- §10 waiting and scheduling;
- §11 axioms;
- §12 the guarantee scope;
- §13 the theorems T1–T8;
- §14 what v2.4 removed.

The full review notes are kept in the scratchpad copy `STATUS-before-plan.md`.

### 2.1 How the design got here

Each step removed a concept:

| Step | Proposal | Removed |
|---|---|---|
| v2.3 | frames move into engine control state; the handler becomes the engine's | frame as part of X; user-written `h` |
| review of v2.3 | duty separate from frame; no core LIFO | frame owning duties; strict stack |
| two state spaces | `M = S_A + S_A × S_H`; handling keeps the business state | the stack (handling doesn't nest) |
| atomic handling | `Φ = Return ∘ t_H* ∘ h`: pure, terminating, no waiting; one commit | the handling mode itself |
| EffectRef / EventRef | interactions as resources; the EventRef is linear | callback, duty and reply-execution objects |
| handling graph | `G_H` is a common subgraph with entry/return contracts | a special handling executor |
| no external dependency | engine handling never waits; waiting work moves to the agent | waiting in engine space |
| pair rules | every effect creates a pair; events carry an EventRef only optionally | special cases for callbacks and sends |
| atomic creation | a ref is created, moved or destroyed only as part of one interaction operation | the Pending and Transferring phases; ref GC |
| global validity | atomic boundaries derived from the system invariant | arbitrary transaction boundaries |
| execution interaction model | agent and native worker share one external semantics | a separate worker protocol; the agent as the top concept |
| layered framing | goal → persistent store → engine → execution model → agent model; ACID; resume and recovery derived | resume and recovery as separate features |

The guiding rule: **if a combination of existing concepts gives the same observable behaviour, don't make it a core
object.** But keep what safety needs, even where a program could express it: authority, atomicity, execution
identity, lifecycle and persistence.


---

## 3. Verification plan (v2.4)

**Current goal:** finish the formal verification of the v2.4 model in Lean, and rewrite the paper on the clean model.

### 3.1 Scope

| Theorem (core.md §13) | Where | In this goal |
|---|---|---|
| T1 Global Validity | Lean, execution model | yes |
| T2 Resource Conservation | Lean, execution model | yes |
| T3 Execution Uniformity | Lean (agents and workers use the same rules) | yes |
| T4 Agent Refinement | Lean, agent model | yes |
| T6 Recovery Safety | Lean, over an abstract store (crash = drop volatile state) | yes |
| T7 Conditional Progress | Lean: rest/idle/enabledness lemmas; fairness-based progress in TLA+ | the Lean part |
| T5 Durable Refinement | Lean `Concurrent.lean` (every size) + TLA+ `DurableV24` (lower level, bounded) | done |
| T8 Expressiveness | Lean, after the safety core | after this goal |

The paper is rewritten from core.md v2.4. Its theorem statements cite the Lean names.

### 3.2 Modelling decisions for Lean

These are fixed before writing code; each is consistent with core.md.

1. **Identity.**
   - `ExecId = ⟨user, path⟩`. The execution created by interaction `(p, n)` is `p`'s path extended by `n` (a root's
     path is `[n]`).
   - The parent is computed from the id, never stored.
   - The creation EventRef of execution `e` is the interaction `(parent e, last e)`; its location is a flag
     `holdsOwn` on `e`'s record.
2. **Interactions.** `IxId = (owner : Principal, n : ℕ)`, with per-principal counters `ctr`. The EffectRef of `u` can
   only be at `u.owner`.
3. **Users.** A `join` rule creates them. A user has a `Box` (queue, `P_in`, `P_out`) and no lifecycle.
4. **Boxes.**
   - `Box = {inbox : List Event, pin : List IxId, pout : List (IxId × PStat)}`;
   - `PStat = live (data?) | ready (outcome, value?)`.
5. **Events.**
   - `EvId = msg n | comp u`: message ids come from a global counter, and a completion is identified by its
     interaction (at most one per interaction).
   - `Kind = message | control c | observation | completion o`.
   - `about? : IxId`, `ref? : IxId` (the EventRef carried).
6. **Authority.** `grants : List (holder, target, right)`, with `right ∈ {msg, ctl}`. Rights to an execution also
   come from its live creation EffectRef. A new execution is granted `msg` to its parent.
7. **Ghost state.** `fin : List IxId`, the finished interactions (`z(u)`). It is a proof device and changes no
   behaviour.
8. **Executions as black boxes (stage 1).** Any principal may request any operation; the rule guards are the engine's
   validation. An invalid or unauthorised request has no step — the "refused" case. Agents and workers use the same
   rules: T3 holds by construction, and stage 2 shows agents issue only these requests.
9. **Closing executions.**
   - One function `closeSubtree σ root o` serves KILL (`o = cancelled`) and a worker's final end (`o` = its outcome).
   - It is defined over the list of existing executions.
   - It does three things:
     - ends the subtree, emptying its boxes;
     - resolves the EventRefs it held or had queued (Cancelled; the root's creation ref gets `o`);
     - finishes the interactions it requested, revoking their EventRefs everywhere (removed from `pin`, stripped from
       queued events).
10. **Conservation, counted on the actual state.**
    - For a created `u`, exactly one location holds it: a `pin` entry, a creation flag, a queued event carrying it, a
      completion event about it, a Ready entry, or `fin`.
    - `pin` and `pout` have no duplicates, and event ids are distinct per queue. With that, "exactly one location"
      is the count `r + c + d + z = 1`.
    - EffectRef counts are separate statements: a live entry exists in `pout` of `u.owner` exactly when the location
      is r or c; a Ready entry exactly when it is d. This is not a phase enum: every location is read from queues,
      boxes and records.
11. **Step-relation properties.**
    - Properties relating the state before and after — authority at commit, no reopening, outcome immutability,
      finality, attenuation — are theorems about `Step` and `Reach`, not state invariants.
    - `fin` and the counters are the ghost history they need.

### 3.3 The atomic rules (`Step`)

Requester classes:
- `Active p` — a user, or an execution whose life is Active;
- `Handling p` — a user, or an execution not Ended;
- `Computing p` — a user, or an execution Active or Ending.

`Receives t` — the target exists and is not Ended.

| Rule | Guard | Atomic effect |
|---|---|---|
| `join n` | user `n` absent | user `n` with an empty box |
| `spawn p k` (agent or native) | `Active p` | new execution `child(p, n)`, Active, with `holdsOwn`; `(u, live)` in `p.pout`; grant `msg` child→p; `ctr p + 1` |
| `ask p t` | `Active p`, `Can p t msg`, `Receives t` | `(u, live)` in `p.pout`; message event with `ref = u` into `t`'s queue |
| `askFail p t` | `Active p`, `Can p t msg`, `¬Receives t` | `(u, ready failed)` in `p.pout` |
| `send p t k` (message or control) | `Active p`, `Can p t (msg/ctl)`, `Receives t` | event without ref into `t`'s queue; `u` into `fin` |
| `sendFail p t k` | same, but `¬Receives t` | `(u, ready failed)` in `p.pout` |
| `grant p q t r` | `Handling p`, `Can p t r` | `(q, t, r)` into `grants` |
| `forward p u t` | `Handling p`, `u ∈ p.pin`, `Can p t msg`, `Receives t` | `u` out of `p.pin`; event with `ref = u` into `t`'s queue; own pair `v` into `fin` |
| `forwardFail p u t` | same, but `¬Receives t` | `u` stays; `(v, ready failed)` in `p.pout` |
| `forwardQ p e t` (engine default) | `Handling p`, `e` in `p`'s queue with `ref = u`, `Can p t msg`, `Receives t` | `e` out of `p`'s queue; event with `ref = u` into `t`'s queue (one commit) |
| `resolveQ p e o` (engine default) | `Handling p`; `e` a message in `p`'s queue with `ref = u` | `e` out; completion of `u` with `o` (Failed when a default forward can't be registered, Rejected when the receiver may not take it in); own pair into `fin` |
| `resolve p u o` | `Handling p`, `u ∈ p.pin` | `u` out of `p.pin`; completion `comp u` into `u.owner`'s queue (or `u` into `fin` if the owner can't receive); own pair into `fin` |
| `emit p u` (observation) | `Handling p`, `p` holds `R_u` (in `pin` or as creation ref), `Receives u.owner` | observation about `u` into `u.owner`'s queue |
| `admit p e` | `Active p`, `e` a message in `p`'s queue | `e` out; `ref` (if any) into `p.pin` |
| `ignore p e` | `Handling p`; `e` a message without ref, an observation about a non-live interaction, or a non-applicable control | `e` out |
| `reflect p e` | `Handling p`; `e = comp u` in `p`'s queue; `(u, live)` in `p.pout` | `e` out; `(u, live)` → `(u, ready o v)` |
| `observe p e` | `Handling p`; `e` an observation about `u`; `(u, live)` in `p.pout` | `e` out; the live data updated |
| `consume p u` | `Computing p`; `(u, ready)` in `p.pout` | the entry out; `u` into `fin` |
| `control p e` | `e` a control in `p`'s queue that applies to `p`'s life | `e` out; the life changed |
| `beginEnd p o` | `p` an execution, Active | life := Ending `o` |
| `finish p` | life = Ending `o`; `pout = []`, `pin = []`; no queued event with a ref | life := Ended `o`; box emptied; creation ref resolved with `o` (completion to the parent, or `fin`) |
| `kill p b` | `Can p b ctl`; `b` not Ended | `closeSubtree b cancelled` |
| `nativeEnd e o` | `e` native, not Ended | `closeSubtree e o` |

`u`, `v` are fresh: `(p, ctr p)` and the next. `Can p t r` means `p` holds `t`'s live creation EffectRef, or a grant
`(p, t, r)`.

### 3.4 The global invariant and the theorems

`GlobalInv σ = IdentityIntegrity ∧ ResourceConservation ∧ AuthorityIntegrity ∧ CausalConsistency ∧
LifecycleConsistency ∧ ContextIntegrity`.

| Component | State invariant (part of `GlobalInv`) | Step theorems |
|---|---|---|
| Identity | executions in `execs` exactly; a live execution's parent exists (or is a user that joined); every id mentioned is below its owner's counter; message ids below `evN` and distinct per queue | `execution_id_unique`, `interaction_id_fresh`, `event_id_unique`, `parent_immutable`, `rooted_hierarchy`, `identity_no_resurrection` |
| Conservation | one location per created `u`; nodup; EffectRef counts; no location for uncreated `u` | `pair_creation_atomic`, `effect_ref_unique`, `event_ref_unique`, `forward_preserves_resource`, `resolution_is_atomic`, `completion_reflection_exact`, `consumption_is_atomic`, `failed_transfer_preserves_resource`, `resolved_never_reopens`, `kill_preserves_conservation`, `resource_conservation` |
| Authority | every grant's target existed; a control event in a queue came from an authorised sender (ghost-free via the guard) | `send_authorized`, `resolve_authorized`, `forward_authorized`, `delegation_attenuates`, `control_authorized`, `revoked_ref_unusable`, `completion_authenticated`, `observation_authenticated` |
| Causality | a completion about `u` exists only after `R_u` was resolved (by conservation); observations only while live | `execution_requires_intent`, `logical_execution_at_most_once`, `completion_matches_invocation`, `event_consumed_at_most_once`, `outcome_immutable` |
| Lifecycle | an Ended execution has an empty box and no creation ref; a non-Ended execution holds its creation ref (`Open(v) ⇒ #CreationRef(v) = 1`) and its requester's EffectRef for it is live; descendants of an Ended execution are Ended | `lifecycle_transition_valid`, `stopped_no_new_work`, `stopped_handles_protocol`, `ending_no_new_work`, `orderly_end_resources_closed`, `end_resolves_creation_ref`, `ended_is_final`, `ended_no_new_effects`, `kill_closes_subtree`, `kill_revokes_authority`, `late_result_cannot_reopen` |
| Context | — | `enqueue_preserves_context`, `local_computation_isolated`, `unrelated_state_preserved`, `queue_suffix_preserved` (stage 2, on agent contexts) |

Top theorems:
- `init_valid : GlobalInv init`;
- `step_preserves : GlobalInv σ → Step σ σ' → GlobalInv σ'`;
- `global_validity : Reach init σ → GlobalInv σ` (T1).

### 3.5 Stage 2 — the agent model (Lean)

- **The agent system** is the execution system plus, for each agent:
  - a context `X = I × L × S × D × P` and a program `(G_A, t, declared handlers, G_H with t_H and μ)`;
  - its `P` is the projection of the engine's box, so no duplicate ref storage needs a consistency proof.
- **Agent steps:**
  - **`commit`:** `t : X → X × Req*` returns a new context and an explicit list of requests (core.md §8), so a sending
    transition is never mistaken for an idle one, and `Rest_T(x) ⟺ t(x) = (x, [])`. The engine validates all of them and commits
    the context with every request as one step, or nothing.
  - **Engine reflection:** fixed rules for completion, observation and control.
  - **Declared handling:** `admit` along `R_h`.
  - **Engine handling `Φ_e`:** one step; its `t_H*` run ends by the measure; S is restored; only allowed requests.
- **Refinement:** the projection `α` keeps only the execution state, and every agent step maps to `ExecStep*`
  (`agent_refines_execution`). So T1–T3 carry over (`agent_global_validity`).
- **Agent theorems:**
  - `transition_deterministic`, `transition_queue_independent`, `handler_creates_no_effect`,
    `transition_cannot_mint_ref`, `invalid_proposal_no_commit`;
  - `single_execution_head`, `transition_follows_graph`, `handler_follows_graph`, `committed_state_is_business_state`;
  - `handling_terminates` (evaluation) separately from `handling_commit_preserves` (commit), `handling_restores_state`, `handling_no_external_dependency`, `handling_effects_allowed`,
    `handling_atomic_commit`;
  - `enqueue_preserves_context`, `queue_suffix_preserved`.

### 3.6 Stage 2b — durability and recovery over an abstract store (Lean)

- **Runtime state:** `Runtime = Persistent × Volatile`, with `Σ = Decode(Persistent)`.
- **Volatile:** uncommitted proposals, handling positions, worker instances.
- **Crash:** `Crash(p, v) = (p, ⊥)`.
- **Store theorems:**
  - `crash_preserves_committed_state`, `recovery_preserves_validity`, `recovery_idempotent`, `resume_from_last_commit`;
  - `reexecution_preserves_identity` (the same `x` and program version give the same request ids);
  - `recovery_no_duplicate_commit`, `recovery_no_lost_intent`.
- **The trace claim** `π(Traces_runtime) ⊆ Traces_exec` (T6), and its conditional strengthening under the same
  inputs in the same order.
- **Out of this goal:** worker delivery vs consumption commit, and fencing. Both are modelled here as rules of the
  runtime, while their concurrency proofs belong to T5 (TLA+).

### 3.7 Stage 2c — waiting and progress (Lean part of T7)

- `Rest_T` vs `Idle_E`:
  - `idle_iff_no_internal_progress`;
  - `rest_does_not_block_input`;
  - `new_input_enables_evaluation`;
  - `deferred_event_nonblocking`.
- **Enabledness of every engine rule** under its guard.
- Fairness-conditional progress (`◇Reflected` etc.) is stated, and proved in TLA+ later.

### 3.8 Acceptance criteria (each checked before the goal is called done)

1. `GlobalInv` is never assumed; no `Step` rule has `GlobalInv σ'` (or a piece of it) as a guard.
2. Conservation is defined on actual locations and counts, not on a phase enum.
3. Invalid computations and unauthorised requests are modelled (they have no step), and there are `#guard` checks
   that they are refused.
4. **Non-vacuity:**
   - a reachable run performs join → spawn → ask → admit → resolve → reflect → consume → beginEnd → finish;
   - another performs forward, kill, nativeEnd;
   - these are shown as `Reach` theorems and concrete `#guard` runs;
   - every rule is enabled in some reachable state.
5. No hidden assumptions about `Ω`: no rule assumes an outside success or an outside end.
6. No `sorry`; an axiom audit with the plugin's `lean-check.sh` (only `propext`, `Classical.choice`, `Quot.sound`).
7. A mutation suite: each guard, and each atomic part of each rule, is removed in turn, and a theorem must fail.
8. The scope of each claim is stated: what Lean proves, what TLA+ will prove, what is the provider's contract.

### 3.9 Files (`formal/lean/Entelia/Model/`)

| File | Content |
|---|---|
| `Types.lean` | ids, principals, outcomes, life, events, refs, boxes, records, the system state |
| `Ops.lean` | box access and update, fresh ids, `closeSubtree` |
| `Semantics.lean` | `Can`, `Receives`, `Step` (3.3), `init`, `Reach` |
| `Frame.lean` | how each primitive changes boxes, locations and counters (the compositional lemmas) |
| `Identity.lean`, `Conservation.lean`, `Authority.lean`, `Causality.lean`, `Lifecycle.lean` | the components of 3.4 |
| `GlobalValidity.lean` | `init_valid`, `step_preserves`, `global_validity`, non-vacuity theorems |
| `Agent/Core.lean`, `Agent/Handling.lean`, `Agent/Properties.lean`, `Agent/Refinement.lean` | stage 2 |
| `Durable/Store.lean`, `Durable/Recovery.lean` | stage 2b |
| `Progress.lean` | stage 2c |

### 3.10 Milestones

| # | Milestone | Done when |
|---|---|---|
| M1 | `Types`, `Ops`, `Semantics`, `Checks` | it builds; `#guard` normal runs and refusals pass |
| M2 | Identity | invariant and step theorems proved |
| M3 | Conservation | `resource_conservation` with the EffectRef counts, KILL and the failure paths |
| M4 | Authority, Causality, Lifecycle | all 3.4 theorems |
| M5 | Global validity | T1 and the non-vacuity theorems |
| M6 | Agent model | T4: refinement, handling contracts, agent theorems |
| M7 | Durability | T6 over the abstract store |
| M8 | Progress | the Lean part of T7 |
| M9 | Audit | `lean-check.sh` clean; mutation suite; acceptance criteria 1–8 checked |
| M10 | Paper | rewritten from core.md v2.4 (Part I model, Part II definitions as in Lean, Part III theorems with Lean names); builds; old v2.x material removed |
| M11 | Docs | README, `property-map.md`, the lean README, `docs/guarantees.md`, `docs/plans/0.0.2-formal.md`; earlier specs removed |
| M12 | Commit | push to `0.0.2-dev`, with your go-ahead (never to `main`) |

After this goal:
- **T5 in TLA+:** `DurableV24` refinement, CAS commits, fencing, worker delivery, fairness-based progress.
- **T8:** expressiveness in Lean.
