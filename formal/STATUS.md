# Formal verification — working status (temporary)

Working note for the 0.0.2 verification. Delete once the work is committed and the README and property map are
updated.

Branch `0.0.2-dev`. Last pushed commit: `786d614` (v2.1 account). **Nothing from v2.2 onward is committed yet.**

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
| `Agent` (T4) | `Req`; validation `applyReq` = exactly each rule's guard; **batch commit** `applyReqs` (all or nothing: `applyReqs_append_none`, `applyReqs_append`); `Program` (`t : X → X × Req*`, `R_t`, `R_h`, declared `h`, engine handling `h_e`/`t_H`/`μ`); `runH`, `Phi`; `AgentStep` (world, start, commit, handle, engineHandle) | done |
| agent theorems | **`agent_refines_execution`**, **`agent_global_validity`** (T4 → T1); `applyReq_step`, `applyReqs_reach`; `transition_deterministic`, `proposal_queue_independent`, `commit_atomic`, `invalid_proposal_no_commit`, `transition_follows_graph`, **`state_follows_graph`** (every step: S stays, or moves along `R_t` / `R_h`), `commit_other_ctx`, `ended_no_commit`, **`rest_commit_noop`** (rest is a fixpoint), `handler_creates_no_effect`, `applyReq_resolve_held` / `applyReq_forward_held` (no minted ref), `applyReq_authorized`; handling: `runH_steps_le` (**guaranteed return** within `μ`), `handling_terminates`, `Phi_restores` (**state restoration**), `engine_handling_contract` | done |
| agent non-vacuity | `prog` (a concrete program), `agent_run : AReach prog init a6` (start, a commit that creates a worker, engine handling of the worker's question), `agent_run_valid`, `agent_rests` | done |
| `Durability` (T6) | `Runtime = Persistent × Volatile`, `Pending`, `crash`, `RStep` (eval, commit, atomic, crash); `crash_preserves_committed_state`, `recovery_idempotent`, `crash_loses_only_volatile`, **`runtime_refines`** (π(Traces_runtime) ⊆ Traces_agent ⊆ Traces_exec), **`recovery_preserves_validity`**, `reexecution_preserves_identity`, **`crash_transparent`**, `stale_proposal_rejected` (no duplicate commit) | done |
| recovery non-vacuity | `crash_run`: evaluate, crash, re-evaluate, commit reaches the crash-free state `a4`; `crash_run_valid` | done |
| `Progress` (T7, Lean part) | `completion_reflectable` (uses the invariant), `held_resolvable`, `queued_resolvable`, `ready_consumable`, `ending_finishable`, `deferred_event_nonblocking`, `rest_does_not_block_input`, `new_input_enables_handling`; `Idle`, **`idle_no_pending`** | done; fairness-conditional progress stays for TLA+ (T5) |
| `Authority` | **`sent_authorized`** (every newly queued message / control / observation was sent by a receiving principal with a valid ref for its target), **`end_authorized`** (an execution ends only by its own finish, its native ancestor's end, or a KILL with control authority) | done |
| mutation audit | `lean/mutations-model.sh`: 23 single-rule weakenings; a mutant counts as caught only if its rules build and a *theorem* fails (caught by a run only, or an invalid mutant, is reported separately) — **23 / 23 caught by proof** | done |
| paper | `paper/entelia-model.tex` rewritten for v2.4: Part I the model, Part II the definitions as in Lean, Part III the theorems with Lean names, non-vacuity and mutation audit; 12 pages, clean build. The v2.1 sections are kept in `paper/sections/v2.1/` | done |
| retire v2.2 Lean files | `Core`, `Properties`, `Exec`, `System*`, `Checks`, `mutations*.sh` (old) | to decide (still in the tree; `SystemProps` no longer compiles and is out of the root import) |

Modelling note (agent layer): the `world` agent step allows any execution step that leaves the contexts alone. This
over-approximates (it also lets an agent's events be admitted without its handler), so validity results are, if
anything, stronger; the isolation properties are stated about `commit`, `handle` and `engineHandle`.

Audit: all 1573 declarations of `Entelia.Model` / `Entelia.ModelChecks` depend only on `propext`, `Classical.choice`,
`Quot.sound` (checked with `Lean.collectAxioms` over the environment); no `sorry`. `lake build` builds
all Model files and `ModelChecks`. `Entelia.lean` no longer imports the v2.2 `SystemProps` (it no longer compiles);
the other v2.2 files stay until they are retired.

Model refinements found while proving:
- the close delivers completions from each surviving owner's own `P_out` (duplicate-free), instead of from a list of
  held refs;
- the engine-default `resolveQ` rule resolves a queued EventRef without admitting it (core.md §3).

## 1. Where we were (v2.2, Lean)

All files below build with no `sorry`, except where marked.

| File | Content | State |
|---|---|---|
| `Core.lean` | agent model v2.2: ValidT, ValidH, Step (with `refuse`), engine (tbar/hbar, turns) | done |
| `Properties.lean` | observation integrity both ways, quiet handler, at-most-once discharge, duty conservation, memo soundness (idle = fixpoint), turns, enabledness | done |
| `Exec.lean`, `Checks.lean` | decidable validity proved equal to the model's; 47 `#guard` scenarios (the review's counterexamples are refused) | done |
| `System.lean` | system rules v2.2 (22 rules) and the fixes below | done |
| `SystemLocal.lean` | every agent evolves only by its own program (`local_reach`) | done |
| `SystemInv.lean` | `Inv0` (below) | done |
| `SystemComp.lean` | completion correlation (below) | done |
| `SystemDuty.lean` | one holder per open question | primitives and `transfer` lemma done; per-rule cases **paused** (superseded by section 2) |
| `SystemProps.lean` | old v2.1, does not compile | to rewrite |

`Inv0` covers, for every reachable system:
- the identity tree: paths, parents, ag/nat disjoint, roots below their counters;
- event identity: every queue's ids are distinct and below `evNext`;
- control authority: a queued control comes from an ancestor;
- completions carry no duty;
- refusals are made only at ended agents or settled natives;
- awaiting implies running.

Completion correlation (`compInv_reachable`):
- an open child means its promise is live, the request was executed, and no completion is queued;
- a queued completion is unique, its promise live, its execution closed;
- an executed live request of a running agent has an open child or a queued completion — none is lost.

Model fixes found by the proofs (in `System.lean`; most disappear in v2.4 (core.md §14)):
1. An ask needs a running reply execution that is not already awaiting an answer.
2. `cancel` closes the question.
3. Duties go only to executions that can hold one.
4. A reply execution is completed only by an answer; a plain send can't forge one. User sends need an accepting
   target.
5. Refusals happen once per duty.
6. A native answers or rejects only while running.

Not yet updated:
- Mutation suites: `mutations.sh` needs a rerun; `mutations-system.sh` is still v2.1.
- Veil, TLA+, the paper, `property-map.md` and the READMEs are still v2.1.


---

## 2. Design — now in `core.md` v2.4

The design reviewed in this note is written up as [`core.md`](core.md) v2.4, which is the reference from now on. Its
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
| T5 Durable Refinement | TLA+ (`DurableEngine` refines the execution model; serializability, fencing) | after this goal |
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
| `Frame.lean` | how each primitive changes boxes, locations and counters (the compositional lemmas, reusing the v2.2 technique) |
| `Identity.lean`, `Conservation.lean`, `Authority.lean`, `Causality.lean`, `Lifecycle.lean` | the components of 3.4 |
| `GlobalValidity.lean` | `init_valid`, `step_preserves`, `global_validity`, non-vacuity theorems |
| `Agent/Core.lean`, `Agent/Handling.lean`, `Agent/Properties.lean`, `Agent/Refinement.lean` | stage 2 |
| `Durable/Store.lean`, `Durable/Recovery.lean` | stage 2b |
| `Progress.lean` | stage 2c |
| `Checks.lean` (not a module) | `#guard` scenarios: normal runs, refusals, KILL, nativeEnd, failure paths |

The v2.2 files (`Core`, `Properties`, `Exec`, `System*`, `Checks`) stay until the Model files cover them, then they
are removed with their mutation scripts.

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
| M11 | Docs | README, `property-map.md`, the lean README, `docs/guarantees.md`, `docs/plans/0.0.2-formal.md`; v2.2 Lean files retired |
| M12 | Commit | push to `0.0.2-dev`, with your go-ahead (never to `main`) |

After this goal:
- **T5 in TLA+:** `DurableEngine` refinement, serializability, fencing, worker delivery, fairness-based progress.
- **T8:** expressiveness in Lean.
