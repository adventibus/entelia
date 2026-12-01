# Property map — core model v2.4

One row per property of [`core.md`](execution/core.md) v2.4: the Lean theorem that proves it (every program, every run) and a
planted mutation of `lean/mutations-model.sh` that a theorem catches. Grades: `PROVED` (Lean, every program and size) ·
`MODEL_CHECKED` (TLC, at the sizes in `tla/DurableV24.matrix`) · `OPEN`.

| Property (core.md) | Lean | Grade | Broken by (mutation) |
|---|---|---|---|
| global validity (§7, T1) — state | `global_validity_full`, `structural_validity`, `inv_step`, `causal_step` | PROVED | every mutation below |
| system safety (§7, T1) — steps | `system_safety`, `runs_safe`, `agent_runs_safe`, `runtime_runs_safe` | PROVED | authority, lifecycle and causality mutations |
| conservation (§4, T2) | `resource_conservation`, `effect_ref_correspondence` | PROVED | ask: no EffectRef; fail: pair left open; forward: EventRef copied; resolve: EventRef kept; resolve: no completion; consume: not finished; close: requests not revoked |
| every effect creates a pair (§3) | conservation over `send`, `grant`, `emit` (own pair finished) | PROVED | send / grant: own pair not finished |
| authority (§5) | `sent_authorized`, `grants_authorized`, `applyReq_authorized` | PROVED | ask / send / forward: no authority; emit / forward: ref not held; grant: amplification |
| lifecycle authority (§6) | `end_authorized` | PROVED | kill: no authority |
| ended has no authority (§6) | `ended_requests_nothing`, `ended_final`, `ended_no_commit` | PROVED | spawn: by an ended requester |
| orderly end (§6) | `inv_finish` (Shape: an ended execution holds nothing) | PROVED | finish: requests still open; finish: EventRefs still held |
| controls (§6) | `inv_control`, `Control.apply_not_ended` | PROVED | control: any lifecycle move |
| children never outlive parent (§6) | `parent_open`, `close_ends_subtree` | PROVED | close: requests not revoked |
| causality (§7) | `completion_matches_resolution`, `ready_matches_resolution`, `held_unresolved`, `outcome_immutable`, `consumed_is_resolved` | PROVED | resolve / finish: wrong outcome recorded; reflect: value dropped |
| execution uniformity (T3) | `step_uniform`, `reach_uniform` | PROVED | — |
| agent refinement, batch commit (§8, T4) | `agent_global_validity`, `applyReq_actor`, `applyReqs_chain`, `applyReqs_append_none`, `commit_atomic`, `invalid_proposal_no_commit` | PROVED | (any rule mutation, through refinement) |
| `t` sees the whole context, never the queue (§8) | `View`, `view_queue_independent`, `async_resumes` | PROVED | — |
| no bypass: output isolation (§8) | `agent_effect_requires_transition` | PROVED | agent: acts as an outside principal |
| no bypass: input isolation (§8, §9) | `agent_input_requires_handler`, `agent_message_requires_handler` | PROVED | intake: by an agent; protocol: drops a message queued at an agent |
| results consumed only by `t` (§8) | `agent_consume_requires_transition` | PROVED | — |
| rest is a fixpoint (§10) | `rest_no_commit` | PROVED | commit: a resting transition commits |
| agent contract (§8) | `transition_deterministic`, `state_follows_graph`, `commit_other`, `ended_no_commit` | PROVED | — |
| engine handling (§9) | `runH_steps_le`, `Phi_restores`, `engine_handling_contract`; runs in any receiving state | PROVED | engine handling: a request that may wait; S not restored |
| engine handling settles its own failures (§9) | `applyReqE`, `applyReqsE_noNewReady`, `applyReqsE_keep` | PROVED | engine handling leaves a failed send / forward to the transition |
| retried SDK calls (§2) | `retry_creates_nothing`, `consume_not_twice`, `kill_not_twice`, `beginEnd_not_twice` | PROVED | outside request: id not checked |
| engine defaults (§9) | `default_never_invents_success`, `forwardQ_keeps_request` | PROVED | default: invents a success |
| idempotent request ids (§2) | `retry_creates_nothing` | PROVED | outside request: id not checked |
| native intent recorded (§3) | `spawn_records_intent`, `intent_stable` | PROVED | — |
| recovery over an abstract store (§7, T6) | `runtime_refines`, `recovery_preserves_validity`, `pending_commits_its_proposal`, `stale_after_commit`, `crash_transparent` | PROVED | commit: revision not moved; pending: commits on another revision / view |
| waiting, conditional enabledness (§10, T7 Lean part) | `completion_reflectable`, `queued_resolvable`, `deferred_event_nonblocking`, `protocolIdle_no_pending`, `engine_idle_only_deferred` | PROVED | — |
| durable concurrent refinement (T5), every size | `concurrent_refines`, `concurrent_validity`, `commit_is_evaluated`, `stale_view_never_commits`, `concurrent_no_aba`, `independent_commit_keeps_view`, `dispatch_committed`, `dispatch_at_most_once` | PROVED | concurrent commit without CAS; provider not idempotent; dispatch of an uncommitted intent |
| durable concurrent refinement (T5), lower level | TLA⁺ `Refines`, `DispatchCommitted`, `OutboxCommitted`, `AtMostOnce`, `EndedClosed`, `FencedAfterEnd` | MODEL_CHECKED | no CAS; non-idempotent provider; dispatch before commit; intents outside the commit; KILL without revocation; unfenced late report; handler takes a missing message |
| fair progress (T7), every size | `wf_leads_to`, `completion_eventually_reflected`, `queued_eventref_leaves`, `intent_eventually_dispatched`, `alternation_no_starvation` | PROVED (under weak fairness) | reflect leaves the completion queued; scheduler without alternation |
| fair progress (T7), lower level | TLA⁺ `RequestsExecuted`, `Reflected`, `EventsHandled`, `Completes` | MODEL_CHECKED | unfair provider; unfair reflection; no transactional outbox; end keeps messages; no alternation |
| expressiveness (T8) | `message_passing`, `dynamic_spawn`, `request_response`, `await_rests` / `await_resumes`, `awaitAll_rests` / `awaitAll_resumes` | PROVED | — |
