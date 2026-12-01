# Property map — core model v2.4

One row per property of [`core.md`](core.md) v2.4: the Lean theorem that proves it (every program, every run) and a
planted mutation of `lean/mutations-model.sh` that a theorem catches. Grades: `PROVED` (Lean) · `BY CONSTRUCTION` ·
`OPEN`.

| Property (core.md) | Lean | Grade | Broken by (mutation) |
|---|---|---|---|
| global validity (§7, T1) | `global_validity_full`, `structural_validity`, `inv_step`, `causal_step` | PROVED | every mutation below |
| conservation (§4, T2) | `resource_conservation`, `effect_ref_correspondence` | PROVED | ask: no EffectRef; fail: pair left open; forward: EventRef copied; resolve: EventRef kept; resolve: no completion; consume: not finished; close: requests not revoked |
| every effect creates a pair (§3) | conservation over `send`, `grant`, `emit` (own pair finished) | PROVED | send / grant: own pair not finished |
| authority (§5) | `sent_authorized`, `grants_authorized`, `applyReq_authorized` | PROVED | ask / send / forward: no authority; emit / forward: ref not held; grant: amplification |
| lifecycle authority (§6) | `end_authorized` | PROVED | kill: no authority |
| ended has no authority (§6) | `ended_requests_nothing`, `ended_final`, `ended_no_commit` | PROVED | spawn: by an ended requester |
| orderly end (§6) | `inv_finish` (Shape: an ended execution holds nothing) | PROVED | finish: requests still open; finish: EventRefs still held |
| controls (§6) | `inv_control`, `Control.apply_not_ended` | PROVED | control: any lifecycle move |
| children never outlive parent (§6) | `parent_open`, `close_ends_subtree` | PROVED | close: requests not revoked |
| causality (§7) | `completion_matches_resolution`, `ready_matches_resolution`, `held_unresolved`, `outcome_immutable`, `consumed_is_resolved` | PROVED | resolve / finish: wrong outcome recorded; reflect: value dropped |
| execution uniformity (T3) | one `Step` relation for agents, workers and users | BY CONSTRUCTION | — |
| agent refinement, batch commit (§8, T4) | `agent_global_validity`, `applyReqs_reach`, `applyReqs_append_none`, `commit_atomic`, `invalid_proposal_no_commit` | PROVED | (any rule mutation, through refinement) |
| agent contract (§8) | `transition_deterministic`, `proposal_queue_independent`, `state_follows_graph`, `commit_other_ctx`, `handler_creates_no_effect`, `applyReq_resolve_held` | PROVED | — |
| engine handling (§9) | `runH_steps_le`, `Phi_restores`, `engine_handling_contract` | PROVED | — |
| recovery (§7, T6) | `runtime_refines`, `recovery_preserves_validity`, `crash_transparent`, `reexecution_preserves_identity`, `stale_proposal_rejected` | PROVED | — |
| waiting, no stuck resource (§10, T7 Lean part) | `completion_reflectable`, `queued_resolvable`, `deferred_event_nonblocking`, `rest_commit_noop`, `idle_no_pending` | PROVED | — |
| durable concurrent refinement (T5), fair progress | — | OPEN (TLA⁺) | — |
| expressiveness (T8) | the concrete runs in `ModelChecks.lean` | shown by example | — |

---

# Property map — core model v2.1 (history)

One row per property of [`../core.md`](../core.md): where it is established, its grade, and the planted mutation that
must break its check. The formal account is [`../paper/entelia-model.pdf`](../paper/entelia-model.tex); the summary
report is [`../REPORT.md`](../REPORT.md).

Grades: `PROVED` (Lean, every program, every size) · `MODEL_CHECKED` (exhaustive at the stated size) ·
`CONFORMANCE_TESTED` · `ENVIRONMENT_ASSUMPTION` · `UNVERIFIED`. Axioms used by every Lean proof: at most `propext`,
`Classical.choice`, `Quot.sound`.

## Axioms of core.md §11

| Axiom | Established by | Grade | Broken by |
|---|---|---|---|
| purity | `t`, `h` are Lean functions; `effects_deterministic` | PROVED (by construction) | — |
| validity | only `ValidT`/`ValidH` results commit (`Step`, `EStep`, `SStep`); `validT_iff`, `validH_iff` | PROVED | each `ValidT`/`ValidH` clause → `True` (`mutations.sh`) |
| isolation | `ctx_isolation`, `enqueue_isolation` | PROVED | system "kill: revives ended" |
| input opacity | `t : X → X` sees no queue | PROVED (by construction) | — |
| effect-only interaction | `requested_in_range`, `requested_exact`, `new_live_from_counter` | PROVED | `ValidT.liveNew`, `ValidT.liveExact` |
| observation by consumption | `ready_retained`, `t_consumes_only_nonlive`, `h_keeps_ready` | PROVED | `ValidT.pdata`, `ValidH.pdata` |
| identity | `ident_stable`, `counter_monotone`, `absent_stays_reach`, `agent_kept`, `root_enabled` | PROVED | `ValidT.ident`, `ValidH.ident`, `ValidT.counter`, `ValidH.counter`, system "root: identity reuse" |
| atomicity | one commit per step (`Step`, `SStep`); `arrivals_preserved`; durable engine `Refines` | PROVED; MODEL_CHECKED | durable engine "handler commit overwrites the queue", "commit without CAS" |
| durability | durable engine `Refines`, `RequestsExecuted` (transactional outbox, crash recovery) | MODEL_CHECKED | durable engine "requests not written to the outbox", "ack before execution" |
| serialization | one commit per agent per step; durable engine CAS on the version | PROVED; MODEL_CHECKED | durable engine "commit without CAS" |
| handler purity and validity | `ValidH.noEffect`, `ValidH.liveKeep`; `handler_no_insert` | PROVED | `ValidH.noEffect`, `ValidH.liveKeep`, `ValidH.queue` |
| conservation | `live_until_completed`, `retired_by_own_completion`, `duty_conserved`, `duty_not_forged`, `orderly_end_resolved`, `orderly_end_children`, `callback_located` | PROVED | `ValidH.retire`, `ValidH.retireOn`, `ValidT.heldGone`, `ValidH.heldTake`, system "forward: callback dropped", "ask: callback not delivered", "finish: obligations open" |
| single settlement | `ready_retained`, `native_settles_once`, `reported_stays`, `completion_identity`, `callback_closed_stays` | PROVED | system "settle: twice", "report: twice", "answer: callback not closed" |
| authority | `discharge_needs_duty`, `control_from_ancestor` | PROVED | `ValidT.dischargeHeld`, system "exec control: no authority check", "user control: any tree" |
| fairness | durable engine `RequestsExecuted`, `Settles`; `Scheduling` `FlowProgresses`, `EventsHandled` | MODEL_CHECKED (under the stated fairness) | durable engine "workers are not fair"; Scheduling "no alternation" |

## Properties of core.md §13 (one agent)

| Property | Lean theorem | Grade | Broken by |
|---|---|---|---|
| ContextIsolation | `enqueue_isolation` | PROVED | — (definitional) |
| ConcurrentArrivalPreservation | `arrivals_preserved`, `handler_no_insert` | PROVED | `ValidH.queue` |
| ObservationSoundness | `t_consumes_only_nonlive` | PROVED | `ValidT.pdata` |
| UnobservedDataRetention | `ready_retained`, `h_keeps_ready` | PROVED | `ValidH.pdata` |
| ObservationCommitIntegrity | `ready_retained` (consumed in the commit that uses it, then absent for ever) | PROVED | `ValidT.pdata` |
| NoResurrection | `absent_stays`, `absent_stays_reach`; Veil `no_resurrection` | PROVED; MODEL_CHECKED | `ValidH.pdata`, `ValidT.liveNew` |
| DeterministicEffectCreation | `effects_deterministic`, `requested_in_range`, `requested_exact` | PROVED | `ValidT.liveNew`, `ValidT.liveExact` |
| FixpointQuiescence | `idle_iff`, `fixpoint_no_rerun`, `rest_idle`, `rest_stable` | PROVED | — (engine definitions) |
| NoLostWake | `enqueue_wakes` (memo current); durable engine `Settles` with deduplicated deliveries | PROVED; MODEL_CHECKED | durable engine "handler commit does not bump the version" |
| TransitionHandlerSeparation | `ValidT`, `ValidH`; `frames_progressed_only_by_t` | PROVED | `ValidH.frames`, `ValidH.noEffect` |
| TerminalStability | `ended_stable`, `ended_idle` | PROVED | `ValidT.ended`, `ValidH.ended` |
| Lifecycle graph | `life_step`, `only_engine_ends` | PROVED | `ValidT.life`, `ValidH.life` |
| Graceful controls, KILL pre-empts | `stopped_keeps_events`, `kill_enabled`, `kill_preempts` | PROVED | `ValidH.admissible`, "Step.trans guard", "Step.kill guard" |
| CallbackResponsibilityConservation (agent) | `duty_conserved`, `duty_not_forged`, `discharge_needs_duty` | PROVED | `ValidT.heldNew`, `ValidT.heldGone`, `ValidH.heldKeep`, `ValidH.heldTake`, `ValidH.heldFrom` |
| SchedulingFairness | `Scheduling` | MODEL_CHECKED (K = 1, 3; unbounded event stream) | "no alternation" |

## The system (every program family)

| Property | Lean theorem | Grade | Broken by |
|---|---|---|---|
| the system refines the agent model, agent by agent | `sstep_grows`, `local_reach` | PROVED | system "finish: obligations open", "kill: revives ended" |
| System invariant (13 parts) | `inv_empty`, `inv_step`, `inv_reachable` | PROVED | every system mutation |
| Hierarchy reaches a user; parent fixed | `chain_to_user`, `parent_child`, `parent_shorter` | PROVED | — (structural identities) |
| Completion identity | `completion_identity` | PROVED | system "completion: wrong identity", "exec: request already executed" |
| Ending resolves owned executions | `orderly_end_children` | PROVED | system "finish: obligations open" |
| Duties of ended agents are refused | `refuse_enabled`, `callback_located` | PROVED | system "refuse: a live agent's duty" |
| Callback answered at most once | `callback_closed_stays` | PROVED | system "answer: callback not closed" |
| Authority of controls | `control_from_ancestor` | PROVED | system "exec control: no authority check", "user control: any tree" |
| No stuck engine step | `exec_enabled`, `report_enabled`, `refuse_enabled`, `root_enabled` | PROVED | system "exec: requester ended", "report: before the end" |

## The durable engine (`formal/tla`)

| Property | Check | Grade | Broken by |
|---|---|---|---|
| DurableEngine ⊑ AbstractEngine | `Refines` | MODEL_CHECKED | "commit without CAS", "handler commit overwrites the queue", "ends with live executions" |
| Delivery deduplication | `NoDuplicateEvent` | MODEL_CHECKED | "delivery without dedup" |
| Transactional outbox | `OutboxRequested`, `RequestsExecuted` | MODEL_CHECKED | "outbox starts with a request nobody made", "workers are not fair" |
| Fencing after end and KILL | `FencedAfterEnd` | MODEL_CHECKED | "dispatched after KILL", "KILL does not bump the version" |
| Progress | `Settles`, `RequestsExecuted` | MODEL_CHECKED | "not written to the outbox", "ack before execution", "handler commit does not bump the version" |
| Types | `TypeOK` | MODEL_CHECKED | "lease granted to an unknown holder" |

## Environment assumptions

| Assumption | Used by |
|---|---|
| finitely many crashes and lease expiries | durable-engine liveness |
| fair workers and store | durable-engine liveness, Scheduling |
| providers settle what they executed | durable engine `Settles` |

## Not yet graded

| Item | Plan |
|---|---|
| conformance of explored traces to the Lean decisions | F4 |
| Rust kernel and engine against the Lean oracle | implementation plan I1, I2 (`CONFORMANCE_TESTED`) |
| engine policies above the model: fault policies and retry budgets, priorities, deadlines, the data plane | implementation plan, refining durable engine |
