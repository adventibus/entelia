# entelia — the core model (v2.4)

Status: **v2.4 adopted for 0.0.2 (2026-12-01); T1–T8 established (§13)** — plan and state in
[`STATUS.md`](STATUS.md) §3. v2.4 replaced the earlier structure (§14), so the proofs were
rebuilt on it. This is the top of the specification. Every other document — execution semantics, policies, the
distributed implementation, the verification — elaborates this model and must **refine** it. Before adding a concept
anywhere, first ask whether this model already expresses it.

> **The logical state of the whole system is always durable and globally valid, and every state change is an atomic
> operation that preserves that validity.** The inner world is globally valid and durable; the outer world is free.
> An agent is an easy-to-program abstraction for interacting safely with both.

```
Goal         = Global Validity
Interaction  = Effect, Event, Ref
Foundation   = Atomic Durable State
Agent        = Recoverable Pure Computation
```

Design rule: **if a combination of existing concepts gives the same observable behaviour, it is not a core object.**
What safety needs stays, even where a program could express it: authority, atomicity, execution identity, lifecycle,
persistence.

---

## 1. Two worlds and five layers

`𝒰 = Σ × Ω`.
- `Σ` is the engine-managed, durable logical state: executions, queues, refs, authority, identity, intents.
- `Ω` is the outside world (files, networks, LLM providers, humans, remote services), deliberately not managed.
- `Ω` is outside global validity and ACID.

| Layer | Role | Defines |
|---|---|---|
| goal | what always holds | `Valid_Global(Σ)` for every reachable committed `Σ` |
| persistent store | where the logical state lives | `Σ` with ACID |
| engine | how state may change | atomic operations, each preserving `Valid_Global` |
| execution model | how any execution interacts | events in, effects out, refs as resources — the same for every execution (§2–§7) |
| agent model | how the developer computes | durable pure computation `t : X → X` (§8–§10) |

The engine's job is not to make a wrong program right. It is to make sure a right program is never made wrong by its
execution environment.

---

## 2. Executions and principals

```
Execution = AgentExecution ⊔ NativeExecution          Execution : Event* ⇝ Effect*
Principal = Execution ⊔ User
```

- **An execution** takes events and emits effects.
  - **AgentExecution:** the engine also manages its computation (§8).
  - **NativeExecution (worker):** an outside implementation computes (LLM, Python, browser, remote service, human).
- **Agents and workers differ only in how they compute.** Communication, references, ownership, completion and
  conservation are identical.
- **A user** is a free principal outside the system. It uses the same refs and rules, but is not an engine-managed
  execution and has no lifecycle.

**Every execution has:**
- an identity and a parent (fixed at creation);
- a lifecycle (§6);
- an input queue;
- outgoing resources `P_out` (what it requested);
- incoming resources `P_in` (what it must settle);
- an outcome once ended.

**Identity.**
- Every request has an interaction id `u = (requester, n)`, with `n` the requester's own counter.
- The execution an interaction creates is named by that interaction (the requester's path extended by `n`). So:
  - identities are unique and never reused;
  - the parent never changes;
  - every chain of parents reaches a user;
  - a subtree is a path prefix.
- Ownership is a tree. **Communication is not limited to the tree:** any two principals may interact with authority
  (§5).

**Workers use one SDK, the common interaction interface:** `invoke`, `receive`, `send`, `resolve`, `forward`,
`observe`.
- The engine validates every call and commits every resource change.
- A worker can't reach another queue, mint a ref, or change another execution's result.
- The engine guarantees what a worker does through this interface. The worker's internal computation and its
  physical effects on `Ω` are the provider's contract.

**Physical vs logical.**
- **Users:** a user is physically in `Ω`, but its logical resources are in `Σ`: `User_physical ∈ Ω`,
  `Resources(User) ⊆ Σ`.
- **Workers:** a worker's memory is outside, but its logical identity, refs, queue and grants are engine-managed.
- So conservation and authority cover users and workers too.

**Idempotent requests.**
- Every request carries the interaction id it proposes, `(p, n)`.
- The engine commits it only if `n` is `p`'s next id. A retried request whose id is already committed (e.g. after a
  lost reply: `Invoke(u) → Commit(u) → reply lost → Retry(u)`) returns the existing commit and creates nothing new.
- Fencing (§7) stops a stale instance. Request ids stop a duplicate from the same instance.

---

## 3. Effects, events and refs

```
Effect      = Operation × Arguments            — any action leaving an execution's own computation boundary
Event       = Envelope × Payload × Option(EventRef)
Envelope    = Id × Origin × Sender × Target × Kind     (+ the interaction it is about, if any)
Kind        = message | control(c) | observation | completion(outcome)
```

**Effects inside and outside.** An effect need not touch `Ω`.
- Effects that complete inside `Σ` (create an execution, send, forward, resolve) are fully guaranteed.
- For effects that reach `Ω`, only the *interaction* is guaranteed: intent, refs, delivery, completion. The physical
  side effect is the provider's contract.

**Refs.**

| Ref | Held by | Copyable | Rights |
|---|---|---|---|
| EffectRef | the requester (in `P_out`) | no | observe and consume the result; message and control to the execution it created |
| EventRef | whoever must settle the interaction (in `P_in`, a queue, or as an execution's creation ref) | no (linear) | resolve, or forward |
| SendRef | any principal it was granted to | yes, attenuating | message (and control, if granted) to one target |

**Resource axioms:**

```
Effect   ⇒ pair creation          every effect creates (EffectRef_u, EventRef_u)
Event    ⇒ Optional(EventRef)     only an unresolved interaction travels with an event
Forward  ⇒ ownership transfer     the same EventRef, a new holder
Resolve  ⇒ resource consumption   the EventRef disappears; its completion appears
```

- **The creation EventRef is bound to the execution's life.**
  - The EventRef of the interaction that created execution `v` is held by `v` itself. It can't be forwarded or
    resolved by an operation.
  - It is resolved exactly when `v` ends, with `v`'s outcome: `Resolve(R_creation(v), o) ⟺ LogicalEnd(v, o)`.
  - So `Open(v) ⇒ #CreationRef(v) = 1`, and a requester never sees a completion for an execution that is still
    running.
  - No new ref type is needed: the operations allowed on an EventRef depend on the kind of its interaction.
- **A completion is an event, not an effect**, so it creates no pair and there is no regress.
- **A notification** (progress, a plain message) carries no EventRef.
- **A question is an ordinary effect.** `Ask(target, q)`: the asker holds the EffectRef, and the EventRef travels in
  the event. Several questions from one execution are separate interactions.
- **Only the engine commits a ref's creation, transfer or destruction.** Computations only request. An agent's
  reference space is its share of the engine's resources: `P_a = π_a(𝓡_Σ)`, with `P = P_out × P_in` (its EffectRefs
  with their Live/Ready state, and its EventRefs). There is no separate Promise object.

**Atomic operations** — every ref change is part of one operation, never alone:

| Operation | Committed atomically |
|---|---|
| ask | the intent; the EffectRef in the asker's `P_out`; the EventRef in the target's queue |
| create an execution | the intent; the ref pair; the new identity; the creation EventRef held by the new execution |
| native effect | the intent; the ref pair; the EventRef held by the new logical native execution (its physical start comes later) |
| send | the event's registration; the send's own pair created and resolved |
| forward | the EventRef's revocation at its holder and registration at the target; the forward's own pair created and resolved |
| resolve (answer, reject) | the EventRef's destruction; the completion's registration; the resolve's own pair created and resolved |
| withdraw (M21) | by the requester only: the EventRef revoked at its holder (removed from `P_in`, or stripped from the queued event, which stays); the interaction resolved `Cancelled` to the requester; the withdrawal's own pair created and resolved |
| reflect a completion | the completion's consumption; Live → Ready (a result-free success goes straight to finished) |
| consume a result | the Ready result's removal; the use of it in the context |
| end, KILL | the end of the executions; the resolution, cancellation or revocation of every interaction involved (§6) |

- **Failures.**
  - When a send, forward or resolve can't be registered (the target has ended), the original EventRef stays where it
    was, and the operation's own pair resolves as Failed.
  - An agent's `t` handles the failure of its own effects: it sees `Ready(Failed)`.
  - The engine handles the failure of effects it created. If its default forward of a queued event can't be
    registered, the event stays queued, and the engine resolves its EventRef as Failed. The original requester is
    told; nothing is dropped.
- **Registered ≠ accepted.** A send completes on committed registration. A later business rejection is a separate
  outcome.
- **Unfinished work in an implementation.** If an implementation needs an asynchronous step between commits, that
  in-between state must be named, globally valid, and shown to refine these operations.

---

## 4. Conservation

For every interaction `u` created so far, counted from the actual state:
- `r(u)` — valid EventRefs: held, queued, or the creation ref of a (logical) execution;
- `c(u)` — unreflected completions;
- `d(u)` — Ready results;
- `z(u)` — finished (consumed, result-free success, or cancelled with its requester).

```
r(u) + c(u) + d(u) + z(u) = 1
#EffectRef_live(u)  = r(u) + c(u)
#EffectRef_ready(u) = d(u)
```

The lifecycle of `u`: `∅ →request (E_u, R_u) →resolve (E_u, Completion_u) →reflect Ready_u →consume ∅`.
- Forward changes only where `R_u` is.
- If the requester is gone (KILL), the interaction finishes directly: `z = 1`.

**Further invariants on the same resources** (no new objects):
- each ref belongs to exactly one interaction, and `E_u`, `R_u` share `u`;
- a fixed outcome never changes;
- an ended ref's authority never comes back;
- a finished interaction never reopens; ids are never reused.

---

## 5. Authority

**Every interaction is authorised when it commits:** `Σ →Send(a, r, e) Σ' ⇒ Authorized_Σ(a, r, e)`. A UUID is an
identifier, not an authority.
- Message or control to an execution needs its live EffectRef (the requester) or a SendRef with that right.
- A created execution receives a message SendRef to its requester.
- Resolve or forward needs the EventRef.
- Granting a SendRef passes on at most the rights the granter has: delegation only attenuates.
- Completions come only from the resolution of the matching EventRef, or from the end of the execution an
  interaction created.
- **Two kinds of observation, two authorities.** Both go only to the owner of `E_u`.

  | Observation | About | Who may emit |
  |---|---|---|
  | progress of an interaction | how the request `u` is going | the current holder of `R_u` (it may have been forwarded) |
  | state of an execution | the execution `v` that `u` created | `v` itself, or the engine; never anyone the ref was forwarded to |

  Because a creation ref can't be forwarded, only `v` holds `R_u` for `v`'s creation interaction. Receiving a
  forwarded question never lets a principal report on the asking execution's internals.
- **A stored ref is not an authority:** `StoredRef(a, u) ⇏ Authorized(a, u)`.
  - The engine's ownership and grant records are the authority.
  - Every operation that uses a ref is re-validated when it commits.
  - Revoking a ref (KILL, an end) is an explicit engine operation that also updates the holder's `P`.
  - Conservation counts *valid logical* refs, not identifiers left behind.
- A revoked or ended ref causes no valid operation.

---

## 6. Lifecycle, ending, failure, KILL

`L = Active + Stopped + Ending(Outcome) + Ended(Outcome)`

| | Active | Stopped | Ending |
|---|---|---|---|
| events registered | ✓ | ✓ | ✓ |
| completion, observation, control reflected | ✓ | ✓ | ✓ |
| engine handling (§9) | ✓ | ✓ | ✓ |
| agent `t` | ✓ | ✗ | only to close existing interactions |
| take in a new business event | ✓ | ✗ | ✗ |
| new work (ask, create, send) | ✓ | ✗ | ✗ |
| answer, forward | ✓ | ✓ | ✓ |
| cancel existing executions | ✓ | by authority | ✓ |
| withdraw own requests (M21) | ✓ | ✗ | ✓ |

- **STOP** halts business computation, not the engine's interaction management.
- **Controls:** STOP: Active → Stopped; CONT: Stopped → Active; TERM: Active or Stopped → Ending(Cancelled). Each
  needs control authority.
- **Orderly end** of `v`:
  `CanEnd(v) ⟺ P_out(v) = ∅ ∧ P_in^other(v) = ∅ ∧ Outstanding(v) = ∅`.
  - `P_in^other` excludes the creation ref.
  - `Outstanding` is the EventRefs still queued for `v`.
  - In the same commit, `v` becomes `Ended(o)` and its creation ref resolves with `(o, val)`, where `val` is the end
    value its program reads from its context (`Program.result`; M1).
  - The check is atomic with refusing new requests.
- **A physical failure is not a logical end:** `WorkerFailure ⇏ ExecutionEnd`. A crashed or disconnected worker
  stays open and can be recovered or retried.
- **A logical end always closes resources:** `ExecutionEnd(v, o) ⇒ CloseResources(v)`. For every ended execution
  (KILL, a worker's final end, or an orderly end where it is already empty):
  - its creation ref resolves with `o` and the end value: a native worker's own end carries its value; KILL carries
    none (M1);
  - every other EventRef it holds or has queued resolves as Cancelled;
  - every interaction it requested that is still open finishes, and its EventRef is revoked wherever it is.
- **KILL** of `b` closes `b`'s subtree at once, with Cancelled. It does not delete anything: it ends every interaction
  involved, keeping conservation. A late result can't reopen anything. Stopping a physical worker at once is the
  provider's contract.
- **Children never outlive their parent:** `Ended(v) ⇒ ∀ w ∈ Descendants(v), Ended(w)`.
  - An orderly end needs `P_out(v) = ∅`. That includes the creation EffectRefs of `v`'s children, so every child has
    ended and its result was consumed.
  - A forced end (KILL, a worker's final end) closes the whole subtree.
  - The ownership tree stays immutable, and every open execution keeps its creation ref with a live requester.
- **After an end:**
  - an event sent to an ended execution is not registered: the sender's own pair resolves as Failed;
  - a stopped worker's SDK calls follow the Stopped column above (no new work; handling, answering and forwarding
    are allowed).
- **Finality:** Ended stays ended; an ended execution commits no effect.

---

## 7. Global validity, atomicity and ACID

```
Valid_Global(Σ) = IdentityIntegrity ∧ ContextIntegrity ∧ ResourceConservation
                ∧ AuthorityIntegrity ∧ CausalConsistency ∧ LifecycleConsistency
∀ Σ ∈ Reachable(Σ₀), Valid_Global(Σ)
```

- `Valid_Global` is a **theorem, derived from the operations**. It is never assumed.
- **Local validity is not enough:** `(∀a, Valid_A(x_a)) ⇏ Valid_Global(Σ)`.
- **Atomic boundaries are derived:** what would break `Valid_Global` if split commits together (§3).
- **No global lock.** Operations on disjoint state, or that commute, may run concurrently. What matters is that every
  logically observable state is valid.
- **Causality:**
  - an effect is executed only from a committed intent, at most once logically;
  - an external effect is never dispatched before its intent commits;
  - a completion exists only after a resolution, and matches its invocation;
  - an event is consumed at most once;
  - an outcome is fixed once set.
- **Context integrity:**
  - no computation changes another execution's context directly;
  - an arrival changes only the queue;
  - the engine changes contexts only by its rules: reflecting completions and observations, applying controls,
    revoking refs, closing executions;
  - events registered during a computation survive its commit (the queue suffix is kept).

**ACID, in Entelia's terms:**

| Property | Meaning | Ensured by |
|---|---|---|
| Atomicity | one logical operation commits entirely or not at all | store transactions + the operation boundaries above |
| Consistency | every commit preserves `Valid_Global` | the engine's rules and their proofs (not the store) |
| Isolation | concurrent operations equal some sequence of the atomic operations | store isolation + disjoint or commuting operations |
| Durability | a committed logical state survives failures | the store |

**Persisted** — everything that decides the meaning and the valid future:
- contexts (`I, L, S, D, P`);
- queues;
- execution lifecycles;
- intents and execution records;
- refs and ownership;
- authority grants;
- identity counters;
- the agent program version;
- fencing epochs and worker consumption records.

**Not persisted** — what doesn't affect meaning:
- caches;
- uncommitted intermediate values;
- engine-handling positions;
- recomputable scheduling data;
- rebuildable indexes.

**Recovery.**
- `Recover(Store) = Σ_committed`; recovery and any later retry or cancellation are themselves valid operations.
- **The recovery claim** is `π(Traces_recovery) ⊆ Traces_abstract`: removing the internal crash and recovery steps
  leaves a run the model allows. Since `Ω` changes freely, we do not claim equal outcomes with and without failure.
  Under the same inputs in the same logical order, and the same program version, resuming from the last commit equals
  continuing without failure.
- **Worker input.**
  - Delivery to a worker is distinct from the consumption commit. The EventRef passes to the worker in the same commit
    as the consumption.
  - A worker that crashes in between sees the event again: at-least-once to the worker, at-most-once in `Σ`.
  - Each SDK call carries the execution's fencing epoch, so a stale instance can't act.

---

## 8. The agent model

```
𝒜 = T × X          X = I × L × S × D × P          P = P_out × P_in
t : X → X × Req*   single execution head; the only computation that spans time
G_A = (S, R_t, R_h)    the state graph: R_t moves by t, R_h moves by an agent handler
ℰ = H × Q × 𝒜      h : Q × X → Q × X   consumes events and reflects them
Req = ask | create | native(intent) | send | forward | resolve | emit | consume | grant | kill | withdraw | beginEnd
```

**A transition returns its requests explicitly.**
- `t(x) = (x', reqs)`: the proposed context and the list of requests.
- A send whose pair is created and resolved in one commit leaves no trace in `P`. If requests were read off `x'`, a
  sending transition would look like an idle one, so the requests must be returned.
- The engine validates `x'` and every request, and commits them all together, or nothing.
- `x'` never writes `P` directly: the engine changes `P` only by committing requests and by its own rules.
- **`t` sees the whole context.** Its input is the view `(I, L, S, D, P)` the engine builds from Σ: identity,
  lifecycle, business state and data, and the reference space — every EffectRef with its Live/Ready result, every
  EventRef held. It never sees the queue. So a reflected result changes what `t` sees, and `t` resumes on it.
- **No bypass.** Every change to an agent's references goes through `t` (requests), `h` (taking an event in), or a
  named engine rule (reflection, observation, controls, the defaults of §9, the end and KILL). Nobody acts *as* an
  agent.
- **Each commit has a revision.** A proposal is evaluated on a view and a revision of the agent; it commits only on
  the same view and revision, and the commit increments the revision. A stale proposal never commits, even when
  the context it produced equals the old one.

**The developer and the engine.**

| The developer defines | The engine is responsible for |
|---|---|
| the state graph `G_A` | scheduling |
| the context `X` and business data | persistence and atomic commit |
| the pure transition `t` | event delivery, ref lifecycle, authority |
| which business events it handles | resume and failure recovery |

The developer writes no locks, brokers, retries, callback bookkeeping, stacks or recovery protocols. They only define
`t(x) = (x', reqs)`.

**Who does what.**

| | `t` (and `t_H`, §9) | handler `h` | engine |
|---|---|---|---|
| request an effect | ✓ | ✗ | validates and commits |
| consume or reflect an event | ✗ | ✓ | validates and commits |
| request resolve or forward of an EventRef | ✓ | ✗ | validates and commits |
| request consuming a Ready result | ✓ | ✗ | validates and commits |
| change S | along `R_t` | along `R_h` (engine handling restores it) | — |
| change D | ✓ | ✓ | — |

Agent axioms:
- **Purity:** `t` and `h` are pure.
- **Single head:** one current position.
- **Input isolation:** only `h` consumes events.
- **Output isolation:** only transitions request effects.
- **Commit atomicity:** a computation's context change and all its intents commit together. An invalid result is not
  committed.
- `t` proposes; the engine validates and commits.

---

## 9. Event handling

**Defaults** (`Consume(e) ∧ HasRef(e) ⇒ Admit ∨ Forward ∨ Resolve`: an EventRef is never silently dropped):

| Event | Without a declared agent handler |
|---|---|
| completion | reflected into its EffectRef (§3) |
| observation | updates its EffectRef's data |
| control | lifecycle rules, under authority |
| business event with an EventRef | forwarded unread to the parent (root → user), keeping its EventRef, body and origin; if that can't be registered, its EventRef is resolved Failed — the engine never invents a success |
| business event without | consumed and ignored |
| declared business event at an Ending agent | the default above: it will never be taken in again |
| declared business event | reflected into the context (payload into D, EventRef into `P_in`); S may move along `R_h` |

- **Deferring** leaves an event queued, and it blocks nothing behind it.
- **Engine handling** `Φ_e = Return ∘ t_H* ∘ h_e` runs on a common handling subgraph `G_H`, which can be entered from
  any eligible state. It commits in **one atomic step**, so no handler ever sees its intermediate positions: there is
  no frame, stack or nesting.

| Contract | Statement |
|---|---|
| State restoration | `π_S(Φ_e(x)) = π_S(x)`; D and P keep their new values; not a rollback |
| Guaranteed return | a measure `μ : X_H → ℕ` decreases at every `t_H` step before return, and every non-return handling state has a next step (an acyclic `G_H` is one way to prove it) |
| No external dependency | `t_H` never waits for an outside result; events arriving meanwhile stay queued |

- **Effects engine handling may request:** send, forward, resolve, reject, notify. Anything that must wait (an LLM, a
  user, a new execution, a session) is admitted into `G_A`, where `t` may wait freely.
- **Evaluation and commit are separate claims.**
  - Evaluation: every valid handling evaluation terminates, `HandlingEvaluation(x, e)↓`.
  - Commit: if its commit succeeds, the global invariant holds after it, `Commit(Φ_e) ⇒ Inv(Σ')`.
  - Whether the commit succeeds depends on concurrent changes (an authority revoked, a target ended). That is a
    conditional-progress question (§10), not part of termination.
- **A total function bounds the logic, not the runtime.**

---

## 10. Waiting and scheduling

- **There is no Wait, Join or Await.** `t(x) = (x, [])` until a Ready condition holds.
  - `Rest_T(x) ⟺ t(x) = (x, [])`: no context change, no effect request, no resource request.
  - `Idle_E(Σ) ⟺` no internal step is enabled. Outside input is excluded from this check.
  - Where the engine rejects invalid results, rest is a fixpoint of the *validly applied* `t`.
- **The engine (not `t` or `h`) guarantees:**
  - a deferred event does not block others;
  - neither events nor computation starve the other;
  - the same context and input are not re-evaluated for ever;
  - no input is lost across a commit.

---

## 11. Definitions, rules, assumptions, theorems

What is assumed and what must be proved are kept strictly apart. In the formal model, no rule may require the
invariant (or any part of it) of its result.

| Kind | Content |
|---|---|
| Definitions | effect, event, ref, execution, principal, system state Σ |
| Structural constraints (of the agent model) | `t`, `h` pure; single head; only `h` consumes events; only transitions request effects; `t` returns its requests |
| Execution rules | the atomic operations of §3 and §6, each with its guard (the engine's validation) and its exact effect |
| Environment assumptions | the store's failure model (crash = lose volatile state); provider contracts for `Ω`; fairness of scheduling (only for progress) |
| Theorems to prove | conservation (§4); authority (§5); finality, children-end and creation-ref binding (§6); causality and context integrity (§7); global validity (§7); the handling contracts (§9); recovery (§7); T1–T8 (§13) |

Design principles, which are *not* assumptions of any proof:
- **Every execution:** input is events; output is effects; interaction through valid refs; the engine commits every
  ref change atomically.
- **Agents:** purity; a single head; input and output isolation; commit atomicity; State restoration; Guaranteed
  return.

---

## 12. Guarantee scope

| Property | Engine |
|---|---|
| structural validity of the system | ✓ |
| context recovery after failure; resuming the execution position | ✓ |
| no duplicate *logical* effect commit | ✓ |
| conservation of interaction resources | ✓ |
| correctness of business logic | ✗ |
| absence of every business deadlock | ✗ |
| eventual completion of every outside effect | ✗ |
| exactly-once *physical* outside side effects; a worker's internal state | provider's contract |

**Liveness is conditional, never a safety claim.** For example,
`QueuedCompletion(u) ∧ RemainsEligible(u) ∧ Fairness ⇒ ◇Reflected(u)`. A deferred event may never be taken, an
admitted EventRef may never be resolved, and effects may never complete.

---

## 13. What the verification proves

| | Theorem | Meaning | Established by |
|---|---|---|---|
| T1 | Global Validity | every reachable state is globally valid, and every step is safe | Lean: `global_validity_full`, `system_safety` |
| T2 | Resource Conservation | no interaction right or obligation is lost, duplicated or forged | Lean: `resource_conservation` |
| T3 | Execution Uniformity | agents and workers keep the same interaction contract | Lean: `step_uniform` |
| T4 | Agent Refinement | the agent model correctly implements the execution model | Lean: `agent_global_validity`, the isolation theorems |
| T5 | Durable Refinement | store-backed concurrent execution keeps the atomic semantics | Lean, every size: `concurrent_refines`, `commit_is_evaluated`, `dispatch_at_most_once`; TLC: `DurableV24` refines `AbstractV24` |
| T6 | Recovery Safety | failure and recovery preserve validity and the committed semantics | Lean, abstract store: `recovery_preserves_validity`, `stale_after_commit` |
| T7 | Conditional Progress | under stated fairness and environment conditions, enabled operations progress | Lean: enabledness, idles, `completion_eventually_reflected`, `intent_eventually_dispatched`, `alternation_no_starvation` (weak fairness); TLC: liveness |
| T8 | Expressiveness | message passing, dynamic spawn, request/response and async waiting are expressible without extra primitives | Lean: `request_response`, `dynamic_spawn`, `await`/`awaitAll` |

The plan, the files and the acceptance criteria are in [`STATUS.md`](STATUS.md) §3.

---

## 14. What v2.4 removed

| Earlier concept | Now |
|---|---|
| frames (v2.1–v2.3), handling stacks, handling flags | engine handling is one atomic, terminating, state-restoring commit (§9) |
| callback objects (v2.1), reply executions and `awaiting` (v2.2), duty objects | interactions as ref pairs; the EventRef is the right and obligation to settle (§3) |
| a user-written handler checked by `Valid_H` | engine-owned handlers with fixed reflection rules; agents declare which business events they take (§9) |
| `P = P_live × P_data` with ad-hoc duties in `D` | `P = P_out × P_in`, the agent's projection of the engine's resources |
| "only `t` creates effects; handlers never" and "S only through `t`" | transitions request effects; handlers move S only along `R_h`; the engine commits refs |
| `t : X → X`, with requests read off new promises | `t : X → X × Req*`: requests are returned explicitly |
| the agent as the top concept | the execution: agents and workers share one interaction model (§2) |
| resume and recovery as features | consequences of global validity over a durable store (§7) |

## 15. Earlier versions

v2.1–v2.3 and their proofs and model checks were removed from the tree; they are in the git history (v2.1 is
`786d614`). Only v2.4 is specified and verified here.
