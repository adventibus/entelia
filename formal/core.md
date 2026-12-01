# entelia — the core model (v2.1)

Status: **adopted for 0.0.2 and verified (2026-12-01)** — proved in Lean 4 and model-checked with TLC; see
[`README.md`](README.md), the formal account [`paper/entelia-model.tex`](paper/entelia-model.tex) and
[`property-map.md`](property-map.md). The top of the specification. Every other document — execution
semantics, policies, the distributed implementation, the verification plan
([docs/plans/0.0.2-formal.md](../docs/plans/0.0.2-formal.md)) — elaborates this model and must **refine** it. Before adding a
concept anywhere, first ask whether this model already expresses it. §15 lists what v2 and v2.1 changed.

> **An agent has two channels: effects are its output channel, events are its input channel.** Every interaction of an
> agent goes through them. An agent is itself one kind of execution of an effect, so creating, talking to, controlling,
> answering and completing an agent all follow the one effect–event contract. **Agent space**—the pure computation of
> \(t\) over the context—lies **inside engine space**, which contains it and everything asynchronous around it.

- An **effect** is the agent's output channel; an **event** is its input channel.
- The **queue** separates an input's arrival from its handling in time.
- A **promise** is the agent's reference to an external execution it requested, alive until its final result is consumed.
- A **user** is a free subject outside the system who may start interactions at will.

## 1. The world, users and executions

\[ \mathit{User} \subseteq \Omega \qquad \mathit{Principal} = \mathit{User} + \mathit{ExecutionId} \qquad \mathit{Execution} = \mathit{AgentExecution} + \mathit{NativeExecution} \]

A **user** lives in the environment \(\Omega\) and defines no internal computation model: it may request any valid effect and
create events, and is bound by none of the transition, promise or lifecycle rules agents obey. An **agent** is one kind of
execution an effect can create; a **native** execution is any other. A caller uses one interface for both.

## 2. Effects

\[ \boxed{\mathit{Effect} = \mathit{Operation} \times \mathit{Arguments}} \qquad \mathit{Invocation} = \mathit{UUID} \times \mathit{Principal} \times \mathit{Effect} \]

Every effect execution has one contract:

| Contract | Means |
|---|---|
| identity | a unique execution UUID |
| input | external input through events — only the kinds its contract accepts; others are explicitly refused |
| output | events it emits and its actions on the world |
| completion | its final outcome, fixed once |

Creating an agent is an ordinary effect: \(\mathit{CreateAgent}(t, h, x_0) \in \mathit{Effect}\).

**How a pure \(t\) requests effects.** \(t\) has no output type besides \(X\): a request is a **new live promise**. For
\(x' = t(x)\),

\[ \Delta U = \mathrm{dom}(P_{\mathrm{live}}(x')) \setminus \mathrm{dom}(P_{\mathrm{live}}(x)) \qquad O_t(x, x') = P_{\mathrm{live}}(x')|_{\Delta U} \]

and each new handle carries its intention (the effect to execute). The engine executes exactly \(O_t\), after the commit:
\(\mathit{Commit}(x', O_t) \prec \mathit{Execute}(O_t)\). The UUIDs of \(\Delta U\) are **determined by \(x\)** — taken from an identifier
space the engine assigned to the agent, advanced by a counter in \(I\) — so a retried evaluation of the same \(x\) yields the
same execution identities.

## 3. Events

\[ \boxed{\mathit{Event} = \mathit{UUID} \times \mathit{Source} \times \mathit{Target} \times \mathit{Payload} \times \mathit{Callback}^{?}} \]

| Part | Means |
|---|---|
| UUID | the event's unique identity |
| Source | the original origin and the last forwarder |
| Target | the receiving execution |
| Payload | the information carried, and the event's kind |
| Callback | an optional effect reference for answering |

Source and target are not bound to parent and child: an event may come from another agent, a native execution, a parent, a
child, a user or the outside environment.

**The queue.** \(Q = \mathit{Event}^*\), \(\mathit{Enqueue}(q, e) = q \oplus e\). An arrival neither changes nor interrupts the computation
in progress — \((q, x) \to (q \oplus e, x)\) — so a sender never waits for the receiver. A queue does not promise unlimited
capacity: storage failure and capacity limits belong to the engine's delivery contract.

**Completion.** \(\boxed{\mathit{id}(\mathit{Completion}_u) = \mathit{id}(\mathit{Invocation}_u) = u}\). An invocation has at most one logical
final outcome; intermediate events get their own UUIDs and may refer to \(u\). An event for a UUID whose promise no longer
exists (§6) never recreates it.

## 4. The agent

\[ \boxed{\mathit{Agent} = T \times H \times X \times Q} \qquad a = (t, h, x, q) \]

\[ \boxed{t : X \to X \qquad\qquad h : Q \times X \to Q \times X} \qquad\qquad \boxed{X = I \times L \times S \times D \times P \times F} \]

| | |
|---|---|
| \(I\) | identity, parent, the identifier counter |
| \(L\) | lifecycle |
| \(S\) | business state |
| \(D\) | internal data |
| \(P\) | live references to external executions, and their unconsumed data |
| \(F\) | temporary execution frames |
| \(Q\) | the event queue, independent of the context |

\(t\) and \(h\) are pure. The state graph is the projection of \(t\) on \(S\), \(G_t = \{(\pi_S(x), \pi_S(t(x))) \mid x \in X\}\).

**Types do not make them safe; validity does.** A pure \(t : X \to X\) could still rewrite its identity or forge an outcome;
an \(h\) could delete events or create promises. So each has a validity predicate, and **the engine commits only valid
results**:

\[ \mathit{Valid}_T : X \times X \to \mathit{Prop} \qquad\qquad \mathit{Valid}_H : (Q \times X) \times (Q \times X) \to \mathit{Prop} \]

| | \(\mathit{Valid}_T(x, x')\) requires | \(\mathit{Valid}_H((q, x), (q', x'))\) requires |
|---|---|---|
| identity | \(I\) unchanged except the identifier counter, advanced by exactly the new promises | \(I\) unchanged |
| promises | may add live handles (requests) and remove ready data (consumption, §6); never writes an outcome, never removes a live handle | never adds a live handle (no effects) and never changes one — it only retires it on \(u\)'s completion, moving \(u\) from live to ready; may record data for a live \(u\) |
| queue | — (\(t\) sees no queue) | \(q'\) is \(q\) with some of **its own snapshot's** events consumed, rejected or marked deferred — nothing inserted, reordered, or removed that it was not given |
| lifecycle | only the transitions its program may make (finish, fail) | only control effects on \(L\) (STOP, CONT, TERM) |
| scope | — | changes within the handler's declared scope (the data it may write, the frames it may create): the former A19 |

## 5. Agent space and engine space — the authority boundary

**Engine space contains agent space.** The engine holds every context and queue and evaluates \(t\) itself; agent space is
the part of it that is a pure computation over one agent's context—the program—cut off from the queue, the engine's
records and the world. Effects leave agent space as new live promises; events enter the agent through the queue and the
handler. Everything else in engine space—queues, delivery, execution of effects, lifecycle, durability—surrounds it.

| | Agent space \(T \times X\) (inside engine space) | The rest of engine space (\(H \times Q\) and the engine) |
|---|---|---|
| function | \(t : X \to X\) | \(h : Q \times X \to Q \times X\) |
| does | business computation; requests effects; consumes results; progresses frames | delivers and handles events; executes effects; records results; manages lifecycle and durability; changes the context only within a handler's validity |
| cannot | access events or the queue | create effects |

| Operation | Transition \(t\) | Handler \(h\) |
|---|---|---|
| read the context | ✓ | ✓ |
| change the context | ✓ (within \(\mathit{Valid}_T\)) | ✓ (within \(\mathit{Valid}_H\)) |
| access the queue | | ✓ (its snapshot) |
| request effects (create live promises) | ✓ | |
| record external results | | ✓ |
| retire a live handle on completion | | ✓ |
| consume a final result | ✓ | |
| create frames | ✓ | ✓ |
| progress frames | ✓ | |

\[ \boxed{t : \text{compute and act} \qquad\qquad h : \text{receive and observe}} \]

The program in agent space defines only \(t\). A user who writes a handler extends engine space, with a handler's validity,
never the engine's authority.

## 6. Promises

\[ \boxed{P = P_{\mathrm{live}} \times P_{\mathrm{data}}} \qquad P_{\mathrm{live}} : \mathit{UUID} \rightharpoonup \mathit{Handle} \qquad P_{\mathrm{data}} : \mathit{UUID} \rightharpoonup \mathit{Data} \]

There is no read mark, no join, no drop and no garbage collection in the model. A promise's state is **derived**:

\[ \mathit{Live}(u) \iff u \in \mathrm{dom}\,P_{\mathrm{live}} \qquad \mathit{Ready}(u) \iff u \notin \mathrm{dom}\,P_{\mathrm{live}} \land u \in \mathrm{dom}\,P_{\mathrm{data}} \qquad \mathit{Absent}(u) \iff u \notin \mathrm{dom}\,P_{\mathrm{live}} \cup \mathrm{dom}\,P_{\mathrm{data}} \]

\[ \boxed{\varnothing \xrightarrow{\ t\ } \mathit{Live} \xrightarrow{\ h\ } \mathit{Ready} \xrightarrow{\ t\ } \varnothing} \]

| Step | Live handle | Data | By |
|---|---|---|---|
| request | created | initialised | \(t\) |
| intermediate event | kept | updated | \(h\) |
| completion event | removed | final outcome recorded | \(h\) |
| consumption of the final outcome | — | removed | \(t\) |

Consumption is not a mere read: it is the **logical consumption** of the result into the agent's computation, committed
atomically with whatever \(t\) did with it — \(P_{\mathrm{data}}' = P_{\mathrm{data}} \setminus \{u\}\) together with the change to \(S\) and
\(D\). If the commit fails, the promise stays `Ready`. Anything still needed afterwards belongs in \(D\). Every outcome
(`Ok`, `Failed`, `Cancelled`, `Unknown`) is consumed the same way; consuming several at once (all of a set, the first that
succeeded, a quorum) is ordinary computation of \(t\). A promise is a **transient** object: created when an external
execution is requested, gone when its final result has been consumed. Storage reclamation and duplicate suppression are
engine implementation matters; the one model rule is that an **absent UUID is never recreated** by a late event.

## 7. Frames and propagation

\[ \boxed{F = \mathit{FrameId} \rightharpoonup \mathit{Frame}} \qquad \mathit{Frame} = (\mathit{Continuation}, \mathit{LocalData}, \mathit{Status}) \]

So that handling an event does not disturb the business flow, a handler that needs more computation or outside action for an
event creates a frame; \(t\) progresses frames, requesting effects as needed, and removes a frame when done. Frames are a
**map, not a strict stack**: which frame (or the main flow) progresses is decided by what is runnable, and the continuation
keeps only the return relation — so a frame waiting on another frame's result cannot deadlock the others. Returning is not
restoring a past context: data and observations reflected meanwhile stay.

**Callbacks and propagation.** \(\mathit{Callback} : \mathit{Value} \to \mathit{EffectIntent}\) is a restricted effect reference for
answering the original interaction. Passing an event to the parent is an ordinary effect requested by \(t\):

\[ \mathit{Propagate}(e) = \mathit{Send}(\mathit{parent}(a), e') \qquad \mathit{id}(e') \ne \mathit{id}(e) \quad \mathit{origin}(e') = \mathit{origin}(e) \quad \mathit{callback}(e') = \mathit{callback}(e) \]

The forwarding effect has its own promise, which tracks only delivery. A callback that carries a **duty to answer** may not
disappear — wherever it is held, in a frame or in \(D\) — until it is answered or the duty has been safely handed on. The
engine guarantees the consistency of that responsibility and authority; whether to answer or forward is the agent's decision.

## 8. Hierarchy

\[ \boxed{\mathit{parent} : \mathit{AgentId} \to \mathit{Principal}} \qquad \mathit{Create}_a(b) \Rightarrow \mathit{parent}(b) = a \]

Fixed at creation, acyclic; every chain of parents reaches a user in finitely many steps. Creation is a downward effect;
handing on responsibility is an upward event. A parent manages its children's executions and can never change their context.

## 9. Lifecycle

\[ \boxed{L = \mathit{Active} + \mathit{Stopped} + \mathit{Ending}(\mathit{Outcome}) + \mathit{Ended}(\mathit{Outcome})} \]

| Lifecycle | Transition | Handler |
|---|---|---|
| Active | normal computation | ordinary events |
| Stopped | stopped | control events |
| Ending | ending work | ending-related events |
| Ended | none | none |

STOP, CONT and TERM are handled at the commit boundary of the current computation; **KILL** is the engine's one privileged
operation that revokes the right to execute at once.

**Ending resolves or transfers obligations.** \(\boxed{\mathit{Ending}(a) \Rightarrow \mathit{ResolveOrTransferObligations}(a)}\): when
ending starts, every callback with a duty to answer that \(a\) holds — in frames or in \(D\) — is answered or handed to
\(\mathit{parent}(a)\). Otherwise a parent holding a child's question while waiting for that child to end would wait forever.
An ordinary end then resolves the executions \(a\) owns; a forced end cancels logically and fences, without promising that
outside work physically stops. When an agent ends, the effect that created it completes:
\(\mathit{Ended}(b, o) \Rightarrow \mathit{Completion}(u_b, o)\).

## 10. The engine

\[ \boxed{\Sigma = \mathcal A \times K} \qquad \mathcal A : \mathit{AgentId} \rightharpoonup \mathit{Agent} \]

\(K\) holds the engine's records — executions, deliveries, identifiers, authority — and the **evaluation memo** (below). The
behaviour of users and the outside environment is a nondeterministic input to \(\Sigma\). Each agent changes only by three
operations, each applied atomically and only when valid:

\[ \hat t(q, x) = (q, t(x)) \qquad \hat h(q, x) = h(q, x) \qquad \mathit{enqueue}_e(q, x) = (q \oplus e, x) \]

**What runs when.** The handler is driven by events, the transition by state. For each agent the engine runs
\[ \boxed{\begin{gathered} h \text{ when there is an event it has not handled: the queue is non-empty and } (q, x) \text{ differs from its memo} \\ t \text{ when there is a state it has not evaluated: the agent computes and } x \text{ differs from its memo} \end{gathered}} \]
taking turns when both are ready; neither ready means the agent is idle. The engine's own steps—the orderly end of an
ending agent that owns nothing open, and KILL—come first. Each commit of one can make the other ready: a recorded result
changes \(x\); a requested effect later brings a completion event.

**Concurrent arrivals are preserved.** A handler runs on a snapshot \(q_s\); events \(e\) that arrive meanwhile are kept by the
commit: \(\boxed{(q_s \oplus e, x) \longrightarrow (q_s' \oplus e, x')}\) where \(h(q_s, x) = (q_s', x')\) — a handler's result is
applied as dispositions on the events of its snapshot, never by overwriting the queue.

**Rest, and how the engine knows it.** \(\boxed{\mathit{Rest}(q, x) \iff t(x) = x \land h(q, x) = (q, x)}\). The engine cannot know a
fixpoint without evaluating; so it records, in engine space (never in \(X\)), the last input it evaluated \(t\) and \(h\) on and
the result. It evaluates \(t\) again only when \(x\) differs from the memo, and \(h\) only on events not yet tried on the current
\(x\). A fixpoint need not exist — \(t(x_0) = x_1,\ t(x_1) = x_0\) computes forever — so the kernel guarantees not termination
but:

\[ \mathit{Rest} \Rightarrow \mathit{Idle} \qquad\qquad \mathit{ContinuouslyEnabled} \Rightarrow \Diamond\,\mathit{Scheduled} \quad (\text{fair scheduling}) \]

\(\mathit{Rest} \Rightarrow \mathit{Idle}\) concerns evaluation: an ending agent at rest that owns nothing open still takes one
engine step, its end, and is then idle for ever. Fair scheduling alone does not keep a stream of events from starving
\(t\) — evaluating \(t\) is possible only while the engine is idle, and an event may be waiting every time — so **the engine
alternates \(t\) and \(h\) when both are runnable**; with alternation neither starves the other.

## 11. Axioms

**Agent space:**

| Axiom | Statement |
|---|---|
| purity | \(t\) is a pure function |
| validity | only results satisfying \(\mathit{Valid}_T\) are committed |
| isolation | it does not access another execution's internal state |
| input opacity | it observes neither the queue nor the engine's state |
| effect-only interaction | every action on the outside is a new live promise |
| observation by consumption | outside results are read only through \(P_{\mathrm{data}}\), and consuming one removes it in the same commit |

**Engine space:**

| Axiom | Statement |
|---|---|
| identity | identifiers are unique and never reused; an absent UUID is never recreated |
| atomicity | context changes and event consumption are atomic; concurrent arrivals are preserved |
| durability | committed information and intentions are never lost |
| serialization | one agent's logical computations are serialized |
| handler purity and validity | handlers are pure, create no effects, and commit only within \(\mathit{Valid}_H\) |
| conservation | outstanding executions, unconsumed results and duties to answer are never dropped arbitrarily; ending resolves or transfers them |
| single settlement | an execution's final outcome is fixed once |
| authority | events, callbacks and control rights are checked |
| fairness | a computation that stays runnable is not excluded forever |

## 12. The whole model

\[ \boxed{\begin{gathered} \mathit{User} \subseteq \Omega \qquad \mathit{Agent} = T \times H \times X \times Q \qquad X = I \times L \times S \times D \times P \times F \\ P = P_{\mathrm{live}} \times P_{\mathrm{data}} \qquad t : X \to X \qquad h : Q \times X \to Q \times X \qquad \varnothing \xrightarrow{t} \mathit{Live} \xrightarrow{h} \mathit{Ready} \xrightarrow{t} \varnothing \end{gathered}} \]

## 13. What the verification proves first

| Layer | Scope |
|---|---|
| objects | agent, effect, event, promise, user, frame |
| one agent | \(t\), \(h\), enqueue, consumption, quiescence |
| interaction | creation, parenthood, callbacks, propagation, lifecycle |
| durable engine | durability, failure recovery, concurrency, fencing, delivery |

First targets for one agent: **context and queue isolation** (enqueue never changes \(x\); concurrent arrivals survive a handler's
commit), **observation conservation** (a ready result stays until \(t\) consumes it; consumption is atomic with its use; an
absent UUID never returns), **fixpoint quiescence** (rest ⇒ idle; no evaluation without a changed input), and **deterministic
effect creation** (\(O_t\) and its UUIDs are functions of \(x\)).

| Previous property | v2 property |
|---|---|
| JoinSoundness | ObservationSoundness — \(t\) consumes only ready results |
| JoinPersistence | UnobservedDataRetention — a ready result stays until consumed |
| JoinOnce | ObservationCommitIntegrity — a result is consumed once, with its use |
| Drop, GC transparency | gone — consumption removes; NoResurrection — absent UUIDs never return |
| ActivationConservation | NoLostWake |
| StayDoesNotReenter | FixpointQuiescence |
| RequestConservation | CallbackResponsibilityConservation |
| handler action authority | TransitionHandlerSeparation (\(\mathit{Valid}_T\), \(\mathit{Valid}_H\)) |
| DispatchAlternation | SchedulingFairness |

## 14. Settled by the verification

1. **Frame scheduling.** Which frame (or the main flow) progresses is \(t\)'s own, pure choice. Between \(t\) and \(h\) the
   engine alternates when both are runnable (§10).
2. **Queue selection.** A handler takes the queue (or a prefix of it) as its snapshot, disposes only of the events its
   lifecycle admits (§9's table) and keeps the rest in order — so a stopped agent still sees CONT behind a completion.
3. **Events of native executions.** Native executions accept no events in 0.0.2; they only complete. A send to an absent
   target fails its own promise; an event that reaches an ended agent stays in its queue and its duty is refused.
4. **Forced ending.** KILL ends the agent and its whole subtree at once. Requests committed but not yet executed are never
   executed; the duties the killed agents hold or have queued are refused with outcome `Cancelled`; native executions they
   own are cancelled logically — their late completions change nothing.

Formalising the model also fixed four details, stated in the sections above: a handler never changes a live handle, it
only retires it on its completion (§4); `Ending` records the outcome the end will have — finish `Ok`, fail `Failed`, TERM
`Cancelled` — and KILL ends `Cancelled` (§9); the duties an agent holds are engine-visible callback tokens in \(D\) or
\(F\), and accepting an event with a callback is holding it (§7); event identities are unique, so the store keeps each
delivered event once (§3).

## 15. What v2 and v2.1 changed

| Before (v1 and the elaborated plan up to B16) | v2.1 |
|---|---|
| `Executable = Agent + Effect`; effects as a kind of thing | effects and events are directions; executions are agent or native, with one contract |
| state and event handlers that both act | \(t\) computes and acts; \(h\) receives and observes; work an event needs goes through a frame |
| join, \(J\), drop; read marks and GC (v2) | \(\varnothing \to \mathit{Live} \to \mathit{Ready} \to \varnothing\): consuming a final result removes the promise |
| type signatures as the safety boundary (v2) | validity predicates \(\mathit{Valid}_T\), \(\mathit{Valid}_H\); the engine commits only valid results |
| effect requests as a separate output | the new live promises of \(t(x)\), with UUIDs determined by \(x\) |
| held requests \(H\), request routing, escalation | events with callbacks; propagation; duty-to-answer conservation; ending resolves or transfers |
| the evaluation obligation \((entry, r, v)\) | rest as the common fixpoint; an engine-space evaluation memo to discover it |
| frames as a stack (v2) | frames as a map with continuations |
| lifecycle `active`, `stopped`, `faulted`, `terminating`, `done`, `killed` | Active, Stopped, Ending, Ended(Outcome) |
| users implicit | \(\mathit{User} \subseteq \Omega\), a free principal at the root of every parent chain |
