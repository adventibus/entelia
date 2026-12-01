# TLA⁺ models (v2.4)

Checked with TLC (`v1.7.4`) through the `agent-formal-verify` plugin's runners: the `.matrix` lists the runs, properties
and reach witnesses; the `.mutations` the planted bugs that must be detected.

| Module | What |
|---|---|
| `AbstractV24.tla` | the atomic semantics of one agent of `core.md` v2.4, as in the Lean agent model, at a checkable size: its interactions (`st[k]` is the Lean location), transition commits with a revision, the declared handler, a native worker's end, reflection, the orderly end, KILL, outside messages |
| `DurableV24.tla` | **T5**: the store-backed, concurrent engine — engine workers under leases with epochs that evaluate on a snapshot and commit by compare-and-swap on the view version, crashes, lease expiry, a transactional outbox of native intents, an idempotent provider whose acknowledgements may be lost, physical worker ends reported by request id (fenced after KILL), messages arriving (boundedly, or for ever), and the engine's alternation of transition and handler. It must refine `AbstractV24` |

## Correspondence with Lean (`formal/lean/Entelia/Model/`)

| `AbstractV24` | Lean |
|---|---|
| `st[k]` ∈ none / live / comp / ready / fin | the interaction's location `Loc` (open: `pin`/`own`/`queued`; `comp`; `ready`; `fin`) |
| `ARequest`, `AConsume`, `ABeginEnd` | `Commit` with `Req.spawn`, `Req.consume`, `Req.beginEnd` (the revision `rev` moves) |
| `AHandle` | `Handle` (Active, a declared message) |
| `ANativeEnd(k)` | `ProtoStep.nativeEnd` (closes the worker's subtree, resolving its creation ref) |
| `AReflect(k)` | `ProtoStep.reflect` |
| `AFinish` | `ProtoStep.finish` (queued messages without an EventRef go with the box) |
| `AKill` | `ActorStep.kill` by the parent (`closeSubtree`) |
| `AArrive` | an outside principal's `ActorStep.send` |

## Correspondence with the Lean concurrent engine (`Concurrent.lean`, T5 for every size)

`DurableV24` is the same engine as Lean's `CStep`, with the mechanisms Lean leaves abstract made concrete:

| `DurableV24` | Lean `Concurrent.lean` |
|---|---|
| `Acquire`, `Expire`, `Crash` (lease, epoch) | `CStep.acquire`, `expire`, `crash` |
| `BeginT` (snapshot of the view) | `CStep.begin` (job = agent and view) |
| `CommitT` with `Fresh` (lease, epoch, view version) | `CCommit` (lease, epoch, *view equality*) — `SnapshotMatches` checks that the view version implements view equality exactly |
| `Abort` | `CStep.abort` |
| `Report`, `Reflect`, `Finish`, `Kill`, `Arrive`, `CommitH` | `CStep.store` with the corresponding agent-system step |
| `Dispatch` (executions counted) | `CStep.dispatch` (executions counted, `dispatch_at_most_once`) |
| repeated `Dispatch` after a lost `Ack` | `CStep.redispatch` |
| outbox, acknowledgements, physical worker ends | not modelled in Lean (TLA⁺ only) |

| Property (TLC) | Lean theorem |
|---|---|
| `Refines` | `concurrent_refines` |
| `SnapshotMatches` | the guard of `CCommit`; `commit_is_evaluated` |
| `DispatchCommitted`, `AtMostOnce` | `dispatch_committed`, `dispatch_at_most_once` |
| `EndedClosed`, `FencedAfterEnd` | `ended_final`, `system_safety` |
| `Reflected`, `RequestsExecuted`, `Completes` with endless messages | `completion_eventually_reflected`, `intent_eventually_dispatched`, `alternation_no_starvation` |

## Properties

| Property | Kind | Claim |
|---|---|---|
| `Refines` | refinement | every durable step is one atomic step of `AbstractV24` or a stutter (T5) |
| `SnapshotMatches` | invariant | a fresh snapshot shows exactly the current view: the view version implements the compare-and-swap on the view |
| `DispatchCommitted` | invariant | a native intent is dispatched only after its commit (`PhysicalDispatch ⇒ CommittedIntent`) |
| `OutboxCommitted` | invariant | every intent in the outbox was committed |
| `AtMostOnce` | invariant | each intent is executed at most once, however often dispatch is retried |
| `EndedClosed`, `FencedAfterEnd` | invariant, action | after the end nothing is open, and late reports reopen nothing |
| `RequestsExecuted` | liveness | every committed intent is executed, unless the agent ended |
| `Reflected` | liveness | every completion is reflected |
| `EventsHandled` | liveness | every message is handled, or dropped by the end |
| `Completes` | liveness | the agent runs its program to the end — also with messages arriving for ever (alternation) |

Liveness assumes finitely many crashes and lease expiries and weak fairness of the engine workers, the provider and the
physical workers (T7: conditional progress). Results hold at the sizes in the matrix (2 engine workers, 2 interactions,
1 crash, 1 lease expiry; bounded or endless messages).

```sh
S=<skill-dir>   # the formal-verify skill of the agent-formal-verify plugin
bash $S/scripts/tlc-matrix.sh "$PWD/DurableV24.matrix"        # 3 runs, 5 reach witnesses
python3 $S/scripts/mutate.py "$PWD/DurableV24.mutations"      # 13 of 13 detected
```
