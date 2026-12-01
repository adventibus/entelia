# Guarantees

What the entelia 0.0.2 execution model promises, and what it does not. The model is
[`formal/execution/core.md`](../formal/execution/core.md); its formal account is
[`formal/paper/entelia-model.tex`](../formal/paper/entelia-model.tex). Each guarantee below is proved in Lean 4 for every
agent program, or model-checked with TLC; [`formal/property-map.md`](../formal/property-map.md) names the proof or check
and the planted bug that breaks it.

## One agent

| What | Guarantee |
|---|---|
| a step | is atomic: the transition, a handler run, the engine's end, or KILL — each committed whole, or not at all |
| validity | the engine commits only valid results: a transition never writes an outcome, never changes or drops a live execution, never forges a duty; a handler never starts an execution, never changes a live handle, never touches a ready result, never inserts or reorders an event |
| arrivals | an arriving event never changes the context; events that arrive while a handler runs are kept |
| results | a ready result stays, unchanged, until the transition consumes it; a live execution ends only by its own completion |
| identities | requests are named from the agent's counter — exactly the range it advanced over, a function of the context; an identity once used and absent never returns |
| lifecycle | active, stopped, ending, ended; STOP, CONT and TERM are applied by the handler at a commit boundary; only KILL pre-empts; neither the transition nor the handler ends an agent |
| stopped | a stopped agent computes nothing and keeps every event that is not a control |
| ending | an orderly end happens only when nothing is outstanding and no duty is held; an ended agent never changes |
| duties | a callback with a duty to answer never disappears: it is held, queued, or answered or handed on by the agent's own request |
| quiescence | at rest the engine evaluates nothing; it re-evaluates only after a change; an arrival wakes the handler |

## The system

| What | Guarantee |
|---|---|
| each agent | evolves only by its own steps; a parent never changes a child's context |
| hierarchy | every execution's chain of parents reaches a user; parenthood is fixed at creation |
| settlement | a native execution settles once; an agent's end is reported to its parent once, as the completion of the request that created it, with its outcome |
| ending | an orderly end owns nothing open: every child agent has ended, every native execution has settled |
| callbacks | every open callback has a responsible holder (an agent, or a user it was handed to); it is answered at most once; the duties of an ended or KILLed agent are refused with `cancelled` |
| authority | a control reaches an agent only from its parent chain or its user |
| progress | a committed request can always be executed; an end can always be reported |

## The durable engine

| What | Guarantee |
|---|---|
| refinement | with workers, crashes, lease expiries, lost acknowledgements and repeated deliveries, every committed step is a step of the model |
| commits | a stale worker — after a crash, a lease expiry, a concurrent commit, the end or KILL — is fenced by compare-and-swap |
| outbox | a transition's requests are recorded in its commit and executed after it, each once (providers are idempotent by request identity) |
| delivery | each event is stored once, however often it is delivered |
| fencing | after the end or KILL nothing is executed and nothing is committed |
| liveness | every committed request is executed unless the agent ended; the agent completes its program or stays stopped by an operator |
| scheduling | the engine alternates the transition and the handler when both are runnable, so a stream of events cannot starve the agent's own work, and its work cannot starve the events |

## What is not promised

- **The outside world.** A provider may never settle; the agent then waits and stays resumable, never stuck.
- **Liveness without its assumptions.** Liveness needs finitely many crashes and lease expiries, fair workers and store,
  and providers that settle what they executed.
- **Sizes.** The durable engine is model-checked exhaustively at small sizes (stated in the property map); the agent
  and system guarantees are proved for all sizes.
- **Policies above the model.** Fault policies and retry budgets, priorities, deadlines and the data plane must refine
  this model; they are verified with the implementation.
