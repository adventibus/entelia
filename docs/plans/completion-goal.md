# The completion goal: Engine, SDK, SEL

Given by the owner on 2026-12-18. The measure for every stage of [`engine-sdk-sel.md`](engine-sdk-sel.md) §5. Not in it: the app, UI, installers,
Kubernetes, releases and tags, the 72-hour run.

> Build a formally faithful execution engine, a minimal and natural executor SDK, and a complete SEL implementation that demonstrates
> durable, distributed, recoverable computation without introducing semantics outside the Entelia model.

## Principles that do not change

1. Formal is the only measure of the semantics.
2. The Engine manages state, context, right and commit, and knows no application semantics.
3. A Worker runs the program on the right and local view the Engine gave.
4. Within an activation nothing new is observed from outside.
5. With `StandardExecutor` one activation computes one control state, in as many commits as it likes.
6. Every committed state is a valid start of a new activation.
7. The implementation object is stateless; durable state is what is committed.
8. Executors interact through channels and endpoints only.
9. The SDK knows nothing of SEL, and SEL nothing of the Engine's inside.
10. What an external effect guarantees is between its executor and its service.
11. An uncertain outcome is never taken for success or failure.
12. No abstraction, unused code or second interface is kept for compatibility.

## Done means

| | |
|---|---|
| Engine | One right per executor; no commit under an ended one; commits atomic, durable, applied once; nothing that arrives meanwhile lost; replay restores the state; no idle delay after a failure. Modules kept apart by types and by who may change what. The performance limits as they are; 1, 4, 16, 64 Workers, one and several Engines, memory and disk, one and several commits, 100 to 10 000 exposed executors measured, with the time to run again after a failure |
| SDK | Two levels: `entelia.raw` and `entelia` (`StandardExecutor, State, Message, Endpoint, handle, state, Worker`). Typed contexts, clear errors, tests without an Engine, guide and examples. Gone: `when`, `Fragment`, `Keyed`, `moves`, `Transaction`, rule priority. No workflow, effect, future or wait added |
| SEL core | Registry, Provider, Admin, Configurator: register, look up, remove, resolve upward; capabilities passed and limited; an executor and its endpoints made in one commit; rights of administrators checked; members move; repeated requests and crashes make nothing twice; ended executors and channels cleaned up |
| SEL services | Model, Tool, Workspace, Sandbox, MCP, Auth, Interaction, Session: each runs and recovers alone, and reads no other's state |
| Agent | Reasoning, discovery of tools and skills, parallel tools, approval and questions, subagents with less capability, context, archive and compaction, credentials and consent, plans, streaming, stop, cancel, close, late answers, unknown effects recorded, told, settled, and the right to settle them passed on; runs on when its Worker dies. No workflow runtime of its own |
| External effects | Each backend declares `read`, `idempotent`, `deduplicated` or `nonrepeatable`. Nonrepeatable: the intent is durable before the call, and it is never repeated on an unclear outcome. The ledger outlives a restore. Not promised: that no call starts after a right was taken away |
| Tests | Replay of 100 000 commands with its coverage; all mutants of Engine and of SEL's contracts found; Engine, SDK (Python), examples, SEL, system; recovery at every main commit; the failures of §6.2 of the goal made for real; the ten Agent scenarios with a real model |
| Quality | Clear responsibilities, public and internal apart, one word for one thing (Formal's), no hidden errors, recovery visible in the code, documents that say what the code does |
| Review | The owner accepts the final commits and their evidence, before any merge |

**Changed by the owner on 2026-12-18:** the Python SDK is the reference SDK of this goal. Rust and TypeScript SDKs are not part of it
(none existed; the goal had assumed they did): they are later, separate work on the same Worker API.

The ten Agent scenarios: plain conversation; several Tools at once; approval (no Worker held); files in Workspace and Sandbox; a subagent with
less capability; a Worker killed in the middle; a user silent for long; an unknown effect told and settled; the Agent's end; a long
conversation without growth.

## Where it stands (2026-12-18)

Every row but Review is checked on the final commits: [`completion-evidence.md`](completion-evidence.md) gives the commits, the
results and the limits stated. Two corrections in it: parallel tool calls are verified with scripted models only, the real model
having made one call at a time; and the time to run again after a Worker is gone is measured (about the reaper's 1 s interval
here), not a bound. Review is open: nothing is merged until the owner accepts.
