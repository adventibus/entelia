# Reference model

The executable specification ([semantics plan](../docs/plans/0.0.2-semantics.md) steps 04–05): not a second production engine, but the smallest runtime the production Core is compared against.

| Directory | Holds |
|---|---|
| `runtime/` | pure reducer, in-memory state, scheduler, crash and restore |
| `programs/agent-general/` | the complete `agent:general` reference program |
| `providers/` | scripted LLM, mock MCP, mock workspace, mock shell |
| `scenarios/` | executable scenarios, faults, crash recovery |

## Running

```sh
(cd reference/runtime/kernel && lake build)        # the kernel oracle: the Lean model, compiled
python3 reference/scenarios/scenarios.py            # agent:general scenarios; writes spec/sdk/vectors/
```

| Scenario | Checks |
|---|---|
| reference trace (`agent-general.md` §18) | skill discovery and loading, steering, approvals (a subagent's approval forwarded to the user by the engine default), a one-shot subagent whose end value reaches its parent (M1), a pending message, `/exit`; every interaction closed; no refusals |
| the trace with a crash at five points | the kernel and contexts are rebuilt from the journal; the result is identical |
| interrupt during a running tool | the child killed, the turn resolved `Cancelled`, a repeated interrupt merged, the next message processed, the history well-formed |
| interrupt while an approval is pending | the approval withdrawn (M21): its EventRef stripped at the user; nothing ran |
| goal continuation and compaction | turns continue until the goal is satisfied; compaction keeps the current turn |
