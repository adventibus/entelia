# Reference runtime (step 04)

The smallest executable form of the semantics. It runs `agent:general` and the reference scenarios, and the production
Core is compared against it. It is not a second engine. See [`reference/README.md`](../README.md).

## Design

| Part | Language | Role |
|---|---|---|
| **Core oracle** (`kernel/CoreLib.lean`, binary `entelia-core`) | Lean — the audited Core's definitions (`childEnv`, `afterAct`, every `CoreStep`) with decided guards, proved sound | the authority the production Core (`core/kernel/src/core.rs`) is compared against |
| **kernel oracle** (`kernel/`) | Lean — the verified definitions themselves (`Sys`, `applyReqs`, the `do*` operations, `holderOf`) compiled to an executable | applies one operation to the state, or refuses it; never decides *which* step happens |
| **driver** (`driver/`) | Python | the scheduler (which enabled step next: agent evaluation, reflection, default handling, finish, provider work), the journal, crash and restore |
| **host** | Python, the canonical SDK (`spec/sdk`) | evaluates state functions and handlers on a view; submits `Transition` / `Handled` |
| **providers** (`../providers`) | Python | scripted LLM, mock MCP, mock workspace, mock shell: native workers acting through the kernel's native operations |

- **Values.** `V = String`: canonical JSON text, so the Lean model's `DecidableEq V` holds and the bytes are exactly the
  canonical encoding (`spec/types`).
- **Protocol** (JSON lines over stdio, driver → kernel):
  - `apply {actor, op}`: an outside or native principal's operation;
  - `commit {agent, view_rev, transition}`: an agent's result, checked as `Commit`, so a stale view is refused;
  - `admit {agent, event, handled}`;
  - `engine {step}`: reflect, observe, default forward or resolve, finish, ignore;
  - `view {agent}`;
  - `dump`.

  Every reply is the new revision, or a typed refusal.
- **Journal and recovery.** The driver journals every accepted command. A crash is simulated at any point: the kernel
  process is killed, a new one replays the journal, and evaluations in flight are discarded and re-run on the restored
  view. Purity makes the result identical; the scenarios check it.
- **Scope of the reference.** The scheduler is deterministic and priority-ordered: it is not round-robin, and fairness
  is not claimed. A driver commit (kernel batch, context, child environments) is one abstract step of a single-threaded
  driver, not a persistent transaction. Linking, capabilities and worker epochs are proved in the Lean Core
  (`formal/lean/Entelia/Core`). The driver checks every Core guard before anything commits, uses the Core's explicit
  intent (`def`, `caps`, `config`, all required) and checks configuration against the definition's `schema`. It checks the
  whole of `LinkOK` (imports, slots and their cardinality, published interfaces, scope, capabilities), and `create`'s
  guards: a published definition, capabilities within the user's, and explicit bindings and scope.
- **Agreement.** Every operation the kernel applies is one of the Lean `Step` / `ActorStep` rules, so the runtime's
  traces are traces of the verified model (`KernelLib.lean` proves each kernel operation a `Step`). The scenarios check
  closure (no open interaction at the end), refusals and results; they do not re-check `Valid` on dumps.
