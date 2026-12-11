# entelia-std — the shared library of the standard packages

The standard Core and SEL programs are **executor packages** in [`packages/`](../../packages/), one
distribution each (`entelia-core`, `entelia-session`, `entelia-agent`, `entelia-model`,
`entelia-workspace`, `entelia-sandbox`, `entelia-mcp`, `entelia-auth`, `entelia-interaction`), each
with a manifest `entelia.yaml` and its programs in the entry point group `entelia.programs`. This
distribution is what they share, plus the `entelia-worker` command. Specification:
[`docs/spec/programs.md`](../../docs/spec/programs.md); packages:
[`docs/plans/platform-design.md`](../../docs/plans/platform-design.md) §3; security obligations:
[`docs/spec/security.md`](../../docs/spec/security.md); the user-facing boundary:
[`docs/spec/user-api.md`](../../docs/spec/user-api.md); status:
[`docs/plans/milestone-2-status.md`](../../docs/plans/milestone-2-status.md).

| Module | Contents |
|---|---|
| `protocol` | messages, the keyed envelope `call(κ, q)` / `reply(κ, q, out)`, references, RegistryRef |
| `base` | `Std`: intake by message kind, keyed calls from a committed counter, C6.1 environment acceptance, work queue |
| `tool` | `ToolService`: the Tool record (T0–T3) and the invocation rule of each effect class, H_NR included |
| `packages` | manifests, entry-point loading, `hosted(names)` for a Worker, `program(type)` to create another package's type by name |
| `adapters` | local implementations of the external hypotheses: assertions, policy, vault, storage, sandbox runtimes (`local`, isolating `bwrap`), MCP stdio client, scripted models and the Claude model adapter |
| `runtime` | `serve()`: a `StdWorker` on the SDK's activation hooks — the current right (H_NR), the per-right invocation cache, alias binding under the current right (G2), configuration per Worker |
| `worker_cli` | `entelia-worker [--packages …]` |
| `checks` | contract checkers over a committed history: Tool records, ingress, TableGranted, confinement, member records, acyclicity (SEL-A) |
| `standard` | `m0()` (`{u, Root}`) and `configure()` (the operator's calls through Root, until system definitions) |

```sh
uv pip install -e sdk/python -e programs/python -e packages/core -e packages/session …   # what a Worker may host
entelia-worker --list
entelia-worker --packages entelia/core,entelia/session <engine-url> <worker.token> <worker.json> [name]
entelia-worker --packages entelia/agent,entelia/model,entelia/interaction <engine-url> …
python -m entelia_session gateway <gateway.json> <port>
```

A Worker loads every installed package (so any installed type can be created by name) and hosts
the ones `--packages` names (all by default). It names their types in acquire, so a pool is offered
only its own types.

Tests (`tests/`): a real `entelia-server` behind the recorder, three Worker pools (control, agents,
tools; `deployment.POOLS`), the gateway; each history checked on the oracle. Every package must be
installed in the test environment. `ENTELIA_SERVER_BIN` and `ENTELIA_ORACLE_BIN` as for the SDK.

```sh
cd programs/python && python -m pytest tests -q
```

The local adapters are for one machine and tests. The `local` sandbox runtime is **not** an
isolation boundary; `sandbox_runtime: bwrap` is ($H_S$, security.md §5). The model is a script
(`echo`, `summarize`) or Claude (`script: claude`, with the optional `claude` extra installed and the
SDK's own credential, `ANTHROPIC_API_KEY` or `ant auth login`, in the Worker's environment).
