# entelia-std — standard Core and SEL programs

Worker programs for Entelia systems, independent of any application and of physical Worker
identities: every Worker hosting `entelia_std.PROGRAMS` can run any of them. Specification:
[`docs/spec/programs.md`](../../docs/spec/programs.md); security obligations:
[`docs/spec/security.md`](../../docs/spec/security.md); the user-facing boundary:
[`docs/spec/user-api.md`](../../docs/spec/user-api.md); status:
[`docs/plans/milestone-2-status.md`](../../docs/plans/milestone-2-status.md).

| Module | Contents |
|---|---|
| `protocol` | messages, the keyed envelope `call(κ, q)` / `reply(κ, q, out)`, references, RegistryRef |
| `base` | `Std`: intake by message kind, keyed calls from a committed counter, C6.1 environment acceptance, work queue |
| `tool` | `ToolService`: the Tool record (T0–T3) and the invocation rule of each effect class, H_NR included |
| `registry` | names → endpoints; `lookup` by `dup` or `derive`; `resolve` with upstream forwarding; descriptions and `list(filter)`; `register`, `grantAdmin`, `create`; member records and `migrateOut` |
| `services` | Model, Workspace (scopes, narrowing, attach), Sandbox (non-repeatable), MCP, Auth (credential references), User Interaction (identity channels) |
| `session` | Session Provider (exposed `sessions`) and the User executor (exposed `session.<id>`) |
| `agent` | the standard pure, step-local Agent and its model-driven tool loop |
| `adapters` | local implementations of the external hypotheses: assertions, policy, vault, storage, sandbox runtimes (`local`, isolating `bwrap`), MCP stdio client, scripted models and the Claude model adapter |
| `runtime` | `serve()`: a `StdWorker` on the SDK's activation hooks — the current right (H_NR), the per-right invocation cache, alias binding under the current right (G2), configuration per Worker |
| `gateway` | the user-facing HTTP gateway (outside the model) |
| `provider` | the configured provider (SEL6): `prov(type, def)`, `InitLinked`, E3 `Pending(h)` |
| `admin` | the administrator's User executor (exposed `admin`): keyed calls through its ends, answers in its data |
| `checks` | contract checkers over a committed history: Tool records, ingress, TableGranted, confinement, member records, acyclicity (SEL-A) |
| `standard` | `PROGRAMS`; `m0()` (`{u, Root}`) and `configure()` (the operator's calls through Root); the demonstration model script |

```sh
python -m entelia_std worker <engine-url> <worker.token> <worker.json> [name]
python -m entelia_std gateway <gateway.json> <port>
```

Tests (`tests/`): a real `entelia-server` behind the recorder, Worker processes, the gateway; each
history checked on the oracle. `ENTELIA_SERVER_BIN` and `ENTELIA_ORACLE_BIN` as for the SDK.

```sh
cd programs/python && python -m pytest tests -q
```

The local adapters are for one machine and tests. The `local` sandbox runtime is **not** an
isolation boundary; `sandbox_runtime: bwrap` is ($H_S$, security.md §5). The model is a script
(`echo`, `summarize`) or Claude (`script: claude`, with the optional `claude` extra installed and the
SDK's own credential, `ANTHROPIC_API_KEY` or `ant auth login`, in the Worker's environment).
