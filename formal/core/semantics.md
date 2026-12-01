# Core semantics (step 02)

Status: **formalised and audited twice** in `formal/lean/Entelia/Core/Core.lean`. Each agent runs the program of its own
environment (`Prog : Env → Program`). Linking checks uniqueness and capabilities. Children narrow capabilities and
data access. Grants are bound to the current instance. Retention is by holders. See semantics plan §8.
- **State and steps.** The Core state is the agent system (`AState`) together with 𝓡, 𝓑 (definition, implementation,
  capabilities, bindings, configuration, scope, data access), 𝓒, 𝓦 and 𝓜 (grants, objects, retention).
- **No bypass.** Execution happens only through `Act`: users' own requests, agents' commits, handlers and engine
  handling, protocol steps that end no native, and native requests and ends under their current assignment and epoch.
- **Proved:**
  - `act_reach` / `core_reach_refines` (C9: every Core step is an execution-model step, each agent running its own program);
  - `valid_step` / `core_valid` (C1, C3, C4 tree, C6, C7, 𝓜);
  - `created_linked` (C3 and C4 at creation);
  - `env_stable` (C5);
  - `management_keeps_execution` (C8).
- **By construction:** C2, since `childEnv` and `create` do not depend on the kind; M2, through the premises of
  `Act.native` and `Act.nativeEnd`.
- **Abstract:** schemas are interface hashes, and configuration values are opaque.
Originally drafted for formalisation ([semantics plan](../../docs/plans/0.0.2-semantics.md), step 02). This document
defines the Core state, its operations and its invariants precisely enough to formalise in Lean
(`formal/lean/Entelia/Core/`) and to implement without deciding semantics implicitly. The execution model it extends is
[`../execution/core.md`](../execution/core.md) (v2.4, with the v2.5 items of [`../execution/v2.5.md`](../execution/v2.5.md)).

---

## 1. State

\[
\Sigma_\mathrm{Core} = \Sigma_\mathrm{Exec} \times \mathcal R \times \mathcal B \times \mathcal C \times \mathcal W \times \mathcal M
\]

| Space | Definition | Owner |
|---|---|---|
| \(\Sigma_\mathrm{Exec}\) | the execution model's `Sys` | the engine |
| \(\mathcal R\) registry | `defs : DefKey ⇀ Definition`, `status : DefKey → {published, deprecated, retained}` with `DefKey = (name, version)` | the engine; changed only by registry operations |
| \(\mathcal B\) environments | `env : ExecId ⇀ Env` with `Env = (defKey, implHash, config, bindings, caps, scope)` | the engine; written once, at creation |
| \(\mathcal C\) capabilities | `caps` inside `Env`, plus `principalCaps : Principal ⇀ CapSet` for users and applications | the engine (users and applications: by management operations) |
| \(\mathcal W\) workers | `workers : WorkerId ⇀ Worker` with `Worker = (offers : Set ImplHash, caps : Set Req, conn : connected | gone)`; `assign : ExecId ⇀ (WorkerId, Epoch)` | the engine |
| \(\mathcal M\) data | `objects : ObjectId ⇀ (hash, refs)`, `grants : GrantId ⇀ WorkspaceGrant`, `retain : ObjectId → Nat` | the engine (metadata only; bytes are in providers) |

A `Definition` consists of:
- an interface: name, version, `defHash`, input and output schemas;
- an implementation: `implHash`, and agent or native;
- imports and slots;
- required capabilities and a workspace requirement;
- a policy.

`Bindings : ImportName ⇀ DefKey × ImplHash`; a slot maps to a list of those. `CapSet` is a set of named rights, partially
ordered by inclusion.

**Logical state vs the outside world.** Bytes of objects and files, worker processes, provider connections and
credentials are not in \(\Sigma_\mathrm{Core}\). Only their identities, and the logical facts the engine relies on, are.

---

## 2. Operations

Every operation has the form \(\mathit{Op} : \Sigma_\mathrm{Core} \times \mathit{Input} \to \Sigma_\mathrm{Core} +
\mathit{Rejection}\). It is atomic: on success one commit, on rejection no change.

### 2.1 Registry (management; \(\pi_\mathrm{Exec}\) unchanged)

| Op | Guard | Effect | Rejection |
|---|---|---|---|
| `register(d)` | caller has `registry.write`; `d` validates (schemas, imports well-formed, agent graph \(\mathit{Valid}_A\)); key `(d.name, d.version)` free, **or** bound to the same `defHash` and `implHash` (idempotent) | `defs[k] := d`, `status[k] := published` | `invalid`, `conflict` (same key, different hash), `forbidden` |
| `deprecate(k)` | `k` registered | `status[k] := deprecated`: new links refuse it; existing envs unaffected | `unknown` |
| `retire(k)` | no live `env` names `k` | `defs[k]` removed | `in_use` |
| `discover(provider, ds)` | the provider is registered | `register` for each new `(name, version, hash)`; a changed schema for an existing key is a **new version**, never an overwrite | per definition, as `register` |

### 2.2 Linking and creation (an execution operation)

`create(p, k, args, config, linkSpec, scope)` by principal `p`:

1. **Resolve** `k` to a published definition `d`.
2. **Configure:** `c := merge(d.defaults, profile, config)`, validated against `d.configSchema`.
3. **Link:** for each import and slot of `d`, pick targets from the catalogue snapshot under `linkSpec` (pin, fill,
   restrict, deny, exclude). Each target must be published, schema-compatible, and within `caps`.
4. **Restrict:** `caps := request ∩ caps(p) ∩ scope.caps`. A child never exceeds its parent:
   \(\mathit{caps}(\mathit{child}) \subseteq \mathit{caps}(p)\). The workspace grant follows white paper §14.5.
5. **Commit atomically:** the execution model's `spawn p kind a` (with `a` = intent and arguments), `env[x] := (k,
   d.implHash, c, bindings, caps, scope)`, and the logical workspace grant.

If any of steps 1–4 fails, nothing changes:
- a **root creation** (by a user or application) is rejected;
- an **agent's** `invoke` with an invalid target fails as a request: the batch is refused (white paper §12.2). Invoking
  through a frozen binding cannot fail linking.

`invoke(x, binding, args)` from an agent: `binding` must be in `env[x].bindings`. It creates the bound definition, with
the child's caps \(\subseteq\) `env[x].caps`.

### 2.3 Capabilities

| Op | Guard | Effect |
|---|---|---|
| `authorize(p, r)` | — | true iff `r ∈ caps(p)` (for an execution: `env[x].caps`) |
| `restrict(x, c)` | the caller has management authority over `x` | `env[x].caps := env[x].caps ∩ c` (only ever narrows) |
| `revoke(p, r)` | management authority | removes `r` from `principalCaps[p]`; executions created earlier keep their frozen caps unless restricted (M16) |

### 2.4 Workers and dispatch

| Op | Guard | Effect |
|---|---|---|
| `registerWorker(w, offers, caps)` | worker identity authenticated | `workers[w] := (offers, caps, connected)` |
| `disconnect(w)` | — | `conn := gone`; definitions and bindings unchanged |
| `assign(x, w)` | \(\mathit{Dispatchable}(x, w)\) (white paper §13.3): `x` committed and not ended, `env[x].implHash ∈ offers(w)`, requirements \(\subseteq\) `caps(w)` | `assign[x] := (w, e+1)`; a new epoch |
| `report(w, e, x, op)` | `assign[x] = (w, e)` (fencing, M2) | the execution-model operation `op` of `x` (emit, resolve, forward, end) |
| `recover(x)` | `x` assigned to a gone worker | `assign[x]` cleared; `x` stays open and is dispatched again |

### 2.5 Data

| Op | Guard | Effect |
|---|---|---|
| `publishObject(o, h)` | — | `objects[o] := (h, ∅)`; immutable |
| `reference(o, holder)` / `release(o, holder)` | — | `retain[o] ± 1` (holders: contexts, queues, snapshots, intents, configurations) |
| `gc(o)` | `retain[o] = 0` | `objects[o]` removed |
| `grant(x, g)` | \(g \subseteq\) the authorised access of `x` | `grants[g] := g`, bound to `x`'s epoch |
| `expireGrant(g)` | — | removed. Grants of an ended execution expire |

---

## 3. Invariants

\[
\mathit{Valid}_\mathrm{Core} = \mathit{Valid}_\mathrm{Exec} \land \mathit{Valid}_\mathcal R \land \mathit{Valid}_\mathcal B
\land \mathit{Valid}_\mathcal C \land \mathit{Valid}_\mathcal W \land \mathit{Valid}_\mathcal M
\]

| Invariant | Statement |
|---|---|
| \(\mathit{Valid}_\mathcal R\) | each key has one `(defHash, implHash)`; every `env` names a registered key |
| \(\mathit{Valid}_\mathcal B\) | `env[x]` exists iff `x` exists in \(\Sigma_\mathrm{Exec}\); it never changes after creation; each binding names a registered, schema-compatible definition |
| \(\mathit{Valid}_\mathcal C\) | for every execution `x` with parent `p`: `env[x].caps ⊆ caps(p)` |
| \(\mathit{Valid}_\mathcal W\) | `assign[x] = (w, e)` ⇒ `x` is not ended and `env[x].implHash ∈ offers(w)`; epochs only grow |
| \(\mathit{Valid}_\mathcal M\) | every object referenced from \(\Sigma_\mathrm{Core}\) exists; `retain` counts the references; every grant is within its execution's access |

**Theorems to prove (C1–C9, white paper §25).** For every operation, \(\mathit{Valid}_\mathrm{Core}(\Sigma) \land
\Sigma \xrightarrow{\mathit{Op}} \Sigma' \Rightarrow \mathit{Valid}_\mathrm{Core}(\Sigma')\). In addition:

- management operations leave \(\pi_\mathrm{Exec}\) unchanged;
- `create` and `invoke` project to `spawn`;
- `report` projects to the named execution operation;
- so every Core run projects to an execution-model run (C9).

---

## 4. Atomicity, failure, recovery

- **One commit per operation.** `create` commits spawn, env and grant together (C6). No partial creation is ever
  visible.
- **Rejections** are typed: `invalid`, `conflict`, `unknown`, `forbidden`, `in_use`, `stale` (fencing), `not_dispatchable`.
  None changes state.
- **Crash.** Every operation is either committed or not. On recovery:
  - unassigned committed intents are dispatched again;
  - assignments to gone workers are recovered;
  - environments, bindings and caps are as committed (C5, C8).
- **Fencing.** A report from a stale epoch is `stale`. Writes a stale worker made through an unexpired provider credential
  are outside \(\Sigma_\mathrm{Core}\). This is data fencing, a provider contract.

---

## 5. Formalisation plan

- `Entelia/Core/State.lean` — the spaces, abstract over schemas, hashes and capability sets (a lattice).
- `Entelia/Core/Ops.lean` — operations as partial functions with explicit guards.
- `Entelia/Core/Valid.lean` — the invariants, and preservation for each operation.
- `Entelia/Core/Refine.lean` — \(\pi_\mathrm{Exec}\), and C9 from the execution model's `Step`.
