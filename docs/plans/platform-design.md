# Platform design: packages, runtime, system definitions, backends

Status: **direction approved on 2026-12-11, with the refinements of the second review folded in
(§10); repositories and distributions decided the same day (§12).** M2-A (packages, type-aware
acquire, Worker pools) is implemented (#50); the rest is not. It adds no Formal semantics and changes no Engine
semantics. One Engine API extension is approved: type-aware acquire (§4).

The goal of Milestone 2 is a complete, independently deployable SEL-based Agent System, not only a
reference implementation or a set of acceptance witnesses. A deployment of the SEL distribution
alone is a working Agent System. Executor packages written by others can be installed and used
without changing the Engine, the SEL programs or the Agent. The App is an interface to that
system. It implements none of the system's functions. Entelia's own programs do the logical
composition, and existing infrastructure supervises the processes: no second orchestration
platform is built next to Entelia.

## 1. Components

| Component | Responsibility | Does not |
|---|---|---|
| **Engine** | the Formal execution model: executors, channels, rights, journal, restore | know packages, backends, tenants |
| **SDK** | writing executors: Program API, Raw API, Worker runtime | know SEL or backends |
| **SEL** (distribution) | the standard Agent System: protocol, contracts and the standard programs, as packages | assume a storage, sandbox, identity or model technology |
| **Server** | running a system: the Engine process, the package store, Worker hosting, the gateway | edit the Engine's logical state |
| **App** | user and administrator interface; on the desktop, also the process supervisor | implement Agent System functions |

There is no separate Manager. Creating, connecting, registering and stopping executors are already
done by Entelia programs: Spawn and Providers, Registry, `dup`/`xfer`, Session Provider, Auth,
Stop/`term`. What is missing is physical: installing packages and keeping Worker processes running.

### 1.1 Three lifecycles

| Object | What it is | Its lifecycle is managed by |
|---|---|---|
| Executor | a logical, durable actor | Entelia programs (spawn, `term`); journal and restore |
| Engine process | runs the logical system from its store | OS, Kubernetes or the App |
| Worker process | runs executors under rights; replaceable | OS, Kubernetes or the App |

A Worker dying does not end an executor. Restarting one does not create one. A supervisor keeps
enough Workers alive for the installed program types. It never rebuilds the executor graph: the
Engine reopens its store and goes on from the committed state.

### 1.2 Three kinds of state

| State | Source of truth | After a failure |
|---|---|---|
| logical (executors, channels, payloads, committed data) | the Engine's store and journal | Engine reopens the store; restore is explicit |
| physical (installed packages, Worker pools, configuration) | the data directory or the Helm release | the supervisor restarts processes |
| external (workspace files, buckets, PVCs, vault entries) | the backend | the backend's own durability; restore never undoes it |

## 2. Three definitions

| Definition | Answers | Who carries it out |
|---|---|---|
| **Executor package** (`entelia.yaml`) | which programs exist, and what they need to run | Server (install), Worker (load) |
| **Runtime configuration** (`runtime.yaml`) | which Workers run where, with which backends and credentials | App supervisor, systemd, Helm |
| **System definition** | which executors to create and how to connect them | an ordinary Entelia program, started by an administrator |

The journal records what the system actually became. The three definitions are inputs; none of them
is the logical state.

## 3. Executor packages

### 3.1 Manifest

```yaml
apiVersion: entelia.adventibus.com/v1
kind: ExecutorPackage            # or SkillPackage (§7.2)
metadata: {name: entelia/workspace, version: 0.1.0}
compatibility: {protocol: sel/v1, sdk: ">=0.1"}
programs:
  - type: std.workspace          # the program type committed with every state (§3.3)
    entrypoint: entelia_workspace:Workspace
provides: [workspace/v1]         # interfaces (SEL contracts) the programs serve
requires: []                     # interfaces they call
configuration: {schema: schemas/config.json}   # the Worker-side configuration (backends, §6)
permissions: [storage]           # requested, not granted
runtime: {language: python, artifact: entelia_workspace-0.1.0.whl}
```

The Server reads the manifest without running the code. `permissions` is a request shown to the
administrator. What is actually granted is decided by the runtime configuration and by the ends
the system hands out.

Four steps stay distinct, and none implies the next:

| Step | What it establishes | Done by |
|---|---|---|
| install | the code is in the package store | Server |
| hosting | a Worker can run the package's types | runtime configuration |
| provisioning | an executor of a type exists | a Provider, through a call |
| registration | a name in a registry leads to it | a Registry, through a call |

### 3.2 Loading

Programs are found through the Python entry point group `entelia.programs`. A Worker is started
with the packages it hosts, for example `entelia-worker --packages entelia/agent,entelia/model`.
This replaces today's hard-coded lists (`entelia_std.standard.PROGRAMS`, `__main__`). Packages do
not import each other's internals. They cooperate only through channels, calls and registries. The
shared library is the SEL protocol and base (`protocol`, `Std`).

### 3.3 Program types and versions

A program type names a contract, not only a state encoding. A new package version may keep the
type only if it keeps all of these:

- every state the type has committed decodes and means the same;
- the messages it reads and writes (protocol) stay compatible with its peers;
- pending calls and recorded intents (SEL4) recover as before: a call outstanding before the upgrade
  is answered or settled after it;
- its external resource bindings (§6) still name the same resources;
- its program contract (what it promises to callers) holds.

- **A compatible change** is a new package version under the same type.
- **An incompatible change** is a new type (`std.workspace.v2`). It is rolled out by
  reconfiguration (Core C6.5): a new service is created and registered under the name, new lookups
  reach it, and existing ends keep the old one until it finishes. No executor is rewritten.
- **Retention:** the Server keeps the package artifacts that the supported restore points need, not
  only those that live executors use. Restore can bring back a type no live executor has. An
  uninstall that would remove an artifact a supported restore point needs is refused. Before a
  restore, the Server checks that every type in the target prefix has an installable package, and
  refuses the restore otherwise.

### 3.4 Splitting `entelia-std`

The first SEL release is a monorepo (`packages/`) of independently built packages. Proposed first
split: `core` (Registry, Provider, Admin User), `session` (Session Provider, User, gateway),
`agent`, `workspace`, `sandbox`, `model`, `mcp`, `auth`, `interaction`. The shared `entelia-std`
keeps the protocol, `Std` and the contract checkers. Skills and workflow come later (§9).

## 4. Runtime configuration

```yaml
engine: {store: ${DATA}/store}
backends:                        # bindings, the same for every Worker; committed states name them
  tenant-storage: {adapter: filesystem, root: ${DATA}/workspaces}
  default-model:  {adapter: anthropic, credential: anthropic-api-key}   # a reference, resolved by the Worker
  local-exec:     {adapter: bwrap}
workers:
  - {name: core,  packages: [entelia/core, entelia/session], replicas: 1}
  - {name: agent, packages: [entelia/agent, entelia/model], replicas: 4}
  - {name: tools, packages: [entelia/workspace, entelia/sandbox, entelia/mcp], replicas: 2}
gateway: {listen: 127.0.0.1:8790}
```

Backend *bindings* are deployment-wide (§6): every Worker of the deployment resolves a given
binding the same way. Only local details (paths, sockets, credential files) may differ by host.

It is realized by the desktop supervisor (entelia-app `desktop/src/supervisor.js`, which already
starts the server and its Workers, restarts them with backoff, and never re-initializes a store),
by systemd units, or by a Helm chart (Engine with a persistent volume, Worker Deployments, secrets,
ingress). Helm and the supervisor manage processes only, never executors. A Worker may also run
elsewhere (a GPU host) with its own credential. Whoever runs it supervises it.

**Finding: Worker pools need type-aware acquire.** Today `acquire` offers any runnable executor
(`api.md` §3.1). A Worker without that type acquires and then releases it (`worker.md` §2 step 3).
With pools, a pool lacking a type keeps taking and returning those executors, which wastes
acquires and delays them. Two options:

- **A.** Every Worker hosts every installed package. This works today, but there are no pools.
- **B (Engine API).** `acquire` takes an optional `types: [τ…]`, and the offer policy only offers
  executors of those types. This is an offer-policy filter, which the spec already leaves to the
  implementation ([I]); it is not a semantic change.

**Decision: B, in M2-A**, together with the packages. There is no interim stage in which every
Worker hosts everything. A Worker declares the types it *supports*; that is a scheduling hint, not
an authorization. Which executors a Worker credential may *run* is a separate matter (§8), and
the filter grants nothing.

## 5. System definitions

### 5.1 What one declares

```yaml
name: standard-agent-system
create:
  model:     {type: std.model, under: root}
  workspace: {type: std.workspace, under: root, init: {root_scope: "/"}}
  sessions:  {type: std.sessions, under: root, ends: [model, workspace, sandbox, mcp, auth], move: [workspace.root, auth.admin]}
register: {root: [model, workspace, sessions]}
expose: {sessions: sessions}
```

### 5.2 How it is carried out

A definition is interpreted by an ordinary program, the **configurator**. It is a Program API
workflow in the `core` package. The Admin User starts it and gives it a *delegated* management end:
the Admin User asks Root for a new admin end (`grantAdmin`, SEL5.2) and transfers that one. The
bootstrap admin end stays with the Admin User (Core C11.1); it is never transferred. A
configurator can also be given no admin end at all and send its requests through the Admin User. Each step is an ordinary call (`create`, `provision`, `register`, a
transfer), and the configurator waits for the answer before the next step. A name in the
definition is a reference that the configurator resolves to an end it legitimately holds. It is
never a channel by itself, and a definition grants nothing its runner does not hold. Because it is
a program, a configuration that is half done survives Worker and Engine restarts and continues from
the committed state.

Today's `standard.configure()` is exactly such a definition, hard-coded. It becomes
`definitions/standard-agent-system.yaml`, run by the configurator.

### 5.3 What it is not

- **No reconciliation by default.** A definition is applied once. Executors it didn't declare are
  not removed, and executors that ended are not re-created. To change a system, run another
  definition (rebinding by C6.5). A program that does reconcile is a policy someone chooses to run.
- **Restore** rolls the logical configuration back. Installed packages stay. The Server reports a
  mismatch (a type in a live state with no installed package, or an installed package no state
  uses), and never re-applies a definition on its own.
- **Not Formal.** SEL6 leaves the configuration language out of scope. It stays an implementation
  spec unless interoperation shows a contract is needed.

Definitions compose: `standard-system`, `tenant-environment`, `personal-agent`, `coding-agent`. Each
is run by someone, with only the ends that person holds.

## 6. Backends

An executor's role is its SEL contract: Workspace SEL11, Sandbox SEL12, Auth SEL9, Model/MCP SEL15
and SEL16. Its backend is a library inside its Worker, chosen by the runtime configuration. A local
Workspace and an S3 Workspace are the same program type with different backends. Today's
`entelia_std.adapters` is the seed of this layer.

- **What is committed, what is configured.** An executor's committed state names its logical
  external resource and its backend binding. The Worker's configuration resolves these to physical
  endpoints, adapters and credentials:

  | committed state | runtime configuration |
  |---|---|
  | resource identity (`workspace-001`) | where it is (path, bucket, PVC) |
  | backend binding (`backendRef: tenant-storage`) | which adapter, which endpoint |
  | sandbox runtime identity | runtime API address |
  | model definition (`anthropic/claude-…`) | API key |
  | credential reference | the credential |

  Any Worker that acquires the executor must reach the same resource: a Workspace never changes its
  storage because another Worker runs it. A Worker that cannot resolve a binding the executor names
  does not run it: it releases the right without committing and reports the binding as
  unresolved. Secrets stay outside committed data (H_cred).
- **Capabilities are described.** A backend publishes what it supports (rename, random write,
  locking) in the service's description (§7.1). No backend claims more than it does.
- **Security claims are per backend.** Host shell (bash, PowerShell, WSL) is a tool with *no*
  isolation and never claims SEL12's H_S. It is allowed only on the desktop profile, with the
  user's approval. bwrap, container and remote sandboxes each state what they isolate.

### 6.1 Auth: three parts

| Part | Question | Backends |
|---|---|---|
| Identity | who is it? `u = (issuer, subject)` (SEL2) | embedded local OIDC provider (desktop); Keycloak, Entra ID, Okta |
| Authorization | what may they do? (`session:create`, `sandbox:execute`, …) | local policy; IdP groups and roles; an external policy engine (OPA) |
| Credentials | access to external resources | OS keychain; Vault or OpenBao; cloud IAM/STS; OAuth connectors |

The Auth service returns credential references. The Worker that uses one resolves it when it needs
it, and secrets never enter the journal. Withdrawing a permission in the policy doesn't take back
ends already handed out. That case is handled by session renewal, re-checks in the services, and
credential expiry. Each service states which one it uses.

### 6.2 Workspace

- **Longer lived than sessions.** Tenant, user and project workspaces outlive sessions. A session
  gets a narrowed scope through `narrow`/`attach` (SEL11), transferred to it, never inherited by
  lookup or `dup`.
- **Attach or provision.** A workspace can be an existing folder, bucket or PVC that is attached, or
  a new one that is created. Creating or deleting an external resource is not part of a commit. It
  follows the Tool discipline (SEL4: intent recorded, idempotent request id, `uncertain` when the
  outcome is unknown).
- **Writes from the sandbox.** With a read-write attachment, a sandbox writes into the workspace.
  The pairing decides how (host path, bind mount, PVC mount, sync to S3). Sync has its own conflict
  and failed-upload policy and doesn't claim a shared volume's consistency. Restore never undoes
  external writes (C3.7).

### 6.3 Profiles

| | Desktop | Standalone | Cluster |
|---|---|---|---|
| store | SQLite | SQLite | persistent volume (one writer) |
| supervision | App | systemd or containers | Kubernetes |
| identity | local OIDC | OIDC | Keycloak or the company IdP |
| credentials | OS keychain | Vault | Vault or IAM |
| workspace | local filesystem | filesystem or S3 | PVC, SeaweedFS or S3 |
| sandbox | host (approved) or bwrap/container | container | remote or isolated runtime |

The desktop profile needs no external infrastructure.

## 7. A general Agent

### 7.1 Discovery with descriptions

An installed tool is usable without changing Agent code only if the Agent can find it and knows how
to call it. Registry *membership* (SEL5.4 member records) is not discovery: a member need not be a
callable service, and a service need not be a member. Discovery uses:

- the Registry's `list(filter)` (implemented), for the names a session can reach;
- SEL15 operation descriptions with input and output schemas, an effect class and the backend's
  capabilities. Today descriptions are free-form;
- an Agent harness that builds the model's tool list from the session's registry and descriptions,
  not from fixed names (today: `model`, `workspace`).

### 7.2 Skills are data

A SkillPackage (`SKILL.md`, scripts, references) is installed by writing its files into a workspace
scope, as an ordinary Workspace call. It is not an executor. The Agent lists skills in the scopes it
has been given and reads the ones it needs. A skill that requires `sandbox` grants nothing: the
Agent uses a sandbox only if its session holds one.

## 8. Multi-tenancy

A tenant is a registry subtree plus policy, not a new executor type. Two kinds of isolation are
different and are not mixed up:

| Situation | Structure |
|---|---|
| many users on the standard SEL | one Engine |
| several organizations on trusted packages | one Engine; per-tenant registries, policy, resources |
| a tenant installs its own executor code | a separate trust domain: its own Workers and credentials, or its own Engine |
| tenants who do not trust each other run code | strong runtime isolation and separate execution access, or separate Engines |

 Each service has a scope:
global (model provider), tenant (shared workspace, shared skills), user (personal workspace and
credentials), session (interaction, session registry, sandbox) or task (agent, one-off sandbox).
**A scoped service is its own executor:** the Provider and the physical backend are shared, the
logical service is not. A sandbox is made per session (or task) by a provider and bound, through
its handover end, to that scope's workspace end; nobody outside the scope holds an end to it. An end
is never authorized by its name: names are neither secret nor proof of delegation. An
installed package is available to a tenant only once an administrator has created its service
there and the tenant's policy allows it.

**Untrusted code** is its own security boundary. Today one Worker token may run any executor,
and logical channel separation is not process isolation. Credentials scoped to program types would
not isolate tenants, since two tenants may both run `std.agent`. Until execution access by tenant is
designed, untrusted code runs behind a separate Engine. Trusted multi-tenant deployments share one.

## 9. Stop

Stopping a Worker or the App never ends an executor. To end an Agent's work, a user sends Stop
(C3.5) through the App. The Agent's cooperative policy:

- it admits no new task;
- it settles existing work by its actual state. A call whose answer cannot matter (a read, a lookup)
  is abandoned. A call with an external effect is awaited, or reported as not known, never as
  undone;
- the task is answered with what actually happened, which is not necessarily `uncertain`. The
  Tool `uncertain` contract (SEL4) is the tool's and is not borrowed for the Agent's stop;
- it commits its results, returns or closes its ends, and terminates under the existing conditions
  (`term`: no ends, `n = 0`, closed view).

No new signal, mandatory lifecycle or Engine primitive is added.

## 10. Decisions (2026-12-11)

1. **Direction:** approved: the five components, no Manager, logical and physical lifecycles kept
   apart, the journal as the source of truth for the logical system.
2. **Worker pools:** type-aware acquire approved as an Engine API extension, implemented in M2-A.
   Supported types and authorized execution access are distinct.
3. **Tenancy:** one Engine for trusted implementations; separate Engines or strong isolation for
   untrusted code (§8).
4. **Packages:** approved, in a monorepo; compatibility and retention as §3.3.
5. **Backend bindings:** resource identity and binding committed, resolution configured (§6).
6. **System definitions:** run by ordinary programs, no implicit reconciliation, C11.1's
   bootstrap end never transferred (§5.2).
7. **Discovery:** `list` with SEL15 descriptions; member listing not required (§7.1).
8. **Stop:** cooperative, as §9.
9. **Identity:** OIDC, a small local provider on the desktop, external providers (Keycloak) on
   servers; identity, policy and credentials kept separate.

## 11. Roadmap and acceptance

| Step | Work | Done when |
|---|---|---|
| M2-A | package manifest, entry-point loading, `entelia-std` split into packages, `entelia-worker --packages`, **type-aware acquire** | the standard system runs from packages on Workers hosting different packages; no executor is offered to a Worker that does not support its type; no hard-coded program lists |
| M2-B | configurator and system definitions; `configure()` becomes `standard-agent-system.yaml`; delegated admin end | the standard system is built by running a definition; it survives Worker and Engine kills mid-way; the bootstrap end stays with the Admin User |
| M2-C | SEL15 descriptions with schemas, discovery by `list`, general Agent harness, subagent provisioning, cooperative Stop | a third-party tool package is installed, registered by a definition, then discovered and called by the Agent, with no change to the Engine, SEL or Agent code |
| M2-D | backend contracts and representative implementations (below), backend bindings | the same system passes the acceptance scenarios on at least two backend combinations; a Workspace reached by two Workers resolves to the same resource |
| M2-E | identity (local and external OIDC), policy, credential mediation; tenants and sessions | two tenants on one Engine, confinement checked (SEL-21 checker); session create, authorize, end; per-user workspaces outlive sessions |
| M2-F | runtime profiles: desktop supervisor, systemd, Helm; package retention and restore checks | integration and failure tests on each profile; a restore that needs a missing package is refused |
| M2.5 | App: packages, definitions, workers, tenants screens; installer | — |

Representative implementations in the standard distribution (M2-D, M2-E). Each sits behind a
backend contract; the aim is good contracts with one or two real implementations each, not every
vendor:

| Area | Implementations |
|---|---|
| identity | local OIDC provider, external OIDC (Keycloak) |
| credentials | local secure store (OS keychain), a Vault-compatible manager |
| workspace | local filesystem, S3-compatible storage, Kubernetes PVC |
| execution | host execution (explicitly authorized, no isolation claimed), containers, OpenSandbox |
| model | Anthropic, OpenAI-compatible |
| MCP | stdio, Streamable HTTP |
| skills | install, discover, load, authorized execution |
| agent | dynamic tool discovery, workspace work, subagent provisioning, user interaction |
| session | create, authorize, end; persistent per-user workspaces |

PR #47 (SEL programs) and PR #48 (Program API) are the foundation. Their programs move into
packages in M2-A without changing behaviour.

Contract gaps kept for the phase that implements each (`entelia-sel` `milestone-2-status.md`; no separate audit):

| Item | Phase |
|---|---|
| SEL10: a resolved prompt asked again returns the recorded resolution | before M2-C |
| H_NR: no non-repeatable invocation starts after its activation ended | before M2-D |
| MCP effect classes and idempotency guarantees | M2-D |
| Workspace write consistency and recovery, matched to the backend's real guarantees | M2-D |
| Credential-reference authorization and lifetime | M2-E |
| Exposure alias recovery after restore | before M2-E |

M2-A acceptance, as approved: independently packaged programs are loaded and executed by different
Worker pools on the same Engine, with recovery after Worker replacement and no hard-coded global
program list. The Oracle checks that histories conform; it does not show that every SEL security
contract holds, which the contract checkers and the items above address.

## 12. Repositories and distributions (decided 2026-12-11)

Engine, SDK and SEL were developed together to check the implementation against the Formal model.
Their directions and release cycles now differ. Keeping Workspace, Sandbox, OIDC, MCP, model
adapters, skills and the Agent harness in `entelia` would turn the Engine repository into an
Agent framework. What evolves independently gets its own repository; what evolves together
shares one. Five repositories, each depending only on the published artifacts of the ones above
it in this table:

| Repository | Identity | Holds |
|---|---|---|
| `entelia-formal` | theory | the formal model, specification, Lean proofs |
| `entelia` | execution platform | Engine, Store, server, oracle, SDK, Execution API, Worker runtime, type-aware acquire, the **generic** package manifest, loader and `entelia-worker` |
| `entelia-sel` | standard Agent System | the SEL protocol, Registry, Provider, Session, Agent, Workspace, Sandbox, Auth, Model, MCP, Interaction, gateway, backend adapters, system definitions, skills, SEL contract checkers and end-to-end tests |
| `entelia-console` | developer and administrator tool (formerly `entelia-app`) | executor graph, channels, state, journal and restore, rights and Workers, registries, packages; generic management without SEL, SEL management when SEL is present |
| `entelia-app` (new) | the product and its deployments | `ui/` (chat, agents, workspaces, workflows, skills, interaction, settings: the SEL User API and OIDC only), `common/` (runtime, package manager, configuration, platform adapters), `desktop/` (Electron, supervisor, runtime bundle, installers), `server/` (hosting, OCI images, Helm, Compose, integrations), `profiles/` (`desktop`, `standalone`, `kubernetes`), `release.lock` |

What changes each one: `entelia-formal`, the theory and execution semantics; `entelia`, the
executor and SDK; `entelia-sel`, the Agent System and its executor ecosystem; `entelia-console`,
development, observation and debugging tools; `entelia-app`, the user experience and product
deployment.

- **The Engine knows no Agent.** A system on it may be agents, workflows or any stateful
  distributed program. `entelia` passes its whole test suite with no SEL code.
- **The package format is generic.** Manifests (`kind: ExecutorPackage`), entry-point loading and
  `entelia-worker --packages` belong to `entelia`: any executor package installs and runs the same
  way, SEL or not. A package may name the Worker runtime it needs (SEL's adds the H_NR right
  tracking and alias binding).
- **The console is a tool, not a control plane.** Each target keeps its own manager: programs for
  executors, the Engine for the journal, the supervisor or Kubernetes for processes. Closing the
  console changes nothing. Its administrator credential is separate from users' OIDC
  credentials: the journal holds every user's data.
- **One product, several deployments, one repository.** Desktop and server ship the same `ui/` and
  the same SEL; they differ in identity (local OIDC or external), workspace storage, process
  supervision (built-in supervisor, systemd, Kubernetes), UI hosting (Electron or a web server)
  and format. Separate repositories would only complicate frontend and gateway compatibility,
  versions and integration tests. Build and deployment units stay independent: the desktop
  installer holds nothing of Kubernetes, the server images nothing of Electron. The product's
  installer builds on the SDK's generic loader and manifest format.
- **One release, several artifacts.** An `entelia-app` release fixes the Engine, SDK, SEL and UI
  versions and builds every artifact from that combination: Desktop (DMG, NSIS, AppImage),
  Standalone (offline archive), Cluster (OCI, Helm). `release.lock` records it: component
  versions, artifact hashes, OS and architecture, Python ABI, dependencies, and the
  compatibility of Engine API, store schema and SEL protocol. No artifact needs a download after
  install. Repositories release in order: `entelia`, `entelia-sel`, `entelia-app`.
- **The console stays separate.** It works without SEL and serves Engine developers and operators,
  not users; the app may offer administrators a way into it.

### 12.1 Inference is outside Entelia

The Model service is an ordinary Tool that calls an **OpenAI-compatible endpoint** (backend,
endpoint, model, credential reference). Entelia keeps the Agent harness, conversation, tool calls,
durable state and journal. The inference engine (llama.cpp, vLLM, Ollama, or a hosted API) keeps
weights, GPUs, KV cache, batching and scheduling, and none of its state enters the journal. A
desktop distribution may ship and start an inference process, but that is process management
only. Distribution, inference runtime and model weights are three separately updated artifacts.

### 12.2 Self-contained distributions

No distribution assumes Python, pip, uv, Node.js, Docker or WSL on the user's machine, nor network
access during installation.

- **Bundled runtime.** A relocatable CPython (python-build-standalone) per OS and architecture;
  the standard packages pre-installed in a verified environment; a wheelhouse for repair and
  additional installs; `uv` as a small binary for offline installs. Workers run with the bundled
  interpreter in isolated mode (`-I`): no system `PYTHONPATH`, no user site packages.
- **One Python process per pool,** running many logical executors; not one per Agent.
- **Offline package bundle** (`.entpkg`): an archive, not a new Python format, holding
  `entelia.yaml`, a hash-pinned `requirements.lock`, the wheels of the package and all its
  dependencies, optional native binaries, schemas, skills, licenses and a signature. Install:
  verify signature, hashes, OS and SDK compatibility; prepare an environment from the bundled
  interpreter; install from the bundled wheels only (`--offline --no-index --require-hashes`,
  binary wheels only); start its Worker; configure the system through a provider and a registry.
  A missing artifact refuses the install and names it, and nothing is fetched.
- **Environments per dependency set.** The standard packages share one verified environment;
  other packages get their own environment from the same interpreter. A virtual environment
  isolates dependencies, not code: untrusted code still needs physical isolation (§8).
- **Program and data are separate.** The application directory is immutable (Engine, interpreter,
  bundled packages, default definitions). The user data directory survives updates: store and
  journal, workspaces, installed packages, and the package versions and interpreters that
  supported restore points need (§3.3).
- **Builds per OS and architecture,** native wheels included; Windows NSIS, macOS DMG (signed and
  notarized, the interpreter and native libraries included), Linux AppImage or tar.gz. Features that
  differ by OS (isolation: bubblewrap on Linux) state their support explicitly.
- **Server images** are built from the same packages and versions, with nothing installed at
  start; an air-gapped set adds OCI image archives, the Helm chart and the backend images.
- **Offline installation is not offline inference.** A fully offline distribution also ships an
  inference runtime and at least one redistributable model (§12.1), with further model packs
  installable offline.

Acceptance for M2.5, on clean machines with no Python, Node.js, pip or uv and the network cut:
install; first start; local sign-in; the standard system configured; an Agent task on a local
model; workspace files created and changed; a skill run; an external package installed offline
and used; a Worker killed and recovered; sessions and workspaces kept across an app restart; a
journal restore after an offline update.

### 12.3 Order of work

1. Merge #47–#50 into `develop`: the verified M2-A baseline.
2. Create `entelia-sel` from that baseline (a fresh repository, its first commit naming the
   `entelia` commit it came from) and remove the SEL code from `entelia`.
3. Move the generic package loader and `entelia-worker` into the `entelia` SDK. `entelia` passes
   every test without SEL, and `entelia-sel` runs its end-to-end tests against a released or
   built `entelia-server` binary.
4. Rename `entelia-app` to `entelia-console`.
5. Continue M2-B to M2-E in `entelia-sel`.
6. Create `entelia-app` (new), holding the desktop (M2.5) and server (M2-F) deployments.

**Status (2026-12-11).** Steps 1–4 done: #47–#50 merged (`02ce4aa`); `adventibus/entelia-sel`
holds the SEL library (`entelia_std` renamed `entelia_sel`), the packages, their tests and the SEL
documents (`programs.md`, `security.md`, `user-api.md`, `integration-review.md`, the Milestone 2
plan and status, cited above by name); the SDK holds `entelia.packages`, `entelia-worker` and the
test harness `entelia.testing`; `entelia-app` is `entelia-console`. Step 6 brought forward at
the maintainer's request: `entelia-app` (new) exists with its layout and no code yet. The
separate `entelia-desktop` and `entelia-server` repositories, created the same day, were folded
into it and deleted. Next: step 5.

