# Worker packages

Entelia is physically an Engine and Workers; logically, executors and channels. A **worker
package** is a physical deployment unit. It holds a Worker implementation of some program types:
their execution code, their initialization descriptors, what running them requires, and metadata for
deploying them. It is not a collection of executors. Executors exist only by commits. They live in
the journal whatever Worker happens to run them, and each Worker runs one only while it holds that
executor's execution right (Core C7). One package can be installed on many machines and run by many
Workers.

This document is the contract, independent of any language. The Python SDK realizes it (§8; sdk.md
§9). The Engine knows nothing of packages: it sees program types (strings committed with each
state) and Workers that acquire executors.

## 1. Layers

| Layer | Answers | Where it lives |
|---|---|---|
| Package specification | what a package is: its manifest, types, descriptors, state versions, and what may replace it (§3, §5, §9) | this document; language-neutral |
| Package installation | which artifacts are placed, in which environments, and which versions are current | a package host (§11) or a deployment's own installer |
| Worker hosting | which Workers run a package's types, under which credential, with which runtime configuration | the host or the deployment (supervisor, systemd, Helm) |
| System definition | which executors to create and how to connect them | an input to an ordinary executor, or an operator's initial configuration |
| Composition by a system | how a system's executors find and use one another (e.g. SEL's registries, providers and sessions) | that system's executors |
| Engine | what the logical system is: executors, channels, rights, the journal | the Engine |

The layers stay apart: a package is installed and hosted, and its executors run, with no system definition
of anyone else's and no composition by a system such as SEL. SEL is one system that
composes packages; it adds rules of its own on top (its lock, `entelia-sel` `proposals/package-switch.md`).

## 2. Physical and logical stay apart

Installing, starting, stopping or removing a Worker creates, registers, connects and terminates no
executor. Only commits do that: a create, a provider call, a registry call, a transfer, an
environment delivery. Each is made by an executor holding the ends it needs. A running Worker grants
nothing.

| Action | Physical effect | Logical effect |
|---|---|---|
| Install | the artifact is placed | none |
| Start a Worker | it acquires executors of its types | existing executors of those types can run |
| Stop, kill or replace a Worker | the process ends or another takes over | none: executors continue from their committed state |
| Create or provision | none | an executor exists |
| Register or unregister | none | a name leads to an end, or no longer does |
| Terminate | none | the executor ends |
| Restore | none | the logical state returns to a prefix |
| Uninstall | the artifact is removed | none. Executors of its types remain and wait for a Worker |

A package's services are composed wherever an executor has the authority to compose them: Root, a
project's or a session's registry, behind a provider, or handed directly to one executor. Formal
already provides the means: Core C6 (environments E0–E3), C11 (registries), SEL6 (providers). There
is no plugin registry and no privileged install operation. A package never registers itself.

A package may in time ship optional **configuration definitions** (templates of such compositions).
Installing it never runs them. An executor runs one under the authority it holds, like any other
definition (SEL's configurator is an ordinary executor).

## 3. Manifest

```yaml
apiVersion: entelia.adventibus.com/v1
kind: WorkerPackage
metadata: {name: acme/pdf, version: 1.0.0}
compatibility: {api: v1, sdk: ">=0.1"}
programs:
  - type: acme.pdf.reader
    entrypoint: "acme_pdf:Reader"       # the execution implementation (language-specific)
    init: init/acme.pdf.reader.json     # its initialization descriptor (§5), if it has one
    provides: [pdf/v1]                  # its program contract: interfaces its executors serve
    requires: [registry/v1]             # interfaces its executors call
    state: {version: 2, accepts: [1, 2]}  # the state version its code writes, and those it reads (§9)
provides: []                            # for every program of the package
requires: []
permissions: [storage]                  # requested, not granted (§7)
interop: {sel: v1}                      # optional; read by its consumer, never by the SDK
runtime: {language: python, worker: "acme_pdf.worker:serve"}   # worker: an optional runtime
```

Validated when the manifest is read:

- `apiVersion` and `kind`. `metadata.name` and `metadata.version` are required. A name is unique
  among the packages known to a Worker, and a type belongs to exactly one of them.
- `compatibility` has exactly `api` and, optionally, `sdk`. `api` is the Engine API the Worker
  speaks; `sdk` is a version range of the SDK the language uses (`>=`, `>`, `<=`, `<`, `==`, `!=`,
  comma-separated). A package that does not match is refused.
- Interoperability with a particular system goes in `interop`. A Worker that is not part of that
  system never needs it: a plain Core Worker has no `interop`.
- Each program has a `type` and an `entrypoint`. `init`, `provides` and `requires` are optional. A
  type's contract is its own `provides`/`requires` together with the package's.
- `runtime.worker`, if present, names a Worker runtime. Packages hosted by one Worker must agree on
  it.
- `state`, optional per program: `version`, the state version its code writes, and `accepts`, the range
  `[lo, hi]` of versions it reads; without it, version 1 and `[1, 1]`. It is what a replacement is checked by
  (§9).

## 4. Three kinds of dependency

| Kind | Example | Declared by | Met by |
|---|---|---|---|
| Software | a library | the language's distribution metadata | the installer, per Worker environment |
| Physical runtime | a storage backend, a model endpoint, a sandbox, a secret | the package's configuration and documentation | the runtime configuration of the Workers hosting it |
| Logical interface | the executors it calls (`requires: [model/v1]`) | `provides` / `requires` | the composed system, at any time |

A logical requirement is never checked against what is installed beside a Worker: a Worker starts
whatever its packages require. Nor must it be met by the types one plan creates. An executor can
get its services from an existing registry, from another provider, or from an end delivered later,
and these are Formal Core's ordinary composition mechanisms. Static checks are **diagnostics**: they
report types not known here and interfaces a set of types leaves to others (`unknown`, `unmet`).
They never refuse a composition.

## 5. Metadata, initialization, implementation

A Worker reads the metadata of every package known to it. It loads only the implementations of the
types it hosts, plus any trusted initialization component that is explicitly needed. Five things
stay distinct:

| Part | What it is | Where |
|---|---|---|
| Public initialization parameters | the fields a requester may choose, with schemas | the descriptor's `public` |
| Initialization parameters | every field a creator may set, with schemas | the descriptor's `params` |
| Committed state representation | the typed state `⟨τ, s⟩` the spawn copies | built from the descriptor's `state` |
| Provisioning policy | what a given provider lets a given requester set | the provider's own configuration |
| Execution implementation | the code that runs the executor | the entrypoint, only where hosted |

**Declarative initialization.** A descriptor is a data file of the package:

```json
{"type": "acme.pdf.reader",
 "params": {"root": {"type": "string"}, "env": {"anyOf": [{"type": "null"}, {"type": "object"}]}},
 "public": {"root": {"type": "string", "maxLength": 64}},
 "state": {"root": "", "env": null, "pages": 0}}
```

The initial state for given parameters is `state` with those fields replaced, each checked against
its schema; an optional `"all"` schema is then checked against the complete parameter object (the
defaults with the given fields), so rules across fields (this target allows these models) are
enforced. A creator builds the state from the descriptor and spawns it. It never needs the type's
code.

**One schema checker, fail-closed.** Descriptors and provider policies use one checker with a fixed
vocabulary: `type` (JSON's kinds without `number`, plus `"endpoint"` and `"bytes"` for the data
model's own), `enum`, `const`, `anyOf`, `oneOf`, `allOf`, `properties`, `required`,
`additionalProperties`, `items`, `prefixItems`, `minimum`, `maximum`, `minLength`, `maxLength`,
`minItems`, `maxItems`, `pattern`, and the annotations `title`, `description`. A schema with any
other keyword, at any depth, is refused when a descriptor is read, when a policy is configured, and
whenever a value is checked: never ignored. Four checks stay apart: the schema (well-formed
parameters), initiality (below), provisioning authorization (a provider's policy), and physical
backend access (the Worker, at execution).

**A schema check is not initiality.** Core requires every spawned state to be initial for its type
(C9.3 clause 4, `TypedInitialData`). A descriptor is the package author's claim that every state it
builds from schema-valid parameters is initial. The claim covers four things: the program decodes
it, `is_initial` and the invariant hold, and it encodes back to the same bytes. The author's tests
discharge it against the implementation (Python: `initialization.verify`; `initialization.unsettled`
lists the declared predicates that depend on the parameters). A Worker that hosts the
type checks a spawn of it in its own fragments.

A type whose initial states are not exactly what its parameters build has no descriptor. An example
is a type with an initial predicate that depends on its configuration. Such a type is initialized
**programmatically**: by a creator whose Worker has its code, typically a trusted provider for that
type. Programmatic initialization calls the program's own constructor with the parameters as
data-model values (Python: `construct(params)`, by default `initial(**params)`; a typed program
decodes each parameter by its field's codec first), so a type with required inputs needs no default
state. A constructor is deterministic and free of external effects: no backend call, no resource
creation, no clock or randomness; creating an external resource is the executor's execution, under
its Tool contract. The SDK computes it twice and refuses differing bytes, then checks the result as
for a descriptor (initial, invariant, codec round trip); InitLinked is as below.

**Metadata compatibility is not execution compatibility.** The manifest's format (`apiVersion`, which
covers its descriptors) binds every reader. `compatibility.sdk` binds only a Worker that runs the
package's code: a Worker that reads only its metadata builds states from descriptors whatever SDK
the package's own Workers use. `compatibility.api` binds both: the spawn goes to this Engine.

**InitLinked.** Ends a child's state names must be the ones allocated in the creating commit (SEL6).
The creator fills endpoint parameters with the child's own ends, whose names that commit allocates.
The Python `TransitionContext.spawn(type, f)` gives `f` the child's end of the channel to its creator.

**No new operation.** Spawning by type name is an SDK convenience. It is the same two steps as any
typed spawn: `compute(d + v); spawn(v)`. The Engine sees a spawn of a typed state, as before.

## 6. Who does what

| Component | Responsibility |
|---|---|
| `entelia` | this contract; the SDK's realization; the package host (§11): store, environments, credentials, supervised Workers |
| A deployment's supervisor | installs artifacts, runs Workers with their runtime configuration |
| `entelia-app` | the install and configuration experience; it calls the platform, it defines no packaging |
| `entelia-sel` | the standard worker packages and system definitions: a consumer of this contract, with no packaging of its own |
| Engine | nothing of packages |

### 6.1 Worker configuration and backends

Backends — inference servers, object stores, clusters, vaults, MCP servers — are external
infrastructure: deployed and supervised by the deployment, shareable by many Workers and executor
types, never executors and never known to the Engine. There is no backend manager, no global
backend registry, no shared backend base class and no Engine operation for them.

| Concern | Owner |
|---|---|
| running a backend | the deployment, or an external provider |
| **selecting** a backend for an executor | the program's contract: the executor's initial state, an authorized provisioning definition, or a recorded request where the contract allows it |
| **connecting** to it | the Worker running that executor, with its package's adapter |
| its interface | the program's package |
| what an executor may reach through it | the logical contracts (ends, scopes) and the backend's own physical access policy |

**What this contract gives a Worker** — the only generic part, `entelia`'s: a Worker's runtime
configuration, supplied by its deployment, says what it can reach (named services and their
addresses), which adapters it has, and how it resolves secret references. Configuration never
replaces the backend an executor selected; secrets never enter committed state, only references
the Worker resolves.

**No fallback.** A Worker that lacks the adapter or cannot resolve the selected target serves
nothing for that executor through another backend: it gives up the activation and reports why,
without answering or recording an intent, so a suitable Worker takes it.

**Resource identity, not address.** What recovery depends on is the external resource (a bucket, a
model, a runtime), named in committed state where it matters. A new address for the same resource
is an operations change; a name that now reaches a different resource is refused by the Worker,
checked by the resource's own identity, never by equal names or endpoints; moving data is an
explicit migration.

Every backend meaning — target schemas, adapters, effect classes, recovery — belongs to the
program's package (`entelia-sel` `sel-target.md` §6.0 for the standard ones).

## 7. Trust

- `permissions` is a request shown to an administrator. What a package can reach is decided by its
  Workers' runtime configuration (OS confinement, network, credentials) and by the ends the system
  gives its executors. These are two separate authorities, one physical and one logical.
- The types a Worker names in acquire (api.md §3.1) are a scheduling filter, not an authorization. What
  authorizes is the Worker's credential (api.md §2, E-10): a scoped credential with offer classes acquires
  only executors of those classes, and no credential can use a right acquired under another. The host gives
  each package version its own credential, with the package's types as its classes (§11), so a package's
  Workers cannot take another package's executors. The unrestricted Worker token can still acquire any
  executor: a deployment that hosts untrusted packages gives it to no Worker.
- Descriptors and manifests are trusted metadata. A creator relies on a descriptor's claim of
  initiality (§5). Install only packages whose authors you trust for it.

## 8. The Python realization

- A package is a distribution: one entry point per type in the group `entelia.programs`, matching
  the manifest's programs exactly, with `entelia.yaml` and the descriptors in the module's
  directory.
- `ENTELIA_CATALOG` (directories, `os.pathsep`-separated) adds packages known **by their metadata
  only**: a manifest and descriptors, no code. A Worker can create such a type from its descriptor,
  but it cannot host it.
- `entelia.packages`: `installed()` (metadata only, no code run), `hosted(names)` (loads only those
  packages' code), `program(type)` (an implementation, where installed), `descriptor(type)`,
  `initial_payload(type, params)`, `unknown(types)` and `unmet(types)` (diagnostics).
  `entelia.initialization`: `describe`, `verify`, `programmatic`, the schema checker (`check`,
  `check_schema`, `check_descriptor`, `VOCABULARY`).
- `TransitionContext.spawn("type", params | f(end))` creates by type name (sdk.md §4.2).
- `entelia.artifacts`: the artifact rules of §9 for wheels (`wheel_digest`, `installed_digest`, `wheel_manifest`,
  `state_version`, `entry`, `incompatible`); `entelia.host`: the package host (§11).

## 9. Versions, retention, restore

- A package version may keep a type only if it keeps the type's contract. That means: committed
  states decode and mean the same; messages stay compatible; pending calls and recorded intents
  recover as before; resource bindings name the same resources; and the descriptor builds the same
  states. Otherwise it is a new type (`acme.pdf.reader.v2`), rolled out by reconfiguration (Core
  C6.5). No executor is rewritten.
- **A replacement is checked** before it is installed: the same package, every type kept, and each type's
  `accepts` containing every state version its executors may hold, not only the last version's (an executor that
  has not run since an early version still holds that version's state). The recorded entry keeps these as
  `states` (`entelia.artifacts`: `entry`, `incompatible`, `successor`); committed states are never rewritten, so
  none is ever dropped. Installing a package again after an uninstall is a replacement too: its executors stayed.
  A version may not bring a type another package provides, installed or uninstalled (its executors stay). Anything
  else is refused and nothing changes.
- **Two digests.** `digest` names the package's code: its own files, each hashed again from the wheel (or from
  disk, for an installed package) and checked against the wheel's RECORD, so a file changed under an unchanged
  RECORD, or a file the RECORD does not name, is refused. It does not cover the dependencies, which the
  package's environment resolves at install. `file` (the host's) is the sha256 of the artifact's bytes, the
  identity the store keeps it by. What a
  system requires beyond that (SEL: its protocol, operations and effect classes) it checks on top.
- The package store keeps the artifacts the supported restore points need. An uninstall that would
  remove one is refused, and so is a restore whose prefix has a type with no installable package. The host
  removes no artifact at all (§11).

## 10. Status and limits

| Part | State |
|---|---|
| Manifest validation; compatibility (`api`, `sdk`); `interop` separate | implemented |
| Per-type contracts; diagnostics `unknown`, `unmet` (never refusals) | implemented |
| Hosting loads only the hosted packages' code; acquire by type | implemented |
| Declarative initialization from descriptors; spawn by type name; verification against the code | implemented |
| Metadata-only packages (`ENTELIA_CATALOG`) | implemented, as a directory list |
| One schema checker for descriptors and provider policies; fixed vocabulary, unknown keywords refused at any depth; whole-object schemas (`all`) for cross-field rules | implemented (`entelia-sel` `policy.py` uses it) |
| Program constructors (`construct(params)`): deterministic (computed twice), effect-free by contract, InitLinked and the codec round trip kept | implemented; freedom from effects is the author's obligation, not checked |
| Metadata compatibility (manifest and descriptor format) separate from execution compatibility (`sdk`, only for the Worker running the code) | implemented |
| Worker configuration and backends: connectivity, adapters, secret resolution; executors select backends; no fallback; resource identity, not address | specified (§6.1); realized per package in `entelia-sel` (Model first) |
| Tested: a Worker without a type's code creates it in a non-Root registry; another executor discovers and calls it; its Worker is replaced and the executor continues | `entelia-sel` `tests/test_third_party.py` |
| Package catalog (artifact digests, versions, types, state versions) | implemented (§11, `host.json`) |
| Installer: install, update (checked replacement), uninstall, artifact retention, restore checks | implemented for Python (§11); tested with no SEL (`examples/tally`) |
| Signed offline bundles (`.entpkg`: manifest, locked dependencies, artifacts, schemas, licenses, signature) | **not implemented** (platform-design.md §12.2) |
| Per-package environments | implemented (§11: one per package version) |
| Permissions enforced by the runtime (OS confinement, network) | **not implemented**: `permissions` is still a request shown to an administrator |
| Execution rights scoped per Worker | implemented (E-10); the host issues one credential per package version |
| Optional configuration definitions shipped in a package | **not implemented** |

## 11. The package host (Python)

`entelia.host.Host(home, engine, admin_token, sdk=…)` installs packages and runs their Workers. It needs the
Engine's admin API only for credentials, and nothing of any system: no definition, no registry, no SEL.

| Operation | What it does | Logical effect |
|---|---|---|
| `install(wheel)` | refused if a type is another package's (installed or not), or, for a package recorded here before, unless it reads every state version its executors may hold (§9); checks the manifest as a Worker does; keeps the wheel in `store/`; makes `envs/<package>@<version>` (`uv`) with that wheel, the SDK and the package's own dependencies, nothing of another package, and checks that the installed files are the wheel's (§9 digest); records it in `host.json` | none |
| `start(name, workers, config)` | adds the version's credential if it has none (`pkg-<package>@<version>@<digest8>@<random>`, its types as classes); runs `workers` processes `python -m entelia.worker_cli --packages <name>` of its environment, named `<credential>/<i>` | its executors can run |
| `supervise()` | starts again every Worker of a running package that has exited; on a new host, first replaces the credential it finds (below) | none: executors continue from their committed state |
| `update(wheel)` | refused unless the replacement reads every state version its executors may hold (§9) and brings no type of another package; else installs it, stops the old Workers, disables the old credential (revoking the rights held under it), and starts as many Workers of the new version under a new one | none |
| `stop(name)` | SIGTERM, then SIGKILL of the Worker's process group after a grace period | none |
| `uninstall(name)` | stops its Workers and disables its credential; keeps its artifact and environment | none: its executors wait for a Worker |
| `restore_problems(types)` | the types of a restored system with no installed package, and recorded artifacts missing or changed in the store | — |

`sdk` is the SDK wheel installed beside the package; any other dependency comes from the package's own metadata,
resolved by `uv` from the index, or from local wheels with `index=["--find-links", <dir>]` (add `"--offline"` for
no network). A package built on SEL depends on `entelia-std`, so its wheels must be found that way.

A credential is never reused: a new version, or hosting again after an uninstall, gets a new one. A package's
environment holds nothing of another package. What the host keeps is in `host.json`, read again at every step,
so a host that stops is replaced by another on the same `home`; its `supervise` starts the Workers that should
run.

**A host that dies.** One host per `home`: it holds `host.lock` while it lives (a second host is refused; a dead
one's lock is free at once). Its Workers run in sessions of their own and may outlive it, so a new host never adopts
them: at its first `supervise` (even with no package running: a host that died uninstalling its last package left a
credential behind) or `stop`, or before it first runs, retires or makes a credential (its first `start`, `update`
or `uninstall`), whichever comes first, it disables every credential an earlier host made, whether `host.json` records it (a
package of any status) or only its token file is there (made, then the host died before recording it), and runs
the packages under new ones. A credential the Engine does not know (its store restored from a backup taken before
it was added) holds no right and is passed over. Disabling revokes the rights held under the old credentials, and a Worker refused for a
disabled credential gives up (worker.md §4.4), so the old Workers can neither hold nor get an executor and exit by
themselves. Executors lose nothing: they continue from their committed state under the new Workers.

`host.json` records what should run (`status`) before the host acts on it. An `update` that dies part way leaves
either the old version or the new one, with the status it had; an `uninstall` records `uninstalled` first. The next
host's `supervise` brings the Workers to what `host.json` says.

What it does not do: confine Workers (OS sandboxes, network policy), sign or verify bundles, or choose where
Workers run on more than one machine. Those are a deployment's (Helm, systemd), which can use the same artifacts,
digests and credentials.
