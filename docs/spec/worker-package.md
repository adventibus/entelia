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

## 1. Four layers

| Layer | Answers | Where it lives |
|---|---|---|
| Worker package | which program types a Worker can run, how to initialize them, what running them requires | a deployment's package store |
| Runtime configuration | which Workers run where, with which backends, resources and secrets | the deployment (supervisor, systemd, Helm) |
| System definition | which executors to create and how to connect them | an input to an ordinary executor (e.g. SEL's configurator) |
| Engine | what the logical system is: executors, channels, rights, the journal | the Engine |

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
typed spawn: `comp(d + v); spawn(v)`. The Engine sees a spawn of a typed state, as before.

## 6. Who does what

| Component | Responsibility |
|---|---|
| `entelia` | this contract; the SDK's realization; the platform installer and package catalog (planned) |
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
- The types a Worker names in acquire (api.md §3.1) are a scheduling filter, not an authorization. A
  worker token can acquire any executor. Until execution rights are scoped per Worker, run untrusted
  packages against a separate Engine or trust zone.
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

## 9. Versions, retention, restore

- A package version may keep a type only if it keeps the type's contract. That means: committed
  states decode and mean the same; messages stay compatible; pending calls and recorded intents
  recover as before; resource bindings name the same resources; and the descriptor builds the same
  states. Otherwise it is a new type (`acme.pdf.reader.v2`), rolled out by reconfiguration (Core
  C6.5). No executor is rewritten.
- The package store keeps the artifacts the supported restore points need. An uninstall that would
  remove one is refused, and so is a restore whose prefix has a type with no installable package.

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
| Package catalog (artifact digests, versions, types, state schema versions) | **not implemented** |
| Installer: install, uninstall, artifact retention, restore checks | **not implemented** |
| Signed offline bundles (`.entpkg`: manifest, locked dependencies, artifacts, schemas, licenses, signature) | **not implemented** (platform-design.md §12.2) |
| Per-package environments; permissions enforced by the runtime | **not implemented**; the tests separate environments by hand |
| Execution rights scoped per Worker (untrusted Workers) | **not implemented**; not a logical change |
| Optional configuration definitions shipped in a package | **not implemented** |
