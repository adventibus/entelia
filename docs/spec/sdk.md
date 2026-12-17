# Python SDK specification

**Status:** approved (Phase 3, 2026-12-07). The public interface of the package `entelia`
(`sdk/python`), Python ≥ 3.11. Levels: `architecture.md` §2.4. Worker behaviour it implements:
[`worker.md`](worker.md). Wire format: [`api.md`](api.md).

Labels: **[F]** formal, **[I]** implementation decision, **[P]** product detail (a library choice).

The SDK is a convenience. Everything it does can be done with the API alone; the Engine checks
everything again and trusts nothing the SDK computed.

**Two levels for developers.**

- **Program API** (§7, `from entelia import Program, State, …`): a program is its state class, its
  handlers, its transitions and its invariants. It is what developers write programs with, and
  what the standard Agent System (`adventibus/entelia-sel`) is written with.
- **Raw API** (§1–§3, §5): wire values, the program-data codec, the HTTP clients and local
  executions with local legality — the Engine's semantics directly, for other program models,
  other runtimes and other languages.

The Standard Program Model layer (§4, `entelia.program`) is what the Program API compiles to: every
commit of a declared program is built by its translation (C9.3). It stays usable directly, for a
program that needs a part the Program API does not derive (a custom codec, a projection).

## 0. Modules and dependencies

| Module | Level | Content |
|---|---|---|
| `entelia.wire` | 0 | value types of the wire model, JSON conversion |
| `entelia.codec` | 0 | deterministic encoding of program data (CBOR) |
| `entelia.client` | 0 | `EngineClient`, `ExternalClient`, `AdminClient` |
| `entelia.execution` | 1 | `Execution`: a local-execution builder with local legality and canonical names |
| `entelia.program` | 2 | `StandardProgram`: the Standard Program Model (Core C9), the translation |
| `entelia.declarative` | Program API | `Program`, `State`, `Message`, the decorators, `Transaction` (exported by `entelia`) |
| `entelia.schema`, `entelia.rules`, `entelia.transaction` | Program API, internal | the parts `entelia.declarative` compiles: `State`/`Message` and their encoding; the decorators and `Idle`; the guard and handler contexts and `Transaction` |
| `entelia.errors`, `entelia.budget`, `entelia.effects` | 1, 2 | the exceptions; the budget of one commit (§6.3); deadlines of external effects (§6.5) |
| `entelia.failures`, `entelia.isolation` | runtime, internal | the classes of failure (§6.4); the process slots (§6.2) |
| `entelia.lint` | tests | the programs that declare no failure contract (§6.4) |
| `entelia.worker` | runtime | `Worker`: the K3 loop, leases, capacity, outcome handling |
| `entelia.packages`, `entelia.initialization`, `entelia.worker_cli` | runtime | worker packages: found by entry point, initialized from descriptors, hosted by `entelia-worker` (§9) |
| `entelia.testing` | tests | the test harness, a pytest plugin: a real server per test, the recorder, the oracle check (§8) |

**What is public.** The modules above that are not marked internal, and in them every name without a
leading underscore. A program, a library of programs or a tool uses nothing else. What a library
needs beyond writing programs is in §7.6; if something is missing there, it is added there.

[P] Runtime dependencies: `httpx` (HTTP client), `cbor2` (encoding), `pyyaml` (package manifests).
Nothing else. No async
framework is required: the Worker uses threads, one per activation, and by default runs each
slot's programs in a long-lived child process (§6.2).

## 1. Values — `entelia.wire` [F, D2, D3, K2.1, K3.1]

```python
Msg = bytes

class Payload:                      # immutable finite multiset of bytes (K2.1)
    def __init__(self, items: Iterable[Msg] | Mapping[Msg, int] = ()) -> None
    zero: ClassVar[Payload]
    def __add__(self, other: Payload) -> Payload          # multiset sum
    def __sub__(self, other: Payload) -> Payload          # raises ValueError unless other <= self
    def __le__(self, other: Payload) -> bool              # sub-multiset
    def count(self, m: Msg) -> int
    def __iter__(self) -> Iterator[Msg]                   # each occurrence, canonical order
    def __eq__, __hash__, __len__                          # len: OverflowError above sys.maxsize
    size: int                                              # the number of occurrences, unbounded
    # attributes cannot be set or deleted; copy/deepcopy return the value itself

@dataclass(frozen=True) class Init:  k: int                          # channel name init(k)
@dataclass(frozen=True) class Alloc: x: int; n: int; i: int          # channel name alloc(x, n, i)
ChannelName = Init | Alloc

@dataclass(frozen=True) class Endpoint:
    chan: ChannelName; sign: Literal["+", "-"]
    @property def dual(self) -> Endpoint

@dataclass(frozen=True) class View:
    data: Payload
    endpoints: Mapping[Endpoint, Payload]                 # owned endpoint -> incoming payload
    def closed(self) -> bool                              # every endpoint's dual is in it

# local steps (D3); field names follow the JSON of api.md §2.3
Comp(data) · Write(ep, rest, value) · Read(ep, rest, value) · Spawn(init, chan, sign)
Dup(via, chan, sign) · Xfer(ep, via) · Close(chan) · Term()
Step = Comp | Write | Read | Spawn | Dup | Xfer | Close | Term

@dataclass(frozen=True) class Right:
    executor: str; worker: str; x: int; n: int; view: View; observed_at: int
```

Every type converts to and from the JSON of [`api.md`](api.md) §2 (`to_json`, `from_json`).
Payloads always serialize in canonical form. Executor identities are opaque strings to the SDK
except in `AdminClient` and tests.

## 2. Program data encoding — `entelia.codec` [I, `architecture.md` §3.7]

```python
Value = None | bool | int | bytes | str | list[Value] | dict[str, Value]

def encode(v: Value) -> bytes          # deterministic CBOR, RFC 8949 §4.2.1
def decode(b: bytes) -> Value          # rejects anything encode would not produce
def typed(type_: str, state: Value) -> Payload     # {encode({"type": τ, "state": s})}
def decode_typed(data: Payload) -> tuple[str, Value] | None
```

- **Data model:** integers from −2^64 to 2^64 − 1 (CBOR major types 0 and 1; larger ones would need tags), byte strings, UTF-8 text (not normalized), arrays, maps with
  text keys only, `true`, `false`, `null`. No floats, tags, undefined, indefinite lengths, non-text
  keys. Arrays and maps nest at most **100** deep (the outermost counts 1; a typed state's own map
  is one of them), so every SDK decodes what any SDK encodes (`cbor2` alone stops at 400). Text
  is valid UTF-8 (no lone surrogates). `encode` raises `EncodingError` on anything else before
  calling the library.
- **Determinism:** `cbor2.dumps(v, canonical=True)` [P]. With text keys only, its key order is
  RFC 8949 §4.2.1's bytewise order of encoded keys, and integers and lengths are shortest.
- **Strict decoding:** `decode` parses, checks the data model, re-encodes, and requires the same
  bytes; duplicate map keys are rejected.
- **Typed state** `⟨τ, s⟩` is the singleton payload `{encode({"type": τ, "state": s})}`;
  `decode_typed` returns `None` unless the data is exactly one such message (SEM `dec`, K2.3).
- **Vectors:** `tests/vectors/encoding/cbor.json` lists values with their exact bytes, and
  `invalid.json` byte strings `decode` must reject. They bind every SDK, not this library.
- **Messages** programs exchange may use any encoding the programs agree on; `encode` is the
  default; the Core protocol's encoding is decided after the integration gate.

## 3. Level 1 — `entelia.execution` [F, D3, K3.2]

```python
class Execution:
    def __init__(self, view: View, x: int, n: int) -> None
    # the view reached so far, and the steps
    view: View | None                    # None after term
    steps: list[Step]
    def next_name(self) -> Alloc         # alloc(x, n, i) for the next step's position i
    # one method per local step; each checks the premise (§4 of engine.md) on the current view,
    # appends the step, updates the view; raises IllegalStep(index, premise) otherwise
    def comp(self, data: Payload) -> None
    def write(self, ep: Endpoint, value: Payload) -> None             # rest := data - value
    def read(self, ep: Endpoint, value: Payload) -> None              # rest := incoming - value
    def spawn(self, init: Payload, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint
    def dup(self, via: Endpoint, sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint
    def xfer(self, ep: Endpoint, via: Endpoint) -> None
    def close(self, chan: ChannelName) -> None
    def term(self) -> None               # also checks n == 0 and that the initial view is closed
    def spawn_typed(self, program: StandardProgram | type[StandardProgram],
                    state: object | Callable[[Endpoint], object],
                    sign: Sign = "+", chan: ChannelName | None = None) -> Endpoint   # §4.4
    def next_name(self, after: int = 0) -> Alloc  # the name of the allocation `after` steps later
    # helpers, each exactly the listed steps
    def send(self, ep: Endpoint, value: Payload) -> None              # comp(data + value); write(ep, value)
```

- **Any legal execution can be built.** The builder adds no rule: each method is one local step with
  D3's premise; `write` and `read` compute the `rest` field from the current view (the only
  decomposition the premise allows given the value). Raw `Step` lists can also be committed
  directly; the runtime then checks them with `check(view, n, steps)`, the same algorithm.
- **Canonical names by default.** `spawn` and `dup` without `chan` use `next_name()`, i.e.
  `alloc(x, n, i)` with `i` the 1-based position of the step being added (K3.2), so the name the
  program writes into data in the same commit is the channel's actual name (K3.1). Passing `chan`
  allows any name not in the view; the Engine renames it (D5).
- **`term`** checks `O = ∅`, `n = 0` and that the activation's observed view is closed (D3); with
  endpoints to others, end in two activations ([`worker.md`](worker.md) §7).
- `check(view, n, steps) -> View | None` and `IllegalStep(index, premise)` use the premise names of
  [`engine.md`](engine.md) §4. Counts are unbounded in the check, as in D3, so an illegal step
  is reported as illegal wherever it comes. Only an execution legal to its end, in which some view
  it reaches has a count above `2^64 − 1`, raises `RepresentationLimit(index, limit)` instead, with
  the first such step. That view includes `comp`'s data, so no payload the SDK would send exceeds
  the wire's range. The builder methods check premises only; the limit is checked when the steps
  are checked as a whole. The
  check cannot see a limit on an end whose dual is outside the view; the Engine answers that one
  with `limit_exceeded`.

## 4. Level 2 — `entelia.program` [F, Core C9]

The Standard Program Model is a first-class programming model of the SDK: a program is written as
its parts `P = (S, D, Init, T, H)` with `Admit` and `Rest`, its graphs, and optionally an invariant
and a refinement projection; the SDK translates each commit exactly as C9.3 and checks at run time
what can be checked. Normative source: Core C9.2–C9.4 (`v0.1.1`); the names follow the Lean
structure `StandardProgram` (`lean/Entelia/Core/StandardProgram.lean`): `X`, `control`, `Input`, `dec`/`enc`, `Init`,
`Admit`, `H`, `T`, `Rest`, `Rh`, `Rt`. Level 1 (§3) stays: a program may be written as
`Program.run` directly, without the model.

### 4.1 Parts of a program

```python
X = TypeVar("X")                  # program states, X = S × D (C9.2)
In = TypeVar("In")                # external input values (C9.2 typed input)
Ctl = Hashable                    # control states S

class StandardProgram(Generic[X]):
    type: ClassVar[str]                                    # τ

    # state, codec and control (C9.2; Lean dec, enc, control)
    def encode(self, x: X) -> Value                        # enc, into the codec's data model (§2)
    def decode(self, v: Value) -> X | NotDecoded           # dec; NOT_DECODED: not a state of this program
    def control(self, x: X) -> Ctl                         # control : X → S
    def is_initial(self, x: X) -> bool                     # Init ⊆ X
    def initial(self, **params) -> X                       # a constructor of initial states
    def construct(self, params: dict) -> X                 # the same from data-model values (spawn by name)
    def decode_input(self, body: bytes) -> In | NotDecoded # typed external input (C9.2; Lean `Input`)

    # events and their policy (C9.2)
    def admit(self, view: View, x: X, event: Event) -> bool               # Admit(Λ, x, e)
    def handle(self, view: View, x: X, event: Event) -> X                 # one x' with H(Λ, x, e, x')
    def transition(self, view: View, x: X) -> Transition[X] | None        # one (ô, x') ∈ T, or none
    def rest(self, view: View, x: X) -> bool                              # Rest(Λ, x)
    def exposed(self, x: X) -> bool                    # default False; True: never rest (K4)

    # graphs (C9.2) and optional properties (C9.2, C9.4 P-2, P-6)
    handler_graph: ClassVar[Graph | None] = None           # Rh ⊆ S × S; None: not declared
    transition_graph: ClassVar[Graph | None] = None        # Rt ⊆ S × S; None: not declared
    def invariant(self, x: X) -> bool: return True         # Inv ⊆ X
    projection: ClassVar[Projection | None] = None         # π : X → X_base with R_base

    # the program-level schedule (C9.3 "a parameter"); not Engine scheduling
    schedule: ClassVar[Schedule] = DefaultSchedule()

@dataclass(frozen=True) class ChannelEvent:  ep: Endpoint; value: Payload     # (p, m), m a payload
@dataclass(frozen=True) class ExternalEvent: input_id: int; value: In        # ι ∈ In, decoded
Event = ChannelEvent | ExternalEvent

NOT_DECODED: NotDecoded                                    # "not a state" / "not an input", out of band

@dataclass(frozen=True) class Transition(Generic[X]):
    state: X | StateAfter[X]                               # x' (any value, a callable one too), or StateAfter
    fragment: Callable[[Execution], None]                  # builds ô on the Execution
@dataclass(frozen=True) class StateAfter(Generic[X]):
    function: Callable[[Execution], X]                     # x' from the Execution after ô

Graph = Callable[[Ctl, Ctl], bool] | frozenset[tuple[Ctl, Ctl]]
@dataclass(frozen=True) class Projection:
    image: Callable[[X], Hashable]                         # π
    base: Graph                                            # R_base on π-images
```

- **States and their codec.** The executor's private data between commits is exactly
  `{⟨τ, enc(x)⟩}` (`codec.typed(τ, encode(x))`, §2), and `x` is `decode` of it. `encode` must be
  injective with `decode(encode(x)) = x` in `X` (Lean `WellFormed.dec_enc`); the type of `enc(x)` is `τ`
  by construction (`WellFormed.typed`). `decode` returns `NOT_DECODED` for a value that is not a
  state (Lean `get : C → Option X`, `none`), never `None`: `X` is any type, and `None` (`null`) is
  a state of every program whose `decode` accepts it, as with the default identity codec. A
  program whose states exclude `None` returns `NOT_DECODED` for it; a handler that forgets to
  return is then refused (§4.5). A program keeps **no state outside its data**: program
  objects are stateless, and nothing a Worker remembers between commits is part of `x` (P-7).
- **Control.** `control` is the projection onto `S` (Lean `control`); the graphs are relations on `S`. A
  program without a separate control part uses `control = lambda x: x`.
- **Initial states.** `Init` is `is_initial`; `initial(**params)` constructs states and the SDK
  checks `is_initial` (and `invariant`) on every state it constructs. The SEM instance's initial
  states of type `τ` are defined from the program: `Init_τ = {s | decode(s) ≠ NOT_DECODED ∧
  is_initial(decode(s))}`, so the program's `Init` and the instance's agree by construction (Lean
  `InitAgree`). A spawn copies a typed initial state (§4.4); executors of `M0` with this type must
  start in such a state (a hypothesis of P-2, P-6 and P-7, §4.5).
- **Graphs.** `handler_graph` and `transition_graph` are `Rh` and `Rt`. A program that declares
  neither makes no P-2 claim and the SDK checks no edge; a program that declares one is checked
  against it, and an undeclared one of the pair is then taken as empty (every edge of that kind
  must keep `control`).
- **Channel events.** C9.2's prose says "a message `m` read from an observed endpoint", and P-5
  speaks of "a message occurrence"; the Lean definition `InputEvent.channel (p : Endpoint E) (m : C)` reads a value
  `m` of the payload monoid, so `B_τ[P]` also contains reads of several occurrences at once. The
  SDK follows the prose by default — **the default schedule offers one occurrence per event** —
  and allows a schedule to offer a larger sub-payload (a *batch*: one read, one handler step),
  which is inside `B_τ[P]` as Lean defines it. For a batch, P-5 holds per occurrence: each
  occurrence in the batch is read once, in the commit of the handler's state change (G5,
  `read_occurrences_written`). The difference between the prose and the Lean is noted for the formal
  maintainers; nothing in the model changes.
- **External events** are the program's typed input (C9.2; Lean `InputEvent.external (i : Input)`): a pending
  input of an exposed executor (`api.md` §3.5) whose body `decode_input` accepts, taken in by
  Compute (`cem.md` K4). `In` is any type, `None` included; `decode_input` returns `NOT_DECODED`
  for a body that is not an input of the program (the default for every body). Such a body is
  never offered as an event; it stays pending (the program may log it through an output). An
  event is identified by its input id, never compared by value.
- **Defaults.** `admit` admits every event when the program defines `handle`, none otherwise;
  `transition` is none; `rest` is false; `encode`, `decode` and `control` are the identity.
- **Relations, functions.** `H` and `T` are relations; a program gives one choice (`handle`
  returns one successor, `transition` one pair or none). Any choice that is a function of
  `(Λ, x, e)` and `(Λ, x)` is an element of the relation, so the translation stays in
  `B_τ[P]`.
- **What each part may depend on (P-1 clause 1).** `admit`, `handle`, `transition` and `rest`
  depend only on the view and the state they are given (they must give the same answers on
  agreeing views, DEM D-O), and on external functionality only where the program is `P[F]`
  (C3.7). This is the author's obligation; the SDK cannot check it (§4.5).

### 4.2 The schedule (program-level)

C9.3: "The order of intake, and whether a commit takes events in or advances `T`, is the
program's scheduling, a parameter." The SDK makes it a replaceable object, separate from the
Engine's Scheduler (`scheduler.md`), which only decides which executor is acquired.

```python
class Schedule(Protocol):
    def next_event(self, view: View, x: X, external: Sequence[ExternalEvent],
                   declined: Set[Event]) -> Event | None
    def take_transition(self, view: View, x: X, events_taken: int) -> bool
    def prefer_rest(self, view: View, x: X) -> bool
```

- `next_event` proposes the next candidate from the view reached so far (`Λ_{i−1}`), the state
  `x_{i−1}` and the not-yet-taken external inputs; candidates `admit` declined in this commit are
  passed back so the schedule moves on. A channel event's `value` must be a sub-payload of the
  current incoming payload of `ep` (`view.endpoints[ep]`, i.e. `h^Λ(p)`); an external event
  must be a pending input not yet taken in this commit, identified by its `input_id`; the SDK
  takes it with its own decoded value. `None` ends intake.
- `take_transition` decides whether the commit asks `transition` after intake (default: yes).
- `prefer_rest` decides, when `Rest(Λ0, x0)` holds, whether the commit is the rest even if a step
  could be built (default: no).
- **Default schedule:** endpoints in canonical order, each occurrence of its incoming payload in
  canonical order as a one-occurrence event, then external inputs oldest first; transition after
  intake; a step before a rest.
- A schedule's choices need not be invariant under view agreement: every choice yields an
  execution of `B_τ[P]` (C9.3 quantifies over intake orders), so the schedule is not a clause of
  P-1. It changes which commits happen, never what they mean.

### 4.3 Translation of one commit (C9.3)

With `Λ0` the right's current view, `x0 = decode(Λ0)` (the commit fails locally if the data is not
exactly one typed state of `τ`):

1. **Rest.** If `rest(Λ0, x0)` and `schedule.prefer_rest(Λ0, x0)`: commit `[]`.
2. **Intake**, `i = 1, 2, …`: `e_i = schedule.next_event(Λ_{i−1}, x_{i−1}, …)`; stop at `None`. If
   `admit(Λ_{i−1}, x_{i−1}, e_i)`: `x_i = handle(Λ_{i−1}, x_{i−1}, e_i)` — **`admit` and `handle`
   see the same pre-event view `Λ_{i−1}`** (Lean `Intake.channel`/`.external`); append
   `read(p, u, m)` with `u = Λ_{i−1}.endpoints[p] − m` (the incoming payload of `p` in the view,
   D3's `h^Λ(p) = u + m`) and `comp({⟨τ, enc(x_i)⟩})` for a channel event, only the
   `comp` for an external event (its id goes in the commit's `inputs`); `Λ_i` is the view after
   these steps. Otherwise add `e_i` to the declined set (deferred admission: the occurrence stays in
   `h(p)`, P-3).
3. **Transition.** If `schedule.take_transition(Λ_k, x_k, k)`: `t = transition(Λ_k, x_k)`; if `t`
   is not `None`, run `t.fragment(execution)` on the view `Λ_k`. A fragment that ends with `term`
   is taken only by the activation's first commit (`term` needs `n = 0`, engine.md §4): at a later
   commit it is dropped as if no transition were chosen, so the commit is intake only or nothing
   (never the rest: an executor that rests may stay dormant for good), the activation releases,
   and the next activation's first commit takes it. A fragment must therefore have no effect
   outside the execution it builds.
4. **Final state.** `x' = t.state if t is not None else x_k`; when `t.state` is
   `StateAfter(f)`, `x'` is `f` of the execution after the fragment (any other value, a callable
   one included, is the state itself) — for a state that names channels the
   fragment allocated (a registry's entry `D(n) = q` for the spawn end `q` of the same commit,
   C5.1), whose canonical names `alloc(x, n, i)` are known only there (K3.2). It is called once and
   must depend only on the fragment's steps and add none. The checks of §4.5
   apply to that `x'` as written. Append `comp({⟨τ, enc(x')⟩})`
   unless the fragment ended with `term` (then nothing; Lean `FinalFragment`).
5. **Step or not.** The steps form a commit (B's step alternative) when `k ≥ 1` or a transition was
   chosen; it must be a legal local execution (checked locally, §3, and by the Engine). Otherwise,
   if `rest(Λ0, x0)`, commit `[]` (B's rest alternative); otherwise commit nothing and release.
   This last case is the normal waiting path, for example of a program waiting for external input
   that must not rest (K4), not an error.

Both alternatives of C9.3 are therefore available exactly as stated: **rest** — `[]` when
`Rest(Λ0, x0)`, whatever is observable; **step** — at least one handler step or a transition.
A Level 2 activation repeats translated commits while each is a step; a rest or a non-step ends it.

### 4.4 Typed spawn

A transition's fragment spawns with `Execution.spawn_typed(program, state, sign=…, chan=…)`.
`chan` defaults to `next_name(after=1)` (the name the spawn's allocation gets). `state` may be a
function of the new channel's parent end, `Endpoint(chan, sign)`, for a child whose initial state
names its own spawn end (SEL6 `InitLinked`); no program needs to count steps. With
`v = {⟨τ', enc'(state)⟩}` of program type `τ'` and `d` the current data, it appends exactly
`comp(d + v)` and `spawn(v, chan, sign)` (D3: a spawn copies a part of the private data without
consuming it); the final `comp` of §4.3 then replaces the data by the parent's typed state. C9.3 clause 4 (Lean
`WellFormed.spawns_typed`) requires every spawn in `ô` to copy a typed initial state of some type. The SDK
checks, for every `spawn` in a fragment (also raw `Spawn` steps): its payload is exactly one typed
state `⟨τ', s⟩`; when `τ'` is a type the Worker hosts, `decode` of that type accepts `s` and
`is_initial` (and `invariant`) holds, i.e. the payload is in `Init_τ'` (Lean `TypedInitialData`),
and the decoded state encodes back to exactly that payload (the child's first commit checks it); for a
type it does not host, only the typed form is checked and initiality is the author's obligation. After the spawn the child's data is that payload (Foundation 4.9), so the
child starts in a state of its program (type preservation across the spawn).

`Execution.spawn_data(v, sign, chan)` is the same two steps for a typed initial state `v` built
elsewhere. `Transaction.spawn("type", params | f(ends), links=k)` uses it with the payload of
`packages.initial_payload` (§9; worker-package.md §5): the type's descriptor, without its code, or
its code. Spawning by name is a convenience over the same legal steps, not a new operation; the
spawn check above applies unchanged, and for a type the Worker does not host the descriptor's
verified claim is what makes the state initial.

### 4.5 Checks, guarantees and obligations

| C9 | What | Runtime check by the SDK | Guarantee (formal) | Author's obligation |
|---|---|---|---|---|
| P-1 | the translation is an SEM program | structure of the commit (§4.3), legality (`check`), no read in fragments, the final typed state, the boundary below on every state written, typed spawns (§4.4) | every execution of `P` is a CEM execution (`programs_of_wellFormed`) | view-agreement of `admit`, `handle`, `transition`, `rest` (clause 1) |
| P-2 | graph conformance; refinement | each handler edge: `control(x_i) == control(x_{i−1})` or `handler_graph`; each transition edge likewise with `transition_graph`; with a projection, `π(x') == π(x)` or `R_base`; a violation refuses the commit locally. No graph declared: nothing checked, P-2 not claimed | the expansion of the history follows the graph; its π-image is a base run up to stuttering (`history_follows_graph`, `history_refines`), restores included. Hypotheses: `WellFormed`, `FollowsGraph`, `InitAgree` (by construction, §4.1), executors starting in typed initial states | the graphs say what is intended; `M0` executors of the type start initial; spawned states of unhosted types are initial |
| P-3 | event handling, deferral | reads only in intake, only of admitted events (structure) | every read is an admitted, handled event (`translation_read_handled`); a declined occurrence stays in `h(p)` (G5) | deferred work kept in `D`; eventual handling is not claimed |
| P-4 | state preservation | `control` unchanged on a state-preserving handler edge (part of P-2's check) | by definition | what a preserving handler changes in `D` |
| P-5 | atomic consumption | read and handler `comp` in one commit (structure); external inputs listed in that commit's `inputs` | channel occurrences read at most once, in one record with the handler's state change (derived; for a batch, per occurrence) | external duplicates: the input bookkeeping of `api.md` §3.5 is the external contract |
| P-6 | invariants | `invariant` on every state of the expansion (`x0` at decode, each `x_i` and `x'`), on constructed initial states and on hosted spawned states; a violation refuses the commit locally | holds at every state of the expansion, committed states included (`history_preserves_invariant`); hypotheses as P-2 | the invariant holds initially and is preserved by the edges |
| P-7 | recovery | state decoded from the data at every activation; nothing kept in the Worker | after failure, revoke or restore, `x` decodes to a committed state of `P` (`history_expansion`); hypotheses as P-2 | progress is not claimed |

**The boundary of a written state.** Every state the SDK writes — a constructed or spawned
initial state, each handler state `x_i` and a transition's `x'` (unless the fragment ended with
`term`) — passes one boundary: `b = {⟨τ, enc(x)⟩}` and `x̂ = decode(b)`, which must not be
`NOT_DECODED`; with checks on, `enc(x̂)` must give `b` again (byte idempotence) and `x̂ == x`. The
edge, invariant, control and projection checks run on `x̂`, `b` is committed, and `x̂` is the
state every later handler, transition and the schedule see; the final `comp` of a commit
without a transition writes the last handler's `b`, never a re-encoding. So the SDK never accepts before a
commit a state it would refuse after it, and one commit taking `k` events writes what `k`
commits write, each from the decoded committed state (P-7). `x0` is the decoded committed
state; with checks on, `enc(x0)` must give the committed data again. Byte idempotence and Python
`==` do not prove `decode(encode(x)) = x` in `X` for a custom codec: a codec that maps a state to
a different state that compares equal passes them. That round trip is the author's obligation;
a property that depends on what the codec does not keep (the order of a map's keys, a subclass)
is not a property of `X`.

Every callback — `admit`, `handle`, `transition`, `rest`, the schedule, `invariant`,
`is_initial`, `control` and `π` — receives its own copy of the state (`copy.deepcopy`), and the
schedule, `admit` and `handle` their own copies of the events: changing them in place changes
nothing, and every edge is checked between the state before and the state returned. **The SDK adds two conditions** to C9: states must survive
`copy.deepcopy`, and a schedule must not offer again, in the same commit, an event `admit`
declined (a program error). An external event the schedule returns must be one of the pending
inputs it was given, identified by its id. A Level 2 activation never rests while a pending
input decodes (`decode_input` is not `NOT_DECODED`): the rest would leave the input waiting on
an executor that no longer runs (K4); such a rest is a program error.

A local check that fails is a program error: nothing is sent; the activation releases with a
`retry_after_ms` hint (§6, `worker.md` §4.6). Checks can be disabled per Worker for measurement
only; tests run with them on. With checks disabled, or in a Worker that does not make them, P-2
and P-6 rest on the author's obligations alone: the Engine checks legality and nothing of C9. The Engine checks legality again and nothing else of C9: C9 is a
property of programs, never of the Engine.

### 4.6 Without the SDK

Every part of §4 is a computation over values the API returns and accepts: the view and `(x, n)`
from `acquire`, pending inputs, steps as JSON, `inputs` on commit, the codec of §2 bound by its
vectors (`tests/vectors/encoding/`). A Worker written against the API alone can run a Standard
Program with the same translation and the same checks; the interoperability test runs one
(`verification.md` §8). Nothing in the Engine or the API knows the model.

## 5. Level 0 — `entelia.client`

```python
class EngineClient:
    def __init__(self, url: str, token: str | None = None, timeout: float = 60.0)
    def acquire(self, worker: str, *, executor: str | None = None, lease_ms: int | None = None,
                wait_ms: int = 0) -> Right | None
    def commit(self, right: Right, steps: list[Step], inputs: list[int] = ()) -> CommitResult
    def release(self, right: Right, retry_after_ms: int | None = None) -> None
    def heartbeat(self, worker: str, rights: list[Right], lease_ms: int) -> list[Right]   # ended
    def outcome(self, x: int, n: int) -> Outcome
    def rights(self, worker: str) -> list[RightSummary]
    def pending_inputs(self, right: Right) -> list[Input]
    def post_output(self, right: Right, key: str, output: bytes) -> bool   # stored

class ExternalClient:   # submit(alias, bytes) -> id; status(alias, id); outputs(alias, after);
                        # data(alias) -> {generation, journal_length, data: Payload}  (G1)
class ExposureClient:   # claim(alias, executor, worker, right)  (G2, the exposure token)
class AdminClient:      # revoke, restore, set_exposure, delete_exposure, exposure, journal, executors,
                        # channels, rights(worker=None), executable, snapshot(prefix=None)
```

One method per API operation; errors map to exceptions named after the API error codes
(`StaleRight`, `IllegalStepError`, `LimitExceeded`, `NotExecutable`, `Unavailable`, …).

The Worker keeps the classes of [`engine.md`](engine.md) §17 apart. A refused proposal is a
`ProgramError`. A legal one beyond the representation is a `RepresentationLimit`, not a program
defect. An Engine defect is an `EngineDefect`. All three release the right with a growing
`retry_after_ms` and are logged as what they are ([`worker.md`](worker.md) §4.6).

## 6. Worker runtime — `entelia.worker` [F, K3; I, worker.md]

```python
class Activation:                         # given to a program; one right
    right: Right
    view: View                            # the current view (after this activation's own commits)
    state: tuple[str, Value] | None       # decode_typed(view.data)
    def execution(self) -> Execution      # a builder on the current view and (x, n)
    def commit(self, steps: list[Step] | Execution, inputs: list[int] = ()) -> None
    def rest(self) -> None                # commit []
    def inputs(self) -> list[Input]       # pending external inputs (exposed executors)
    def output(self, key: str, body: bytes) -> None
    ended: bool                           # term committed, or the right was lost
    stopping: bool                        # the Worker is stopping: finish soon

class Program(Protocol):                  # Level 1 programs
    type: str
    def run(self, act: Activation) -> None    # commit zero or more times; return to release

class Worker:
    def __init__(self, engine: str, programs: list[Program | type[StandardProgram]], *,
                 token: str | None = None, worker_id: str | None = None,
                 max_activations: int = 8, lease_ms: int = 30_000, wait_ms: int = 30_000,
                 heartbeat_ms: int | None = None,   # default lease_ms / 3
                 isolation: str = "process",        # or "thread": not for production (§6.2)
                 supervised: bool = False,          # a standalone Worker under a supervisor (§6.2)
                 budget: Budget | None = None,      # the operator's ceiling (§6.3)
                 budgets: Mapping[str, Budget] | None = None,  # the operator's, per type
                 stall_ms: int | None = ...,        # default 600 000; None: no limit (§6.3)
                 activation_limit_ms = ...,         # deprecated alias of stall_ms
                 transient_retry_ms: int = 1_000, max_transient_retry_ms: int = 60_000,
                 defect_attempts: int = 3,          # §6.4
                 max_zombies: int | None = None,    # default max_activations (§6.2)
                 child_max_activations: int = 1_000,
                 health_file: str | None = None,    # health() written at every heartbeat
                 on_fatal: Callable[[WorkerFatal], None] | None = None,
                 require_failure_contracts: bool = False,
                 ...)                               # retry hints, backoff, checks: worker.md defaults
    def run(self) -> None                 # until stop(); handles SIGINT/SIGTERM gracefully;
                                          # raises WorkerFatal at the zombie cap (embedded)
    def stop(self) -> None                # finish running activations, then return
    def health(self) -> dict              # stuck, degraded, uncertain, counters, previous (§6.4)
    def classify(self, exc) -> Failure | None   # a subclass's own classification first (§6.4)
```

### 6.1 Activation context and lifecycle hooks [I]

```python
class ActivationContext:                  # the running activation: nothing here can change it
    executor: str; worker: str; right: int
    n: int                                # the number of the next commit under this right
    ended: bool; stopping: bool           # (the lease and budget properties: §6.3, worker.md §3)
    def check_live(self) -> None          # ActivationOver if it can no longer act
    def outcome(self, x, n) -> Outcome    # what the Engine knows of the commit (x, n)
    def report(self, part, trouble) -> None   # in the Worker's health report: trouble, or None
def current() -> ActivationContext | None # None outside an activation

class Worker:
    def on_activation(self, program, data: Payload) -> None   # before the first commit
    def on_activation_end(self) -> None                       # always, before release
    def report(self, part: str, trouble: dict | None) -> None # in the Worker's process; overridable
    stopped_by: StopWorker | None                             # what an activation stopped it with
```

- **An activation reaches its Worker only through `current()`**, in both isolation modes. In a
  process slot (§6.2) the program and these hooks run in a child, which has a copy of the `Worker`
  object: a request through the copied Engine client would share the parent's connection, and a
  change of the copy changes nothing. So `Worker.client`, `Worker.stop` and `Worker.report` raise
  `ProgramError` there. Likewise, nothing that must not cross a `fork` (an open database, a connection
  in use) may be opened in the Worker's process before `run()` and used by a program.
- **`raise StopWorker(reason)`**, from a program or `on_activation`: this Worker must host nothing
  more, for example because the system's data are of a format its code does not read. The right is
  released with `unknown_type_retry_ms`, nothing more is acquired, the running activations finish,
  and `run()` returns with `stopped_by` set. It is no failure of the executor (§6.4), and not
  `WorkerFatal`: the host decides what to do, and starting the same Worker again would end the same way.
- **`report(part, trouble)`**: `health()["reports"]` holds, for each part a program or hook named,
  the trouble it last said, or `None`. The last report counts, whichever slot it came from.

- `on_activation` raising is the activation's failure: nothing is committed, the right is released
  with the failure hint. Use it for per-right setup that must hold before any commit (for example
  binding an alias under the current right).
- `on_activation_end` runs whatever happened (normal return, failure, lost right), with
  `current()` still set; for per-right cleanup.
- An exposed executor (`StandardProgram.exposed(x)`) is never rested by the runtime (K4: an exposed
  executor whose rest recorded its view is offered again only on a new input or after the idle
  offer interval). A rest with a pending input it can decode is refused, as before.

### 6.2 Dispatch, lifecycle, isolation and reclaim

- **Dispatch** by the type decoded from the data (K3 step 3). Unknown type or undecodable data →
  release with a `retry_after_ms` hint ([`worker.md`](worker.md) §4.6).
- **Level 2** programs run one translated commit per call and repeat while they make progress; the
  runtime releases when a commit would be neither a step nor a rest, with the `retry_after_ms`
  hint `idle_retry_ms` (default 1 000) when the activation committed nothing at all
  ([`worker.md`](worker.md) §4.6), and with hint 0 when it yielded at its budget (§6.3).
- **Right lifecycle** ([`worker.md`](worker.md) §3, §4.6):
  - `lease_ms` must be a positive number, and `heartbeat_ms` shorter: the Worker never
    acquires unleased.
  - An activation is lost, and its `ended` becomes true, when a heartbeat reports its right ended,
    or when a renewal has failed and none has succeeded for a whole lease.
  - Past `stall_ms` without a commit (§6.3), the activation is reclaimed.
  - Nothing more is sent under a lost activation. A Level 2 activation stops between commits.
- **Failure handling** is [`worker.md`](worker.md) §4 and §6.4: heartbeats every `lease_ms / 3`;
  lost responses settled by `outcome`; resubmission of the same `(x, n)` only on
  `possible: true`; backoff on unavailability; `outcome_unknown` settled before any retry. Every
  value (capacity, lease length, heartbeat period, backoff, hints) is a `Worker` parameter with the
  defaults of [`worker.md`](worker.md).
- **A lost answer of an applied commit** (worker.md §4.2): when the execution used canonical names
  the activation continues at `n + 1` with the locally computed view (the program does not
  notice); otherwise the runtime releases and raises `CommitApplied` (an `ActivationOver`) in the
  program, which then derives what it still had to do (outputs) from its state in a later
  activation.
- **Local checks** before sending: legality (`check`), canonical names when the builder chose
  them, C9 structure for Level 2, the per-commit budget (§6.3). A failed local check never reaches
  the Engine.
- **Graceful stop:** no new acquires; running activations finish or release. What still runs
  `stop_grace_ms` after `stop()` is reclaimed.

**Isolation [I, decided 2026-12-16].** `isolation="process"` is the default, and the production
mode: each slot is one long-lived child process (forked once, reused for up to
`child_max_activations` activations, then replaced). The program runs in the child; the parent is
the only party that talks to the Engine: it holds the right, sends the heartbeats, checks and sends
each commit the child prepares (`RemoteActivation`, over a pipe), and supervises. The child is a
process-group leader and dies with its parent (`PR_SET_PDEATHSIG` on Linux). The `entelia-worker`
CLI and every supervised standalone Worker run in this mode.

`isolation="thread"` runs each activation on a thread of the Worker process. It must be chosen
explicitly and is for development, tests and embedded use (a Worker inside another program's
process): **thread mode is not for production**. A thread cannot be stopped from outside; see the
zombie cap below.

**Process isolation is not a security sandbox.** The child has the parent's privileges, files,
environment and network. It bounds what a hung or runaway program costs the Worker (a slot, until
it is killed), nothing else. Programs that are not trusted need an operating-system sandbox, which
the SDK does not provide.

**Reclaim.** An activation is reclaimed when its right is lost, past its stall bound, past its
hard deadline, past its computation time, past the timeout of an external call it is waiting on
(plus `kill_grace_ms`), and when it outlives the stop grace. A reclaim:

1. fences the activation: nothing more is sent under its right, and no new external call starts in
   it (`EffectUncertain` / `ActivationOver` is raised at the next SDK call);
2. classifies why (§6.4: a stall in program code is a defect; a stall waiting on the Engine or an
   external call, and a call past its timeout, are transient) and releases the right with that
   hint, unless the right was lost;
3. reports every external call that was in progress as `uncertain` (§6.5);
4. frees the slot. Process mode: SIGTERM to the child's process group, SIGKILL after
   `kill_grace_ms`, and a fresh child for the slot's next activation. Thread mode: an asynchronous
   `ActivationOver` is raised in the thread (best effort: a thread blocked in a C call or holding
   the GIL in C code is not interrupted), and a replacement slot thread takes the slot; the old
   thread is a **zombie** until it returns.

**The zombie cap.** Past `max_zombies` (default `max_activations`) live zombies, a thread-mode
Worker gives up: it stops acquiring, releases what it holds and reports `WorkerFatal`:
- **supervised** (`supervised=True`, a standalone Worker under a supervisor, the CLI): it logs and
  exits with status **75** (`EX_TEMPFAIL`) for its supervisor to restart it;
- **embedded** (the default): it never exits the process. It calls `on_fatal(WorkerFatal)`, and
  `run()` raises `WorkerFatal` (`start()` keeps it in `worker.fatal`). The host decides.
Process mode has no zombies: a killed child is gone.

### 6.3 Budgets [I, decided 2026-12-16]

```python
@dataclass(frozen=True)
class Budget:                    # every field optional: unset fields take the layer below
    # per commit, checked before the commit is sent
    steps: int = 10_000; messages: int = 1_000; bytes: int = 8 * 2**20
    compute_ms: int | None = None          # CPU-bound time of the activation, no limit by default
    # per activation
    commits: int = 64; activation_messages: int = 10_000; activation_bytes: int = 64 * 2**20
    quantum_ms: int = 60_000               # yield at the next commit boundary past this
    stall_ms: int | None = 600_000         # without a commit or progress: reclaimed
    deadline_ms: int | None = None         # hard deadline of the activation: reclaimed
    effect_timeout_ms: int | None = None   # default timeout of an external call (§6.5)
    stop_grace_ms: int = 30_000; kill_grace_ms: int = 5_000
DEFAULT_BUDGET: Budget                     # the values above

class StandardProgram:                     # and Program
    budget: ClassVar[Budget | None]        # the program's own, over the defaults

class Worker:
    def __init__(..., budget: Budget | None = None,              # the operator's ceiling
                 budgets: Mapping[str, Budget] | None = None,    # the operator's, per type
                 stall_ms=..., activation_limit_ms=...)          # deprecated alias of stall_ms
```

The effective budget of a type: `DEFAULT_BUDGET`, then the program's `budget` over it, capped
field by field by the Worker's `budget` (a ceiling: the program cannot ask for more), then the
operator's `budgets[type]` over all of it (the operator's override wins, both ways). Each is
checked when given: positive integers, a commit's bounds within its activation's, and `bytes`
under the server's request body limit (16 MiB).

Five different times are kept apart:

| Time | Field | What happens past it |
|---|---|---|
| Computation time | `compute_ms` | measured outside external calls and Engine requests; reclaimed (defect) |
| The quantum between commits | `quantum_ms` | the activation **yields** at its next commit boundary: it releases with hint 0 and is offered again. Never kills anything: an LLM call longer than 60 s is not cut by the quantum. |
| External request timeouts | `effect_timeout_ms`, per call `timeout_ms` (§6.5) | the call's own timeout; a call still running `kill_grace_ms` past it is reclaimed as transient and reported uncertain |
| Hard deadline | `deadline_ms` | reclaimed whatever it does (defect if in program code) |
| Stall | `stall_ms` | no commit, no progress for that long: reclaimed (defect in program code; transient while waiting on the Engine or an external call) |

Recovery of a call in progress at a reclaim is §6.5: uncertain, never retried by the SDK.

**Bounded before the commit is built.** The translation measures as it goes (`Meter`): intake
stops taking events when half of the per-commit bound is used (the rest are taken by the next
commit); a state whose encoding alone exceeds the bound is refused before any handler runs;
spawn data and sends are measured as they are added, and a term that would go over is dropped
before it is in the execution. The per-commit bytes are measured on the exact encoded body that
is sent. A commit over a bound is never sent: `BudgetExceeded` takes the refusal path (§6.4). A
commit already built is never dropped for an activation bound: the activation yields after it.

Activation bounds (`commits`, `activation_messages`, `activation_bytes`, `quantum_ms`) make the
activation yield (`act.should_yield`; `ActivationContext.budget_left`). A Level 1 program checks
`should_yield` itself between commits; a Level 2 program yields at the boundary.

`stall_ms` is the former `activation_limit_ms`. `Worker(activation_limit_ms=...)` still works,
with a `DeprecationWarning`; giving both is an error; `stall_ms=None` at the Worker removes the
stall bound (the former `activation_limit_ms=None`).

### 6.4 Failures [I, decided 2026-12-16]

Every failure of an activation is classified once (`entelia.failures`), and its class decides what
the Worker does:

| Class | Raised by | The Worker |
|---|---|---|
| `retry_later` | `RetryLater(after_ms)`; `limit_exceeded` (`RepresentationLimit`, a limit of the implementation), `rights_exhausted`, `unauthorized` | releases with exactly `after_ms`, bounded by `max_error_retry_ms` (the longest hint for a limit of the implementation, with a warning naming it) |
| `transient` | `Transient`; `unavailable`, `outcome_unknown`; backend failures (`httpx` transport errors, HTTP 408/425/429/5xx with `Retry-After`, `TimeoutError`, `ConnectionError`); a stall waiting on the Engine or an external call | releases with exponential backoff and jitter (`transient_retry_ms` doubling to `max_transient_retry_ms`, each hint uniformly in [½, 1] of its step); reports the executor **degraded**; logs at warning, rate-limited. **Never** becomes a refusal, however many times it repeats. |
| `refusal` | `Refusal(reason)`; `ProgramError`, `IllegalStep` (local), `illegal_step`, `too_large`, `BudgetExceeded`, `EffectUncertain` | takes the refusal path (below) at once |
| `defect` | any other exception of the program; a stall, deadline or computation time in program code | releases with doubling hints (`error_retry_ms` to `max_error_retry_ms`); at `defect_attempts` (3) failures on the **same view** takes the refusal path |
| `engine` | `realization_failed` (`EngineDefect`) | releases with doubling hints; logs at error |
| `over` | `stale_right`, `not_live`, `right_held`, `not_executable`, `ActivationOver`, `StopWorker` | nothing: the activation is over (`StopWorker`: and the Worker stops, §6.1) |

A Worker subclass may classify its own exceptions first: `Worker.classify(exc) -> Failure | None`.

**The refusal path.** A production program declares, for each state from which it can fail,
either a **refusal transition** or a stated **failure contract**:

- A refusal transition is an ordinary declared C9 transition (an edge of `R_t`), marked
  `@transition(..., on_refusal=True)` (Program API) or by overriding `refused(view, x, error)`
  (Standard Program Model). Its guard sees the classified failure (`g.error`, a `Failure`: `kind`, `code`, `message`). It is
  taken only where its guard allows, on the view the failure happened on, under the same `(x, n)`,
  as one ordinary translated commit. The SDK never changes state on its own and never imposes a
  failed state: when no refusal transition applies, nothing is committed, the right is released
  with `max_error_retry_ms`, and the executor is reported **stuck** (health report, logged once per
  view and code).
- A failure contract is a statement, `failure_contract = "..."` on the program class, of what a
  failure leaves (for example: "commits nothing and is retried; reported stuck").

`entelia.lint.failure_contract_problems(programs)` lists the programs that declare neither; the
test suites run it over the examples, and `Worker(require_failure_contracts=True)` refuses to start
with such a program (a supervised Worker logs a warning without it).

**Pending Formal review.** Whether a refusal transition chosen by the runtime after a failure is a
schedule decision the Standard Program Model admits (it is one of the transitions the guard
enables; the choice among enabled transitions is the program's schedule) is a question for the
Formal model. Until that review, refusal transitions are an SDK convention over ordinary
transitions; nothing in the Engine knows of them.

**Failure counts are per Worker.** Defect attempts are counted in the Worker's memory, per
executor and view: a new view (a new message, another commit) starts the count again, and so does
a restart of the Worker. This is a per-Worker retry policy, not a property of the executor; another
Worker counts on its own. There is no Engine hold: a stuck executor stays executable and is offered
again after its hint. Failures stay traceable across restarts: `health()` (and `health_file`,
written at every heartbeat) carries the stuck, degraded and uncertain executors, the counters, and
`previous`, the report the former run left; a stuck executor keeps its first `since` and counts
`restarts`. The logs carry the same.

**Business deadlines and cancellation are the program's.** The SDK never turns a transient failure
into a refusal on its own clock. A program that must give up states its own deadline in its state
and declares the transition (a guard on the time it recorded, an input that cancels); a user
cancels through an input the program declares.

### 6.5 External effects (SDK-01) [I, decided 2026-12-16]

Rules:

1. Handlers, guards, invariants and codecs are side-effect-free: they compute from the view and
   the event only. The translation may run them any number of times.
2. Recomputing a pure transition is therefore safe: a lost answer, a retry, a reclaim, a second
   Worker recompute and nothing happens twice.
3. An external effect (a request to another system, a file written outside the model, an LLM
   call) runs only under the explicit contract below, never as a side effect of a handler.
4. A non-repeatable effect runs only after a durable intent and reservation: a committed state
   that records the key and the right `x` that reserved it.
5. An uncertain effect (it may have had its effect, the answer is unknown) is never retried by the
   SDK: it is reported to the program, which decides (with an idempotency key, by asking the
   other system, or by giving up through its refusal transition).
6. No new call starts after a reclaim: a fenced activation raises at the call.
7. A lost external answer (`EffectUncertain`, the other system's) is distinct from a lost commit
   answer (`outcome_unknown`, the Engine's, settled by `outcome`, worker.md §4.2).

```python
class Transaction:
    def reserve(self, key: str) -> None       # record the intent: pending[key] = this right's x
    def settle(self, key: str) -> None        # the effect's result is recorded: drop the intent
    def effect(self, fn, *args, key: str, repeatable: bool = False,
               timeout_ms: int | None = None, **kw) -> Any
```

`effect` runs `fn` in the activation, under its fence and its `effect_timeout_ms`:
- **repeatable** effects (reads, idempotent requests) run whenever the transition is computed;
- **non-repeatable** effects need a reservation for `key` committed by an earlier commit of **this
  right** (`reservations = "field"` names the state field). If the reservation was made by an
  earlier right, the call may have happened: `EffectUncertain`, without calling. If the call
  surely did not leave (connection refused, `Unavailable` before sending), the failure is
  transient; if its answer was lost (a timeout, a reset after sending), `EffectUncertain`.
- `deadline_timeout(default)` gives the time left to the activation's hard deadline, to pass on as
  a request timeout.

The program reserves in one commit, calls and records the result (and `settle`s) in the next. An
`EffectUncertain` raised in a transition takes the refusal path, so a program handles it with a
refusal transition on that key (or catches it and records the outcome itself).

**A call succeeds, then its commit is refused.** Budgets are checked before the effect where they
can be (the per-commit bounds are measured as the transition builds, the activation bounds before
it starts). When the commit that records the result is still refused (over a bound, refused by the
Engine, or the right is lost), the effect is reported uncertain: logged at error, in
`health()["uncertain"]` with its key and executor, and the next activation finds the reservation
of an earlier right and gets `EffectUncertain`. It is never dropped silently.

This is the whole effect protocol: the SDK is not a workflow runtime. Sagas, compensation and
exactly-once delivery across systems are built by programs from these parts.

### 6.6 Benchmarks [I]

`sdk/python/bench/bench_sdk.py` measures the SDK's own costs on one workload (counters, one
increment per commit) in five configurations: raw Level 0 (`EngineClient`), a C9 program
(`translate` of a `StandardProgram`), the Program API (`translate` of a `Program`), a thread-mode
`Worker`, a process-mode `Worker`. It reports commits per second, the activation latency at p50 and
p95, and the resident memory (with the children's for process slots), with the machine's load.
This is a gate of the SDK, separate from the Engine's floors (`docs/measurements/`): a change that
makes a configuration markedly slower than recorded in `docs/measurements/sdk-p0.md` needs a
reason.

## 7. Program API — `entelia` [F, Core C9; I]

A program is declared once: its state class is the codec and the initial state, its decorators are
the admission, the handlers, the transitions and the control graphs, and a transition's body
builds the commit's operations and its successor state together. The class is compiled, when it is
created, into a `StandardProgram` (§4): the commits are those of §4.3, so every check of §4.5 and
every guarantee P-1–P-7 applies unchanged. Nothing here adds an execution rule.

```python
from entelia import Endpoint, Message, Program, State, handle, on_input, transition, invariant

class Phase(Enum): IDLE = "idle"; READY = "ready"

class Request(Message):               # tag "Request" under the key "type"
    value: int

class ProcessorState(State):
    phase: Phase = Phase.IDLE
    value: int = 0
    caller: Endpoint | None = None

class Processor(Program[ProcessorState]):
    type = "example.processor"
    control = "phase"                 # the control state S; the other fields are D

    @handle(Request, source=Phase.IDLE, target=Phase.READY)
    def receive(self, ctx, req):
        ctx.state.value, ctx.state.caller = req.value, ctx.via

    @transition(source=Phase.READY, target=Phase.IDLE)
    def process(self, tx):
        tx.send(tx.state.caller, Request(tx.state.value * 2))
        tx.state.caller = None

    @invariant
    def valid(self, s):
        return s.phase != Phase.READY or s.caller is not None
```

### 7.1 Correspondence with C9

| C9 | Program API | Derived as |
|---|---|---|
| `X = S × D` | the `State` class | its fields; `control = "<field>"` names `S` (absent: no control state, every edge state-preserving) |
| `enc`, `dec` | — | from the annotations (§7.2) |
| `Init` | `State` defaults, `@initial` predicates | `initial(**fields)` builds the state; every `@initial` predicate must hold |
| typed input `In` | `@on_input(M)` | an input decodes if some input handler's message type decodes it |
| `Admit` | `@handle(M, source=, when=)` | the event is one message occurrence that decodes as `M`, the control state is in `source`, `when(ctx, msg)` holds; the first handler in declaration order (a subclass's before its bases'; a name a subclass redefines is its rule, or no rule if undecorated) that matches takes it |
| `H` | the handler body | `ctx.state` changed in place; nothing else is possible |
| `R_h` | `source → target` of the handlers | every declared pair; no target: state-preserving |
| `T` | `@transition(source=, when=)` and its body | the first transition in declaration order whose source holds and whose `when(g)` holds; its body builds `ô` and `x'` through a `Transaction` |
| `R_t` | `source → target` of the transitions | as `R_h` |
| `Rest` | `idle` | `Idle.REST` (default without input handlers) or `Idle.RELEASE` (default with them: never rests, K4); a class attribute or a method `idle(self, state)` |
| `Inv` | `@invariant` predicates | all must hold |
| `π`, `R_base` | `projection` | as §4.1, unchanged |
| schedule | `schedule` | as §4.2, unchanged (default: every arrival, then the transition) |

**Targets.** With one target the SDK sets the control field after the body; a body that sets
another value is refused. With a set of targets the body chooses one (assigning the control
field), and any other value is refused. Without a target the body may not change the control
field. Each rule is checked against the control state before its own body ran (a handler works on
a copy of the state), so a handler cannot take an edge that only another handler declares. `Program.graph()` lists the declared edges, for
display; it is the program's declared graph, not a claim that any edge is reachable.

**Guards, not returns.** A body returns nothing; whether a transition happens is its guard. An
enabled transition is a step even if its body does nothing (C9.3: a transition may keep the
state), so a guard must become false once its work is done, or the executor commits forever.
Nothing rests because a body did nothing: a rest is decided by `idle` only when no handler admits
an event and no transition is enabled.

**Unhandled messages stay.** A message no handler admits is not read: it stays in the channel (C9
P-3, deferred admission). Dropping a message is a handler that does nothing (`@handle(bytes)`
matches any message, raw).

### 7.2 Encoding derived from the state class [I]

`State` and `Message` subclasses are dataclasses. A list, dict, set or record default is copied
for each instance. Supported field types: `None`, `bool`, `int`, `str`, `bytes`, `list[T]`,
`dict[str, T]`, `tuple[T, …]`, `tuple[A, B]`, `A | B` (encoded by the first alternative that
accepts the value), `Enum` (its value), `Endpoint` (`Endpoint.to_json()`: a name, it transfers
nothing), nested `State`/`Message` classes, and `Any` (a value of the codec's data model, §2).
Anything else (a float, a set) is refused when first encoded.

- A **state** encodes to the map of its fields and decodes strictly: exactly those fields, each of
  its type. `dec(enc(x)) = x` holds by construction for these types; §4.5's boundary checks it on
  every state written.
- A **message** encodes to the map of its fields plus its tag: `class Call(Base, tag="call")`, the
  key set once for a protocol (`class Base(Message, tag_key="p")`, default `"type"`; default tag:
  the class name). Decoding needs the tag and every field without a default; unknown fields make it
  another message. `message.payload()` is the payload of one message.
- A program that needs another encoding writes `encode`/`decode` itself, or uses §4 directly.

### 7.3 Handler context and transaction

| | handler `ctx` | transition `tx` |
|---|---|---|
| state | `ctx.state`, changed in place | `tx.state`, changed in place |
| view | `ctx.view` (before the event, C9.3 `Λ_{i−1}`), `ctx.owns(ep)` | `tx.view` (as built so far), `tx.owns(ep)` |
| the event | `ctx.via` (the endpoint read through), `ctx.input_id` | — |
| reading | done by the SDK, in the same commit | none (C9.2: reads are intake only) |
| writing, spawn, dup, xfer, close, term | none (C9.2: handlers have no effects) | `send`, `spawn`, `dup`, `xfer`, `close`, `terminate` |

- `tx.send(ep, m)`: one message (`Message`, `bytes`, a `Payload` or a data-model value), as
  Compute and write.
- `tx.spawn(P, state)`: the child's initial state, a typed initial state of `P` (C9.3 clause 4,
  checked for hosted types). `state` may be a function of the child's own ends (`ends.spawn`,
  `ends.links`) for a child whose state names them (SEL6 `InitLinked`); with `links=k`, `k` more
  channels to the child are made right after it and returned with its end. The names are the
  canonical ones of the commit: no program counts steps.
- `tx.dup(via)`, `tx.xfer(ep, via)`, `tx.close(ep)`, `tx.terminate()`: one step each.
- A transaction is one commit under construction, nothing more: the commit is sent only when built
  and checked, and the Engine checks it again. A call to an external system in a body is not part of
  it and is not undone if the commit is not applied (C3.7); external-effect contracts are the
  program's (for the standard programs, SEL4's Tool record).

### 7.4 Verification

`tests/test_declarative.py`: each rule keeps to its own target (a handler borrowing another's
edge is refused); for declared programs and hand-written C9 twins with the same encoding, `translate` gives the same commit step for step on the same views, refusals included
(intake with deferred admission, control edges, guards, spawn naming its channels, dup, xfer,
send, term, external input); the derived codec round-trips and decodes strictly; targets, graphs
and invariants are enforced; declared programs run on a server, replayed on the oracle.
The standard Agent System (`entelia-sel`) is written with the Program API, and its suite
(end-to-end scenarios, contract checkers, oracle) is the larger check.

### 7.5 Construction: keyed machines, fragments, derived control [I]

Declarations for programs whose control is more than one field. Each compiles into the same C9
program: the control `control(x)`, the graphs `R_h`, `R_t` and the checks of every rule's
successor state. None adds an execution rule, a scheduler or a runtime.

- **Keyed machines.** `keyed = (Keyed("steps", status="st"), …)`: one control state per entry of a
  map field (or of a list field, entries identified by `key=`). An entry the field lacks has
  status `ABSENT`. A rule declares the edges it may take, `moves={"steps": [("waiting", "sent"),
  (ABSENT, "waiting")]}`. After the rule's body, every entry whose status changed, appeared or
  disappeared must have taken one of those edges. A rule may move any number of entries (a Stop, a
  failure cleanup). A rule that declares no moves changes no status. Statuses are hashable values.
- **Fragments.** A `Fragment` is a group of rules and helpers with `writes`, the state fields its
  rules may change, and `needs`, the program methods they call. A program lists its fragments,
  `fragments = (Caller, Intake, …)`. Its rules are its own, then each fragment's, in that order
  (`OWN` in the list places its own rules elsewhere, e.g. after a fragment that sends answers),
  and the first enabled transition in this order is taken. A fragment cannot be a base class of a
  program, so changing inheritance cannot add or reorder rules. A rule of a fragment that changes a
  field outside `writes` is refused. A fragment's rules run with the program as `self`. Two rules
  with one name are refused.
- **Derived control.** `control = derived(f)`: the control state is `f(x)`, a projection. The SDK
  cannot invert it, so it never sets it. With a `target`, the body's successor must project into
  it. Without one, it must project onto the same control state. A field control (`control =
  "phase"`) keeps its meaning: the SDK applies a single target. The two are separate mechanisms.
- **Trace.** `translate(…, trace=True)` fills `Commit.rules`: the handler of each event taken,
  then the transition (a fragment's rules as `Fragment.rule`). It records the one selection the
  commit makes (`handle_traced`), never a second match: tracing cannot change an execution.
- **Order of checks.** A rule's successor is final first (a field control's target applied), then
  checked: control edge, write scope, keyed moves. A keyed field has unique keys and every entry its
  status, a hashable value; otherwise the rule is refused.
- **`Program.describe()`**: the control, the keyed machines with the edges their rules declare,
  the fragments with their scopes, and the rules in their order. It is for review, not a claim that
  any edge is taken.

Not provided: hierarchical states, a workflow engine, effects as `await`. A check over a view —
for example, that the ends a state names are owned — is a condition on the observation a commit
was built on and on the execution built from it. It says nothing about other executors' current
states, messages that arrived after the observation, or external systems. It is added with the
first program that needs it.

`tests/test_construction.py`: entries admitted, reserved and moved together; undeclared moves
(added, skipped, removed) refused; write scopes; fragments listed, not inherited; needs; rule order
by the list; a derived control checked, never set; the trace; `describe`.

**Defaulted fields** (Python SDK; the TypeScript SDK follows). `State.omit_defaults` names
fields encoded only when they differ from their default: absent, such a field decodes to its
default; present with its default, the encoding is not canonical and is refused, so encoding
stays a bijection (`enc(dec(b)) = b`). A library's bookkeeping fields (the SEL's `ctr`, `calls`,
`work`, …) so stay out of every initial state and of every package's initialization descriptor:
the library can change them without changing a package's descriptor. An observer that reads raw
states fills them in with `State.complete` (§7.6).

**Predicate reads.** `@invariant(reads=(field, …))` and `@initial(reads=(field, …))` declare the only
fields a predicate reads. The SDK enforces it: the predicate sees a view of the state that refuses
every other field (`ProgramError`). A creator may then rely on it (§7.6, `unsettled`).

### 7.6 For libraries and tools [I]

A library of programs (as the standard Agent System) and a tool that observes executors or checks
a history need to ask a program what it declares. These are the public names for that; none of
them can change a program or an execution.

| Name | Gives |
|---|---|
| `State.field_schemas()` | each field with the schema of its encoded value |
| `State.complete(value)` | a stored state with the fields `omit_defaults` left out of it, at their encoded defaults; for reading, it is not the state's encoding |
| `Program.predicates()` | the declared predicates, each a `Predicate`: `name`, `kind` (`"initial"`, `"invariant"`), `reads` (`None`: none declared, so any field), `holds(x)` |
| `Program.moves(field)` | the edges `(status, status)` the rules declare for a keyed machine, with `ABSENT` |
| `Program.graph()`, `Program.describe()` | the control graph; the whole construction, for display |
| `initialization.unsettled(program, params)` | the predicates a descriptor with these parameters does not settle |

**Which predicates a descriptor settles.** The states a descriptor builds differ only in its
parameters. So a declared predicate that reads none of them has one value in all of those states,
and the default state decides it. `unsettled` returns the others: those that read a parameter, and
those that declare no reads, unless there are no parameters. For each of these the author shows that the
parameters' schemas make it hold; otherwise the type has no descriptor (worker-package.md §5). It
knows declared predicates only: a program that overrides `is_initial` or `invariant` itself is
checked by its author.

`tests/test_library_interface.py`.

## 8. Testing programs — `entelia.testing`

Programs are tested against a real server started by the test (`entelia-server serve` on a
temporary file). There is no in-process imitation of the Engine: one implementation of the
semantics.

`entelia.testing` is that harness as a pytest plugin (`pytest_plugins = ["entelia.testing"]`), for
this repository's suites and for program repositories alike:

- `start_server(m0, config=None, oracle=True)` → `Server`: a server on a fresh store initialized
  from `m0` (api.md §6); its clients (`engine()`, `admin()`, `external(alias)`) go through the
  **recorder** (`entelia.testing.recorder`), a proxy process that logs every request and answer
  (verification.md §8); `restart()`, `stop(signal)` keep the recorded history whole.
- At teardown the recorded history is checked on the oracle (`oracle-check`; a journal too long for
  one snapshot is read in parts, the last after a `forget`: verification.md §8b), every store must
  still `verify`, and any failure in `HOOK_FAILURES` (also those Worker threads caught) fails the
  test.
- `RESPONSE_HOOKS`: functions that see every response of the clients a `Server` makes. This
  repository's suites add the OpenAPI conformance check (`sdk/python/tests/conftest.py`).
- Binaries: `ENTELIA_SERVER_BIN`, `ENTELIA_ORACLE_BIN`; inside an `entelia` checkout they are built
  with cargo when unset.

## 9. Worker packages — `entelia.packages`, `entelia.initialization`, `entelia-worker`

The Python realization of the worker package contract (worker-package.md, which defines it). A
package is an ordinary Python distribution: one entry point per program type in the group
`entelia.programs`, a manifest `entelia.yaml` beside the package's module, and its initialization
descriptors. `ENTELIA_CATALOG` adds packages known by their metadata only. The SDK knows nothing of
what any package does.

- `installed()`: every package known here, read from manifests without running code, checked
  (worker-package.md §3): its programs are exactly its entry points; compatibility; no type in two
  packages.
- `hosted(names)`: the packages a Worker runs, checked (installed with code, one runtime). Only
  their code is loaded. Their `requires` are not checked.
- `program(type)`: an implementation, where its code is installed. `descriptor(type)`,
  `initial_payload(type, params)`: a type's initial state from its descriptor without its code, or
  else from its code (`initialization.programmatic`); either way the default initial state with the
  given fields.
- `unknown(types)`, `unmet(types)`: diagnostics, never refusals (worker-package.md §4).
- `initialization`: `describe(program, params)` writes a descriptor; `verify(program, descriptor,
  samples)` checks it against the implementation; `check(schema, value)`.
- `State.field_schemas()` / `schema.value_schema(type)`: the schema of each field's encoded values,
  following its codec exactly.
- `entelia-worker [--packages a,b] <engine> <token file> [config.json] [worker id]`: a Worker for the
  named packages (by default every package installed with its code), offered only their types
  (acquire `types`, api.md §3.1). Its runtime is the factory the manifests name (`runtime.worker`,
  `"module:function"`, called as `factory(engine, token, programs, config, **options)`), else the
  SDK's `Worker`. `entelia-worker --list`: the known packages and their types.

Tests: `tests/test_packages.py` (a package declared by a distribution's metadata on `sys.path`,
hosted by `entelia-worker` against a real server), `tests/test_initialization.py` (a type known by its
metadata only, spawned from its descriptor: the same commit as the class-based spawn).
