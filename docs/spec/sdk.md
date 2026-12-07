# Python SDK specification

**Status:** approved (Phase 3, 2026-12-07). The public interface of the package `entelia`
(`sdk/python`), Python ≥ 3.11. Levels: `architecture.md` §2.4. Worker behaviour it implements:
[`worker.md`](worker.md). Wire format: [`api.md`](api.md).

Labels: **[F]** formal, **[I]** implementation decision, **[P]** product detail (a library choice).

The SDK is a convenience. Everything it does can be done with the API alone; the Engine checks
everything again and trusts nothing the SDK computed.

## 0. Modules and dependencies

| Module | Level | Content |
|---|---|---|
| `entelia.wire` | 0 | value types of the wire model, JSON conversion |
| `entelia.codec` | 0 | deterministic encoding of program data (CBOR) |
| `entelia.client` | 0 | `EngineClient`, `ExternalClient`, `AdminClient` |
| `entelia.execution` | 1 | `Execution`: a local-execution builder with local legality and canonical names |
| `entelia.program` | 2 | `StandardProgram`: the Standard Program Model (Core C9) |
| `entelia.worker` | runtime | `Worker`: the K3 loop, leases, capacity, outcome handling |

[P] Runtime dependencies: `httpx` (HTTP client), `cbor2` (encoding). Nothing else. No async
framework is required: the Worker uses threads, one per activation.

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
    def __eq__, __hash__, __len__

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
  keys. `encode` raises `EncodingError` on anything else before calling the library.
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
  [`engine.md`](engine.md) §4.

## 4. Level 2 — `entelia.program` [F, Core C9]

The Standard Program Model `P = (S, D, Init, T, H)` with `Admit`, handlers, transitions and `Rest`,
translated into local executions exactly as C9.3.

```python
class StandardProgram:
    type: ClassVar[str]                                   # τ
    def initial(self, **params) -> Value                  # an element of Init (encoded state x)
    # events
    def admit(self, view: View, x: Value, event: ChannelEvent | ExternalEvent) -> bool
    def handle(self, view: View, x: Value, event) -> Value            # H: the next state x_i
    def transition(self, view: View, x: Value) -> Transition | None   # T, or None
    def rest(self, view: View, x: Value) -> bool                      # Rest

@dataclass class ChannelEvent:  ep: Endpoint; message: Msg            # read of one occurrence
@dataclass class ExternalEvent: input_id: int; body: bytes

@dataclass class Transition:
    state: Value                                          # x'
    fragment: Callable[[Execution], None]                 # builds ô on the Execution: no read
```

**Translation, one commit** (C9.3):

1. **rest** — if `rest(Λ0, x0)` and no event is admitted and no transition chosen: commit `[]`.
2. **intake** — repeatedly, for each candidate event in the program's order (default: endpoints in
   canonical order, messages in canonical order, then external inputs oldest first): if
   `admit(Λ_{i−1}, x_{i−1}, e)`, append `read(p, u, m)` (channel event) and
   `comp({⟨τ, enc(x_i)⟩})` with `x_i = handle(…)`; for an external event only the `comp`, and its
   id goes in the commit's `inputs`. `Λ_i` is the view after these steps.
3. **transition** — `t = transition(Λ_k, x_k)`; if not `None`, run `t.fragment(execution)`; the
   runtime rejects a fragment containing `read`.
4. **final** — `comp({⟨τ, enc(t.state or x_k)⟩})` unless the fragment ended with `term`.
5. A commit with no admitted event and no transition is not a step: the program rests if `rest` is
   true, and otherwise the activation ends with a release.

**Checked structurally by the SDK:** handlers perform no channel operation besides their read;
fragments contain no read; the data after every commit is exactly the typed state; spawns in
fragments copy a payload that decodes as a typed state, and, when the type is one the Worker
hosts, one its `initial` can produce is the author's obligation (C9.3 clause 4). **Not checkable, the
author's obligation:** that `admit`, `handle`, `transition` and `rest` depend only on the view and
the state (P-1 clause 1), and the program's graph and invariants (P-2, P-6).

A program waiting for external input must not rest (K4); `rest` should return `False` in such
states.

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

class ExternalClient:   # submit(alias, bytes) -> id; status(alias, id); outputs(alias, after)
class AdminClient:      # revoke, restore, set_exposure, delete_exposure, journal, executors, channels,
                        # rights(worker=None), executable, snapshot
```

One method per API operation; errors map to exceptions named after the API error codes
(`StaleRight`, `IllegalStepError`, `NotExecutable`, `Unavailable`, …).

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

class Program(Protocol):                  # Level 1 programs
    type: str
    def run(self, act: Activation) -> None    # commit zero or more times; return to release

class Worker:
    def __init__(self, engine: str, programs: list[Program | type[StandardProgram]], *,
                 token: str | None = None, worker_id: str | None = None,
                 max_activations: int = 8, lease_ms: int = 30_000, wait_ms: int = 30_000)
    def run(self) -> None                 # until stop(); handles SIGINT/SIGTERM gracefully
    def stop(self) -> None                # finish running activations, then return
```

- **Dispatch** by the type decoded from the data (K3 step 3). Unknown type or undecodable data →
  release with a `retry_after_ms` hint ([`worker.md`](worker.md) §4.6).
- **Level 2** programs run one translated commit per call and repeat while they make progress; the
  runtime releases when a commit would be neither a step nor a rest.
- **Failure handling** is [`worker.md`](worker.md) §4: heartbeats every `lease_ms / 3`; lost
  responses settled by `outcome`; resubmission of the same `(x, n)` only on `possible: true`;
  backoff on unavailability; `outcome_unknown` settled before any retry; release with a
  `retry_after_ms` hint on program errors. Every value (capacity, lease length, heartbeat period,
  backoff, hints) is a `Worker` parameter with the defaults of [`worker.md`](worker.md).
- **Local checks** before sending: legality (`check`), canonical names when the builder chose
  them, C9 structure for Level 2. A failed local check never reaches the Engine.
- **Graceful stop:** no new acquires; running activations finish or release.

## 7. Testing programs

Programs are tested against a real server started by the test (`entelia-server serve` on a
temporary file). There is no in-process imitation of the Engine: one implementation of the
semantics.
