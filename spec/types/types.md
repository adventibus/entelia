# Canonical types

Language-independent. Each type names the Lean definition it encodes (`formal/lean/Entelia/Model/Types.lean`,
`Agent.lean`). Every SDK and the protocol use exactly these JSON encodings, so all languages compute the same ids,
views and results.

## Encoding rules

- JSON, with keys sorted and no insignificant whitespace (RFC 8785 canonicalisation), for hashing and test vectors.
- Integers are JSON numbers ≤ 2⁵³ − 1. Larger values are strings.
- Strings are UTF-8, NFC-normalised before hashing.
- On the wire, every optional field is present, and `null` means absent. For hashing and vectors, a JSON `null`
  field and an omitted field are the same. Inside user payloads, `null` is an ordinary value.
- **Values** (bodies, results, intents) are canonical JSON *text*, carried as strings by the reference kernel (its
  `V = String`). The logical value is the parsed JSON; SDKs decode on reading.
- Binary data is an `ObjectRef`, never inline.

## Identities

| Type | Encoding | Lean |
|---|---|---|
| `Principal` | `{"user": n}` or `{"exec": ExecId}` | `Principal.user`, `Principal.exec` |
| `ExecId` | `{"user": n, "path": [n, …]}` — the creating user and the child-index path | `ExecId` |
| `InteractionId` (`IxId`) | `{"owner": Principal, "n": k}` — the requester and its counter value | `IxId` |
| `EvId` | `{"msg": n}` or `{"comp": IxId}` | `EvId` |
| `RequestId` | string, chosen by the client; idempotency key (not in the logical model) | — |
| `Epoch` | integer, per execution assignment | `Concurrent.lean` lease epoch |

- **Child identity.** `p.child(n)` is the `ExecId` of the execution that `p` creates with its `n`-th interaction.
- **Creation ref.** An execution's creation ref is `x.creation = {"owner": x.parent, "n": last(x.path)}`.

## Values, outcomes, lifecycle

| Type | Encoding |
|---|---|
| `Outcome` | `"ok"`, `"failed"`, `"cancelled"`, `"rejected"` (exactly `Outcome` in Lean) |
| `Life` | `"active"`, `"stopped"`, `{"ending": Outcome}`, `{"ended": Outcome}` |
| `EStat` | `{"live": value?}` or `{"ready": {"outcome": Outcome, "value": value?}}` |
| `Kind` | `"message"`, `"observation"`, `{"completion": Outcome}`, `{"control": "stop"|"cont"|"term"}` |
| `Event` | `{"id": EvId, "kind": Kind, "sender": Principal, "about": IxId?, "ref": IxId?, "body": value?}` |
| business payload | a JSON object with a string `"type"` (M22: declarations are by `type`) |

## Requests (`Req`)

The wire form is flat: `{"op": …, …}`. Lean names are in parentheses.

| JSON | Lean | Takes the next interaction number (M3) | Lifecycle (`applyReq`) |
|---|---|---|---|
| `{"op":"ask","to":Principal,"body":value?}` | `ask` | yes | Active |
| `{"op":"spawn","kind":"agent"|"native","intent":value?}` | `spawn` | yes | Active |
| `{"op":"send","to":Principal,"body":value?}` — a message | `send … .message … .msg` | yes | Active |
| `{"op":"send","to":Principal,"control":"stop"|"cont"|"term"}` — a control, no body | `send … (.control c) none .ctl` | yes | Active |
| `{"op":"grant","holder":Principal,"to":Principal,"right":"msg"|"ctl"}` | `grant` | yes | receiving |
| `{"op":"forward","ref":IxId,"to":Principal}` | `forward` | yes | receiving; the ref held in `pin` |
| `{"op":"resolve","ref":IxId,"outcome":Outcome,"value":value?}` | `resolve` | yes | receiving; the ref held in `pin` |
| `{"op":"emit","ref":IxId,"body":value?}` | `emit` | yes | receiving; the ref held (or the creation ref); its owner receiving |
| `{"op":"withdraw","ref":IxId}` | `withdraw` (M21) | yes | receiving; the requester's own live ref |
| `{"op":"consume","ref":IxId}` | `consume` | no | Active or Ending; the ref ready |
| `{"op":"kill","exec":ExecId}` | `kill` | no | receiving; control right over the target; a no-op if the target has ended |
| `{"op":"beginEnd","outcome":Outcome}` | `beginEnd` | no | Active |

"Receiving" means Active, Stopped or Ending. A decoder must reject an unknown `kind`, `right` or `op`; the reference
kernel is lenient here.

**Failed requests.** Only `ask`, `send` and `forward` have a Failed path. When their target cannot receive, the request
still takes its number, and its pair resolves `Failed` in `pout` (`doFail`). Every other invalid request is refused,
together with its whole batch, and takes no number.

**What a creating request leaves in `pout`.** `ask` and `spawn` leave a live EffectRef. A successful `send`, `grant`,
`forward`, `resolve`, `emit` or `withdraw` leaves nothing: its pair is finished at once. A failed `ask`, `send` or
`forward` leaves `ready failed`, to be consumed.

**Engine operations also take numbers.** The engine's default forward and resolve of a queued event (`doForwardQ`,
`doResolveQ`) take the next number of the principal they act for.

## View and result

| Type | Encoding | Lean |
|---|---|---|
| `View` | `{"id": ExecId, "life": Life, "state": S, "data": D, "pin": [IxId], "pout": [[IxId, EStat]], "next": n, "rights": [[Principal, Right]]}` | `View` (`rights`: M4) |
| environment | `{"def", "config", "bindings"}`: fixed at creation (Core 𝓑) and passed to the program beside the view | Core `Env` (`Core.lean`); not part of Lean `View` |
| `Transition` (submitted) | `{"to": S, "data": D, "requests": [Req]}`, or absent (rest) | `(Ctx', Req*)` of `Program.t` |
| `Handled` | `{"admit": {"to": S, "data": D}}` or `"defer"` | `Program.h`, `accepts` |
| end value | read from `D` by the program's `result` | `Program.result` (M1) |
