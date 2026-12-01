# Canonical agent SDK semantics

This document maps every agent SDK function to the model's operations. The contract is white paper §12.1–12.3; the
types are [`../types/types.md`](../types/types.md). An SDK conforms when it produces exactly the result below for every
shared vector in `vectors/`.

## Evaluation

- **A state-function call** receives a `View` and returns one `Transition` or nothing. That is exactly
  \(t(\mathit{view}) = ((S', D'), \mathit{Req}^*)\), with `requests` in call order.
- **A handler call** receives a `View` and an `Event` and returns `Handled`. It has no request methods.
- **On an exception,** nothing is submitted.

## Functions → requests

`next` starts at `View.next` and increases by one for each creating request, in call order.

| SDK function | Appends | Returns |
|---|---|---|
| `x.invoke(binding, args)` | `spawn` of the bound definition (`kind` from the registry; `intent` = `{"def": key, "args": args}`; the implementation hash is fixed in the child's environment) | `{"owner": x.id-as-principal, "n": next}` |
| `x.ask(to, body)` | `ask` | the same, the future EffectRef id |
| `x.send(to, body)` | `send` (`kind: message`, `right: msg`) | its future id |
| `x.control(to, signal)` | `send` of a control (no body); Active only | its future id |
| `x.grant(holder, to, right)` | `grant` | its future id |
| `x.forward(ref, to)` | `forward` | its future id |
| `x.resolve(ref, outcome, value)` | `resolve` | its future id |
| `x.emit(ref, body)` | `emit` | its future id |
| `x.withdraw(ref)` | `withdraw` (M21) | its future id |
| `x.consume(ref)` | `consume` | the ready `(outcome, value)` read from the view |
| `x.kill(exec)` | `kill` (a no-op if the target has already ended) | — |
| `x.end(outcome, value)` | writes `value` where `result` reads it, then `beginEnd(outcome)` (M1) | — |
| `x.goto(s)` | sets `to` | — |
| `x.data` | a working copy of `D`; its final value is `data` | — |
| `x.observe(id)` | — | `absent`, `live(value?)` or `ready(outcome, value?)` from `pout` |
| `x.rights` | — | the SendRefs held (M4) |
| `x.ready()`, `x.held()` | — | the ready EffectRefs (id order); the held EventRefs |
| `x.defer()` (handler) | — | the handler result is `"defer"` |

## Rest

A call is a rest, and nothing is submitted, when all of these hold:
- `to` equals `View.state`;
- `data` equals `View.data` (canonical JSON equality);
- `requests` is empty.

A handler that returns normally is an `admit`, even when it changes nothing.

## Host validation (before submission)

These checks use only the view:
- lifecycle permits each request, exactly as `applyReq` (the table in `spec/types/types.md`). `ask`, `spawn`, `send`,
  `control` and `end` need Active. `consume` needs Active or Ending. The rest need a receiving execution;
- `consume` names a `ready` ref;
- `resolve`, `forward` and `emit` name a ref in `pin` (or, for `emit`, the creation ref);
- no ref is consumed, resolved, forwarded or withdrawn twice in one batch;
- `withdraw` names a `live` ref the agent requested;
- `to` is a declared edge: of \(G_A\) for a state function, of \(R_h\) for a handler;
- `data` validates against the program's data schema, including each state's required data (white paper §12.3).

A failure is a program error. It is reported and not submitted.

## Vectors

`vectors/*.json`: `{"view": View, "event": Event?, "program": name, "expect": Transition | Handled | null}`. Programs
are named functions in `reference/programs/`. Every SDK runs the same vectors.

## Layers used by the reference SDK

These are white paper §12.3; each is a pure translation into the calls above:
- **prelude:** a function tried before each state function. If it changes nothing, the state function runs.
- **ending function:** called instead of the state function while the agent is Ending.

The engine-handling subgraph (`Program.engineHandled`, `hE`, `tH`; Lean `EngineHandle`) has no SDK surface in 0.0.2.
Agents use declared handlers, or the engine default.

## Kernel commands without a request encoding

The engine's own steps are commands of the reference kernel, not requests: `reflect`, `observe`, `admit`, `forwardQ`,
`resolveQ`, `ignore`, `control`, `finish`, `nativeEnd` (`reference/runtime/kernel/Main.lean`). Each is proved to be a
`Step` of the model (`KernelLib.lean`).
