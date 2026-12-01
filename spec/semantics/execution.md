# D1.2 — Execution Domains (Obligation-Driven Execution Calculus)

Status: **APPROVED — GATE D1.2 (Normative Foundation)**  
Layer: **L1 — Execution Calculus** (depends only on [`constitution.md`](constitution.md) and [`domains.md`](domains.md); independent of signals/modes, providers, agents, auth, registries, definitions, bindings, and workers).  
Change record vs. `6593c1d`, v2.5 theorem reuse map, examples, counterexamples, and traces live in [`annex/d1.2-execution-review.md`](annex/d1.2-execution-review.md).

L1 governs only **interaction resources, their movement, and obligation-driven execution existence**. Computational behavior and cooperative signal handling (`STOP`, `CONT`, `TERM`) belong to L2 Provider contracts; composition and authority scopes belong to L3 Core; physical execution and authentication belong to L4 Runtime.

---

## 1. Execution State ($\Sigma_X$)

### 1.1 Layer-Local Value Types

$$\begin{aligned}
\mathrm{Outcome} &::= \mathrm{Ok} \mid \mathrm{Failed} \mid \mathrm{Cancelled} \mid \mathrm{Rejected} \\
\mathrm{Destination} &::= \mathrm{Existing}(x : X) \mid \mathrm{Fresh} \\
\mathrm{Result} &:= \mathrm{Outcome} \times \mathrm{Option}(V) \\
\mathrm{EvId} &::= \mathrm{Msg}(\mathbb{N}) \mid \mathrm{Comp}(I) \\
\mathrm{Event} &::= \mathrm{MsgEv}(n : \mathbb{N},\; s : X,\; b : \mathrm{Option}(V)) \\
&\quad\mid \mathrm{ObsEv}(n : \mathbb{N},\; s : X,\; i : I,\; b : \mathrm{Option}(V)) \\
&\quad\mid \mathrm{CompEv}(s : X,\; i : I)
\end{aligned}$$

Derived event identifier:
$$\mathrm{evId}(\mathrm{MsgEv}(n, \cdot, \cdot)) = \mathrm{evId}(\mathrm{ObsEv}(n, \cdot, \cdot, \cdot)) := \mathrm{Msg}(n), \qquad \mathrm{evId}(\mathrm{CompEv}(\cdot, i)) := \mathrm{Comp}(i)$$

*(Every logical participant—Root $\rho$, Auth, User, Agent, Native—is an execution in $X$. `MsgEv` unifies requests carrying an `EventRef` via $\mathcal{I}$, plain messages, and cooperative signal events handled by L2 Providers.)*

### 1.2 Canonical Execution State & Bootstrap

$$\Sigma_X \;=\; (N,\; \mathrm{evN},\; \mathcal{I},\; Q)$$

| Component | Carrier | Role |
|---|---|---|
| $N$ | $X \rightharpoonup_{\mathrm{fin}} \mathbb{N}$ | Per-execution interaction counters; $\mathrm{dom}(N)$ records all born executions |
| $\mathrm{evN}$ | $\mathbb{N}$ | Engine message sequence counter |
| $\mathcal{I}$ | $I \rightharpoonup_{\mathrm{fin}} \mathrm{Phase}$ | Canonical interaction resource map (§2) |
| $Q$ | $X \rightharpoonup_{\mathrm{fin}} \mathrm{Event}^*$ | Ordered per-execution event queues (defined on live executions) |

**Bootstrap initial state ($\rho = []$ is the sole bootstrap exception):**
$$\Sigma_0 \;=\; (\{\rho \mapsto 0\},\; 0,\; \varnothing,\; \{\rho \mapsto []\})$$

---

## 2. Canonical Interaction State & Derived Resources

### 2.1 Interaction Phase (No Special `CreationRef` Location)

$$\begin{aligned}
\mathrm{Loc} &::= \mathrm{Held}(x : X) \mid \mathrm{Queued}(x : X,\; n : \mathbb{N}) \\
\mathrm{Phase} &::= \mathrm{Open}(l : \mathrm{Loc},\; \mathrm{obs} : \mathrm{Option}(V)) \\
&\quad\mid \mathrm{Pending}(r : \mathrm{Result},\; \mathrm{obs} : \mathrm{Option}(V)) \\
&\quad\mid \mathrm{Ready}(r : \mathrm{Result}) \\
&\quad\mid \mathrm{Finished}(r : \mathrm{Option}(\mathrm{Result}))
\end{aligned}$$

- The interaction `creation(y)` creating $y = \mathrm{child}(i)$ is an **ordinary** `Open` interaction delivered to $Q(y)$—no special `Creation` location exists.
- Results belong strictly to **Interactions** ($\mathrm{Result} = \mathrm{Outcome} \times \mathrm{Option}(V)$), never to executions as a whole.
- `Finished(optR)` retains settled results solely as **proof-only ghost history** for settlement finality; concrete engines need not retain finished payloads indefinitely.

Derived holder: $\mathrm{holder}(\mathrm{Held}(x)) := x$, $\mathrm{holder}(\mathrm{Queued}(x, \cdot)) := x$.

### 2.2 Derived Resource Projections

All interaction resource sets are pure projections of $\mathcal{I}$ (no independent `P_in`, `P_out`, `holdsOwn`, or `Event.ref`):

$$\begin{aligned}
R(x) &:= \{i \in \mathrm{dom}(\mathcal{I}) \mid \exists l, \mathrm{obs},\; \mathcal{I}(i) = \mathrm{Open}(l, \mathrm{obs}) \land \mathrm{holder}(l) = x\} \\
P_{\mathrm{in}}(x) &:= \{i \in \mathrm{dom}(\mathcal{I}) \mid \exists \mathrm{obs},\; \mathcal{I}(i) = \mathrm{Open}(\mathrm{Held}(x), \mathrm{obs})\} \\
\mathrm{refOf}(x, n) &:= \text{the unique } i \in \mathrm{dom}(\mathcal{I}) \text{ with } \exists \mathrm{obs},\; \mathcal{I}(i) = \mathrm{Open}(\mathrm{Queued}(x, n), \mathrm{obs}) \text{ (or } \mathrm{none}\text{)} \\
E_{\mathrm{live}}(x) &:= \{(i, \mathrm{obs}) \mid i \in \mathrm{dom}(\mathcal{I}) \land \mathrm{owner}(i) = x \land (\mathcal{I}(i) = \mathrm{Open}(\cdot, \mathrm{obs}) \lor \mathcal{I}(i) = \mathrm{Pending}(\cdot, \mathrm{obs}))\} \\
E_{\mathrm{ready}}(x) &:= \{(i, r) \mid i \in \mathrm{dom}(\mathcal{I}) \land \mathrm{owner}(i) = x \land \mathcal{I}(i) = \mathrm{Ready}(r)\} \\
E(x) &:= E_{\mathrm{live}}(x) \cup E_{\mathrm{ready}}(x)
\end{aligned}$$

### 2.3 Structural Conservation Law (Derived Theorem)

For every $i \in \mathrm{dom}(\mathcal{I})$, let $r(i), c(i), d(i), z(i) \in \{0, 1\}$ indicate whether $\mathcal{I}(i)$ is `Open`, `Pending`, `Ready`, or `Finished`, respectively. Because `Phase` is a disjoint 4-constructor sum:

$$\forall i \in \mathrm{dom}(\mathcal{I}),\qquad r(i) + c(i) + d(i) + z(i) = 1, \qquad \#\mathrm{EffectRef}_{\mathrm{live}}(i) = r(i) + c(i), \qquad \#\mathrm{EffectRef}_{\mathrm{ready}}(i) = d(i)$$

---

## 3. Obligation-Driven Existence, Kernel Boundary & `Roots_X`

### 3.1 Root Reachability, Birth, and Finality (All Derived)

Define the directed **obligation edge relation** between executions:

$$x \to_{\Sigma_X} y \;:\iff\; \exists i \in R(y),\; \mathrm{owner}(i) = x$$

Live, born, and permanently dead executions are **purely derived** from $\mathcal{I}$ and $N$:

$$\mathrm{Born}(\Sigma_X) := \mathrm{dom}(N), \qquad L(\Sigma_X) := \mathrm{Reach}_{\to_{\Sigma_X}}(\rho), \qquad \mathrm{Dead}(\Sigma_X) := \mathrm{Born}(\Sigma_X) \setminus L(\Sigma_X)$$

where $\mathrm{Reach}_{\to_{\Sigma_X}}(\rho) = \bigcup_{k \ge 0} \mathrm{Live}_k$ with $\mathrm{Live}_0 := \{\rho\}$ and $\mathrm{Live}_{k+1} := \mathrm{Live}_k \cup \{y \in X \mid \exists x \in \mathrm{Live}_k,\; x \to_{\Sigma_X} y\}$.

- **Birth:** Creating $y = \mathrm{child}(i)$ requires $y \notin \mathrm{Born}(\Sigma_X)$, initializes $N(y) := 0$, and delivers `EventRef(i)` to $Q(y)$ from an owner $x \in L(\Sigma_X)$ (so $y \in L'$).
- **No resurrection:** Because $y$ stays in $\mathrm{dom}(N)$ after death, $y \in \mathrm{Dead}(\Sigma_X)$ can never be re-created or targeted by `Existing(y)`. Preventing resurrection is an explicit transition precondition, not guaranteed by `Collect` alone.
- **Cycle collection:** Any subset of executions holding only circular obligations among themselves is unreachable from $\rho$, excluded from $L(\Sigma_X)$, and collected atomically.
- **User accounts vs. API sessions:** Long-lived logical User executions sit under $\rho$ (via Auth execution) in $L(\Sigma_X)$; API login sessions are L4 authentication grants `Authenticated(actor, x)` whose revocation does not end the User execution.

### 3.2 L1 Resource Authority & Acyclic L3→L1 Boundary

Intrinsic L1 resource authorities are derived directly from $\mathcal{I}$:

$$\begin{aligned}
\mathrm{CanResolve}(x, i) &:\iff i \in P_{\mathrm{in}}(x) \\
\mathrm{CanForward}(x, i) &:\iff i \in P_{\mathrm{in}}(x) \\
\mathrm{CanEmit}(x, i) &:\iff i \in P_{\mathrm{in}}(x) \\
\mathrm{CanWithdraw}(x, i) &:\iff \mathrm{owner}(i) = x \land \exists l, \mathrm{obs},\; \mathcal{I}(i) = \mathrm{Open}(l, \mathrm{obs}) \qquad (\text{see D2 / } \mathbf{S13}) \\
\mathrm{CanConsume}(x, i) &:\iff \mathrm{owner}(i) = x \land \exists r,\; \mathcal{I}(i) = \mathrm{Ready}(r)
\end{aligned}$$

L1 does **not** reference Core state or introduce an independent `SendRef` primitive. Cross-execution composition and authorization live cleanly above L1 inside one atomic transaction:

$$\mathrm{CoreRequest} \xrightarrow{\mathrm{Resolve}} \mathrm{KernelOp} \xrightarrow{\mathrm{Realize}} \Sigma'_X$$

Core checks bindings, environments, and authority scopes to determine an authorized `KernelOp`; the L1 Kernel independently validates resource ownership, non-resurrection (`y ∈ L` / `y ∉ Born`), and executes atomically.

### 3.3 L1 Contribution to `Roots(Σ)` (D1.1 Interface)

$$\begin{aligned}
\mathrm{Roots}_X(\Sigma_X) :=\; &\{v \mid \exists i \in \mathrm{dom}(\mathcal{I}),\; \mathcal{I}(i) \in \{\mathrm{Open}(\cdot, \mathrm{Some}(v)),\; \mathrm{Pending}((\cdot, \mathrm{Some}(v)), \cdot),\; \mathrm{Pending}(\cdot, \mathrm{Some}(v)),\; \mathrm{Ready}((\cdot, \mathrm{Some}(v)))\}\} \\
&\cup \{v \mid \exists x \in \mathrm{dom}(Q),\; \exists e \in Q(x),\; e \in \{\mathrm{MsgEv}(\cdot, \cdot, \mathrm{Some}(v)),\; \mathrm{ObsEv}(\cdot, \cdot, \cdot, \mathrm{Some}(v))\}\}
\end{aligned}$$

`Finished(optR)` is **explicitly excluded** from $\mathrm{Roots}_X(\Sigma_X)$ (proof-only ghost history).

---

## 4. Seven Primitive Transformations & Unified Settlement/Collection

Exact operation preconditions, event causality (`forward` sender/payload, post-`withdraw` remaining `MsgEv`, `ObsEv` reflection order), and refusal precedence belong to **D2**. Structurally, all L1 transitions compose seven transformations:

1. **Allocate:** $\varnothing \to \mathrm{Open}(l, \mathrm{none})$ (allocating $i := (x, N(x))$ and advancing $N(x)$).
2. **Deliver:** Enqueue `Event` at $Q(y)$ (for `Fresh`, also initialize $y := \mathrm{child}(i)$ with $N'(y) := 0, Q'(y) := [\mathrm{MsgEv}(n, x, b)]$; for `Existing(y)` with $y \in L$, append to $Q(y)$).
3. **Transfer:** $\mathrm{Open}(l, \mathrm{obs}) \to \mathrm{Open}(l', \mathrm{obs})$ (`admit`: $\mathrm{Queued}(x, n) \to \mathrm{Held}(x)$; `forward`: $\mathrm{Held}(x) \to \mathrm{Queued}(y, n')$ with $y \in L$, **including tail-call delegation of an execution's initial `EventRef`**, followed by `Collect`).
4. **Settle:** $\mathrm{Open}(l, \mathrm{obs}) \to \mathrm{Pending}(r, \mathrm{obs})$ (enqueues $\mathrm{CompEv}(\cdot, i)$ at $Q(\mathrm{owner}(i))$ if $\mathrm{owner}(i)$ remains live, else $\to \mathrm{Finished}(\mathrm{Some}(r))$), followed by `Collect`. Forced cancellation `Cancel(i)` is `Settle` with $r = (\mathrm{Cancelled}, \mathrm{none})$.
5. **Reflect:** $\mathrm{Pending}(r, \mathrm{obs}) \to \mathrm{Ready}(r)$ (consuming $\mathrm{CompEv}(\cdot, i)$ from $Q(\mathrm{owner}(i))$).
6. **Consume:** $\mathrm{Ready}(r) \to \mathrm{Finished}(\mathrm{Some}(r))$.
7. **Collect (Tentative-State One-Step Reachability Closure):**
   Given tentative post-operation state $\widehat{\Sigma} = (\widehat{N}, \widehat{\mathrm{evN}}, \widehat{\mathcal{I}}, \widehat{Q})$, define:
   $$L^* := \mathrm{Reach}_{\to_{\widehat{\mathcal{I}}}}(\rho), \qquad D^* := \mathrm{dom}(\widehat{N}) \setminus L^*$$
   and finalize atomically:
   $$\mathcal{I}'(i) := \begin{cases} \mathrm{finish}(\widehat{\mathcal{I}}(i)) & \mathrm{owner}(i) \in D^* \\ \widehat{\mathcal{I}}(i) & \text{otherwise} \end{cases}, \qquad Q' := \widehat{Q}\big|_{L^*}$$
   where $\mathrm{finish}$ preserves any already-settled result (`Pending(r, _)`, `Ready(r)`, `Finished(r)` → `Finished(Some r)` / unchanged) and settles `Open` to `Finished(Some (Cancelled, none))`. *(Uniformly handles previously dead executions, dying live executions, and executions created and dropped within the same transaction.)*

**Unified Immediate/Failed Settlement & Derived Forced Termination:**
- *Unified effect lifecycle:* Every accepted effect follows the uniform progression
  $$\mathrm{AcceptedEffect} \;\leadsto\; \mathrm{Allocate} \;\leadsto\; \mathrm{Settle} \;\leadsto\; \mathrm{Reflect} \;\leadsto\; \mathrm{Consume}$$
  An immediately completing operation or immediate delivery failure may settle within the same transaction to `Pending(r, none)` (with queued `CompEv`) without externally exposing `Open`; eliding `Reflect` directly to `Finished` is permitted only for result-free successes when Provider observability is strictly identical.
- *Execution `KILL(x)` ($x \in L \setminus \{\rho\}$):* Defined as atomic cancellation of all obligations on $x$ followed by collection:
  $$\mathrm{Kill}(x) \;:= \; \mathrm{CancelAll}(R(x)) \;;\; \mathrm{Collect}$$
  preserving every interaction's $(\mathrm{Cancelled}, \mathrm{none})$ settlement result to surviving owners before collecting $x$ and any newly unreachable executions.
- *Authority Scope Revocation (L3):* Revokes Core scope $S$ and applies $\mathrm{CancelAll}(\bigcup_{x \in \mathrm{Execs}(S)} R(x)) \;;\; \mathrm{Collect}$.

---

## 5. Property Separation (`Valid_X`)

- **Definitional:** `Event` 3-constructor ADT; `Phase` 4-constructor sum; `Loc` has no `Creation` tag; `R`, `P_in`, `E`, `refOf`, `Born`, `L`, `Dead` are pure projections of $(N, \mathcal{I})$.
- **State invariants ($\mathrm{Valid}_X(\Sigma_X)$):**
  1. **Bootstrap & liveness domains:** $\rho \in \mathrm{Born}$, $L(\Sigma_X) \subseteq \mathrm{Born}$, $\mathrm{dom}(Q) = L(\Sigma_X)$.
  2. **Allocation alignment:** $\mathrm{dom}(\mathcal{I}) = \{(x, n) \mid x \in \mathrm{Born} \land n < N(x)\}$; for every $y \in \mathrm{Born} \setminus \{\rho\}$, $\mathrm{parent}(y) \in \mathrm{Born}$ and $\mathrm{creation}(y) \in \mathrm{dom}(\mathcal{I})$.
  3. **Queue uniqueness & bounds:** Each $Q(x)$ has distinct $\mathrm{evId}(e)$; every message number $n$ in any queue satisfies $n < \mathrm{evN}$ and appears in at most one queue globally.
  4. **Strict ownership & liveness:**
     - $\mathcal{I}(i) = \mathrm{Open}(l, \mathrm{obs}) \implies \mathrm{owner}(i) \in L(\Sigma_X) \land \mathrm{holder}(l) \in L(\Sigma_X)$.
     - $\mathcal{I}(i) \in \mathrm{Pending} \cup \mathrm{Ready} \implies \mathrm{owner}(i) \in L(\Sigma_X)$.
  5. **Bidirectional queue–phase correspondence:**
     - $\mathcal{I}(i) = \mathrm{Open}(\mathrm{Queued}(x, n), \cdot) \implies x \in L(\Sigma_X) \land \exists s, b,\; \mathrm{MsgEv}(n, s, b) \in Q(x)$, and at most one $i$ maps to a given $(x, n)$.
     - $\forall x \in \mathrm{dom}(Q),\; \forall s, i,\; \mathrm{CompEv}(s, i) \in Q(x) \implies x = \mathrm{owner}(i) \land \exists r, \mathrm{obs},\; \mathcal{I}(i) = \mathrm{Pending}(r, \mathrm{obs})$.
     - $\forall i \in \mathrm{dom}(\mathcal{I}),\; (\exists r, \mathrm{obs},\; \mathcal{I}(i) = \mathrm{Pending}(r, \mathrm{obs})) \implies \exists s,\; \mathrm{CompEv}(s, i) \in Q(\mathrm{owner}(i))$.
- **Transition obligations (D2):** $\mathrm{Born}$, $N(x)$, and $\mathrm{evN}$ grow monotonically; dead executions are never targeted or resurrected ($\mathrm{Dead}(\Sigma_X) \subseteq \mathrm{Dead}(\Sigma'_X)$); once settled (`Pending`/`Ready`/`Finished`), `Result` never changes and `Finished` never reopens; every transition checks L1 resource ownership and accepts only authorized `KernelOp`s.
- **Derived theorems:**
  1. **Resource conservation:** $r(i) + c(i) + d(i) + z(i) = 1$, $\#\mathrm{EffectRef}_{\mathrm{live}}(i) = r(i) + c(i)$, $\#\mathrm{EffectRef}_{\mathrm{ready}}(i) = d(i)$.
  2. **Dead-execution emptiness:** For every $d \in \mathrm{Dead}(\Sigma_X)$, $R(d) = \varnothing$, $E(d) = \varnothing$, and $d \notin \mathrm{dom}(Q)$.
  3. **One-step `Collect` idempotence:** Finishing interactions with $\mathrm{owner}(i) \in D^*$ removes only edges originating in $D^*$ and encounters zero `EventRef`s owned by $L^*$ inside $D^*$, so $\mathrm{Reach}_{\to_{\mathcal{I}'}}(\rho) = L^*$ holds in one step.
  4. **No unreachable zombie cycles:** Every live execution has a finite directed obligation path from $\rho$.
