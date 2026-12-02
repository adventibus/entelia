# Representative Complete State Traces — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 2**. Every step follows from [`D1.2-execution.md`](D1.2-execution.md) Part II and [`D2-operations.md`](D2-operations.md); where an open decision changes the outcome, the trace says so and shows both outcomes.

**Notation.** $e: a \to c$ means $\mathcal{I}(e) = (a, c)$ ($a$ holds $e^+$, $c$ holds $e^-$). $Q(x)(e^\pm) = [\ldots]$ lists a partition. $\mathrm{Ord} \ni a{<}c$ lists stored pairs ($\rho$'s pairs are implicit). `Collect` is shown only when it changes something. $f_y$ is $\mathrm{rc}(y)$, the root connection of $y$.

**Assumption for all traces (open decision `D-1`).** Under the literal termination rule, every execution created by $\rho$'s own request is terminated at the boundary of its birth (T14.3), so no execution could ever be alive to act. The traces therefore assume **`D-1` option (a)**: only $\mathrm{rc}(y)$ counts as a root connection, $P_\rho(y) := P(y) \cap \{\mathrm{rc}(y)^-\}$; a pipe requested by $\rho$ itself counts as work. Order lifetime (`D-2`) is stated where it matters.

---

## Setup S — bootstrap

Genesis: $N = \{\rho \mapsto 0\}$, everything else empty. $\rho$'s Bootstrap commits `CreateRoot(ρ, Main, …, b₀)`:

| Step | State change |
|---|---|
| `Allocate(ρ)` ×2 | $c_A = (\rho, 0)$, $f_A = (\rho, 1)$; $N(\rho) = 2$; $A := \mathrm{child}(c_A) = [0]$ |
| `Initialize(A, init)` | $N(A) = 0$, $Q(A) = \varnothing$, context, environment, $\mathrm{att}_A = \mathrm{System}$ |
| `Split(f_A, A, none)` | $f_A: \rho \to A$, partition registered silently |
| `Split(c_A, A, some(b₀))` | $c_A: \rho \to A$, $Q(A)(c_A^-) = [\mathrm{Arrive}(1, \rho, b_0)]$ |
| (no `Transfer`: requester is $\rho$) | |
| `Collect` | under `D-1`(a): $P(A) = \{c_A^-, f_A^-\} \ne P_\rho(A) = \{f_A^-\}$ → $A$ live |

$A$ is a long-running system Agent: it never resolves $c_A$ while the system runs. $A$'s Handler processes `Arrive(1)`.

---

## T1 — Fresh creation with root connectivity
$A$ commits `InvokeBinding(A, "worker", …, b)`; $N(A) = 0$.
1. `Allocate` ×2: $c = (A, 0)$, $f_B = (A, 1)$; $B := [0, 0]$; $N(A) = 2$.
2. `Initialize(B)`; `Split(f_B, B, none)`: $f_B: \rho \to B$; `Split(c, B, some(b))`: $c: \rho \to B$, $Q(B)(c^-) = [\mathrm{Arrive}(2, A, b)]$.
3. `Transfer(c, +, A, none, none)`: tentative $(A, B)$, `incomparable` ($B$ is new) → `Extend(A, B)`: $\mathrm{Ord} \ni A{<}B$ → $c: A \to B$, $c^+$ registered at $A$ silently.
4. `Collect`: nothing. **Boundary check:** directions $A \prec B$, $\rho \prec B$; $P_\rho(B) = \{f_B^-\}$, $P(B) \ne P_\rho(B)$; $B$ fully initialized. Reply `enc(c)`; $\mathrm{rev}(A)$ advances ($c^+$ joined its view).

**Final:** $c_A: \rho \to A$, $f_A: \rho \to A$, $c: A \to B$, $f_B: \rho \to B$; $\mathrm{Ord} = \{A{<}B\}$.

## T2 — Bidirectional communication
From T1. $\mathrm{in}(B)$, $\mathrm{out}(B)$ admit the values below.
1. $B$'s Handler consumes `Arrive(2)` and proposes `Send(B, c, −, "50%")`: $Q(A)(c^+) = [\mathrm{Data}(3, B, \text{"50\%"})]$ → $A$'s *Transition* input (polarity $+$).
2. $A$'s Transition consumes `Data(3)` and proposes `Send(A, c, +, "fast")`: $Q(B)(c^-) = [\mathrm{Data}(4, A, \text{"fast"})]$ → $B$'s *Handler* input (polarity $-$).
3. $B$ consumes `Data(4)`. No endpoint moved; one pipe carried data both ways; no reverse pipe exists.

## T3 — Root signal
From T1. The Bootstrap of $\rho$ commits `Send(ρ, f_B, +, Pause)` with $\mathrm{Pause} \models \mathrm{in}(B)$: $Q(B)(f_B^-) = [\mathrm{Data}(5, \rho, \mathrm{Pause})]$.
- $B$ declares it → its Handler reacts (e.g. checkpoints its context).
- $B$ does not declare it → `EngineDefault` consumes it and nothing else (it is `Data`, not `Arrive`; the root connection is never rejected).
A signal is ordinary data on an ordinary pipe; $\rho$ is not a conversational peer.

## T4 — Transfer of either endpoint
From T2. $B$ creates $D$ (as T1): $d: B \to D$, $f_D: \rho \to D$; `Extend(B, D)` adds $B{<}D$ and $A{<}D$ (predecessors of $B$): $\mathrm{Ord} = \{A{<}B, B{<}D, A{<}D\}$.
1. **Obligation ($e^-$).** $B$ commits `Forward(B, c, −, Existing(D), b', none)`: $\mathrm{Conn}(B, D)$ by $d^+$; $c$ has no `Delivery`; contract check $\mathrm{in}(B) \le \mathrm{in}(D)$, $\mathrm{out}(D) \le \mathrm{out}(B)$, $b' \models \mathrm{in}(D)$. Tentative $(A, D)$: `keep` → $c: A \to D$, $Q(D)(c^-) = [\mathrm{Arrive}(6, B, b')]$. $B$ still holds $d^+$ → live.
2. **Request ($e^+$).** $A$ also created $E$ ($g: A \to E$, $A{<}E$). $A$ commits `Forward(A, c, +, Existing(E), b'', none)`: $\mathrm{Conn}(A, E)$ by $g^+$. Tentative $(E, D)$ → T5.

Note: after step 1, $A$ holds $c^+$ whose counterpart is $D$, so $\mathrm{Conn}(A, D)$ holds — possession of a request into $D$ is reach to $D$. Recorded in `D-4`.

## T5 — Transfer between incomparable executions (extension)
Continuing T4.2: $\mathrm{classify}(E, D)$: $E \ne D$, neither $E{<}D$ nor $D{<}E$ → `incomparable` → `Extend(E, D)`: adds $E{<}D$ (no predecessor of $E$ other than $A$, and $A{<}D$ is present). $c: E \to D$, $Q(E)(c^+) = [\mathrm{Arrive}(7, A, b'')]$ → $E$'s Transition.
- $\mathrm{Ord} = \{A{<}B, B{<}D, A{<}D, A{<}E, E{<}D\}$, still irreflexive and closed.
- **Order lifetime (`D-2`).** When $c$ is later joined, no pipe justifies $E{<}D$. (a) Monotone: $E{<}D$ stays until $E$ or $D$ is collected; a later pipe $D \to E$ is then `reversed` and refused although nothing relates them. (b) Released: $E{<}D$ is removed — but the closure must then be recomputed from the pipes still open, and pairs implied only through $E{<}D$ go too.

## T6 — Reversed relationship refused
State: $A{<}B{<}D$; $A$ holds $c^+$ with $c^-$ at $D$ (T4.1) and also $h: A \to B$ (an earlier `Call(A, Existing(B), …)`).
- $A$ commits `Forward(A, h, +, Existing(D), b, none)`: $\mathrm{Conn}(A, D)$ by $c^+$; tentative $(D, B)$; $B \prec D$ → `reversed` → undefined → commit **refused `invalid`**. $\mathcal{I}$, $\mathrm{Ord}$, $N$, queues, $c_A$ unchanged; no identity was allocated.

## T7 — Authorized reunion and Join
1. **Settlement.** $D$ commits `Resolve(D, c, (Ok, w))` with $w \models \mathrm{out}(D)$: `Transfer(c, −, E, none, some(Ok, w))` → `equal` → `Join`: $c \notin \mathrm{dom}(\mathcal{I})$, $Q(E)(c^+) \mathrel{+\!+}= [\mathrm{End}(8, (\mathrm{Ok}, w))]$. No `Conn(D, E)` is needed: holding $c^-$ is the authority.
2. **Reunion without outcome.** If instead $E$ (holding $c^+$, $\mathrm{Conn}(E, D)$ by $c$ itself) commits `Forward(E, c, +, Existing(D), b, none)`: `equal` with $\mathrm{onJoin} = \mathrm{none}$ → **refused `invalid`**. With $\mathrm{onJoin} = \mathrm{some}(r)$ it would join at $D$ and deliver $\mathrm{End}(r)$ to $D$'s $c^+$ partition — see `D-5`.
3. **Cancellation** is reunion at the requester: T15.

## T8 — Creator termination after transfer
From T4.1 (before T4.2): $P(B) = \{f_B^-, d^+\}$.
1. **Tail call.** Had $B$ held only $c^-$ besides $f_B^-$ and forwarded $c^-$ to a fresh child (T9), $P(B) = \{f_B^-\}$ at the end of the `Forward` → `Collect`: `Release(B)`: $f_B$ joined with $(\mathrm{Ok}, \mathrm{none})$, $Q(\rho)(f_B^+) = [\mathrm{End}(\ldots)]$; $B$'s queue and its $\mathrm{Ord}$ pairs removed. Pairs between others ($A{<}D$) stay — they were stored closed.
2. **Last awaited result.** In T4.1, when $D$ resolves $d$: $Q(B)(d^+) = [\mathrm{End}(r)]$, $P(B) = \{f_B^-\}$ → $B$ is terminated in the same `Collect`, **before any Transition can process $r$**: $r$ is discarded with $B$ (`D-3`).

## T9 — Fresh handover and refresh
$B$ holds $c: A \to B$ and $f_B$ only; its context has grown large.
1. $B$ commits `Forward(B, c, −, Fresh("self", …), b_{compact}, none)` (a frozen binding to its own Definition).
2. `Birth(B, init, —, identity-only)`: $c' = (B, k)$, $f' = (B, k{+}1)$, $B' = \mathrm{child}(c')$; `Initialize(B')`; `Split(f', B', none)`; $c'$ stays unused.
3. `Transfer(c, −, B', some(b_{compact}), none)`: tentative $(A, B')$ `incomparable` → `Extend(A, B')`: $A{<}B'$ (and $A$'s predecessors). $Q(B')(c^-) = [\mathrm{Arrive}(m, B, b_{compact})]$.
4. `Collect`: $B$ terminated (tail call, T8.1). $B'$ continues the obligation with a fresh context. $A$ notices nothing: its $c^+$ never moved; any `Data` $A$ sent before step 3 stays in $B$'s partition and is discarded with $B$ (`D-3`).

**Provenance:** $\mathrm{req}(c) = A$ and $\mathrm{creation}(B') = c'$ with $\mathrm{req}(c') = B$; no order pair $B{<}B'$ is created (there is no pipe between them).

## T10 — User Effect via an Auth-Provider Definition
1. System Auth execution $S$ (alive like $A$ in S) verifies credentials in $\Omega$ and commits `Authenticate(S, a)`: $\mathrm{Sessions} = \{a\}$.
2. $S$ commits `CreateRoot(S, Session, …, att = User(a), …)` — allowed: $S$ is Auth-bound, authorized, $a \in \mathrm{Sessions}$. Session execution $U_0$ with $\mathrm{att} = \mathrm{User}(a)$; $U_0$ creates agent $U$, which **inherits** $\mathrm{User}(a)$ (no choice).
3. $U$ commits `InvokeBinding(U, "ask", …, q)` targeting Auth Definition `Ask`: ordinary Birth: $k: U \to K$, $f_K: \rho \to K$, $\mathrm{att}_K = \mathrm{User}(a)$, $U{<}K$.
4. $K$'s Auth Provider presents $q$ to $a$ through $a$'s sessions in $\Omega$.
5. $a$ submits $(a, \mathit{req}_1, K, \mathrm{Resolve}(K, k, (\mathrm{Ok}, \mathit{ans})))$: authenticated ($a \in \mathrm{Sessions}$, $p_K = \mathrm{Auth}$, $\mathrm{att}_K = \mathrm{User}(a)$); legal ($k^- \in P(K)$, $\mathit{ans} \models \mathrm{out}(\mathrm{Ask})$) → `Join`: $Q(U)(k^+) = [\mathrm{End}(\mathrm{Ok}, \mathit{ans})]$; `Collect`: $K$ terminated, $f_K$ closed `Ok`.

No routing table, no reverse pipe, no elevation: the user's answer is the settlement of an ordinary obligation held by an ordinary execution.

## T11 — Multiple concurrent User Effects
$U$ asks twice ($k_1: U \to K_1$, $k_2: U \to K_2$) and agent $U'$ (also $\mathrm{User}(a)$) asks once ($k_3: U' \to K_3$). All three are alive at once, each attributed $\mathrm{User}(a)$.
- $a$ answers $K_2$ first: `End` in $Q(U)(k_2^+)$ only. $K_1, K_3$ unaffected.
- Actor $b \ne a$ submits a response for $K_1$ → **refused** (unauthenticated: $\mathrm{att}_{K_1} \ne \mathrm{User}(b)$).
- $a$ submits a second response for $K_2$ with a new request id → **refused `forbidden`** ($K_2$ is dead); with the same request id → **replay** of the recorded reply, no re-execution.

## T12 — Refused attribution and refused external responses
1. Agent $U$ commits `CreateRoot(U, …, att = User(b))` → **refused `forbidden`**: only an authorized Auth-bound execution may establish a user attribution, and only for an actor with a session.
2. $a$ sends a request addressed to agent $U$ (attributed $\mathrm{User}(a)$) → **refused unauthenticated**: $p_U \ne \mathrm{Auth}$.
3. $a$ answers $K_1$ with a value not satisfying $\mathrm{out}(\mathrm{Ask})$ → **refused `invalid`**; nothing changes; $a$ may answer again.
4. `RevokeSession(a)`; $a$'s next answer to $K_1$ → refused unauthenticated. $K_1$ stays alive (revoking a session ends no execution) until $U$ withdraws $k_1$ or it is killed.

## T13 — Queued items across Transfer and Join
$c: A \to B$; $Q(B)(c^-) = [\mathrm{Arrive}, \mathrm{Data}(v_1)]$.
1. $B$'s Handler consumes `Arrive` only, then `Forward(B, c, −, Existing(D), b', none)`: $c: A \to D$. $Q(B)(c^-) = [\mathrm{Data}(v_1)]$ **stays at $B$** (its responsibility).
2. $A$: `Send(A, c, +, v_2)` → $Q(D)(c^-) = [\mathrm{Arrive}(B, b'), \mathrm{Data}(v_2)]$. ($v_1$ before, $v_2$ after the transfer.)
3. $D$: `Send(D, c, −, w)` then `Resolve(D, c, r)` → $Q(A)(c^+) = [\mathrm{Data}(w), \mathrm{End}(r)]$: the `End` cannot overtake $w$.
4. $c$ is annihilated; $Q(A)(c^+)$ and $Q(B)(c^-)$ persist until processed. $B$ may still process $\mathrm{Data}(v_1)$ — it confers nothing ($B$ cannot send through $c$). If $B$ is collected first, $v_1$ is discarded (`D-3`).

## T14 — Normal completion and root-connectivity consequences
1. **Completion.** $B$ ($c: A \to B$, $f_B$) commits `Resolve(B, c, (Ok, w))`: `Join` → `End` at $A$; `Collect`: $P(B) = \{f_B^-\} = P_\rho(B)$ → `Release(B)`: $f_B$ joined with $(\mathrm{Ok}, \mathrm{none})$, $Q(\rho)(f_B^+) = [\mathrm{End}(\mathrm{Ok}, \mathrm{none})]$ for the Bootstrap; $B$ dead; pair $A{<}B$ removed.
2. **Daemons.** An execution that only waits for root signals holds only $f_y$ → terminated at the end of the operation that left it so. Long-running work must hold a non-root endpoint.
3. **Bootstrap counterexample (literal rule, `D-1`).** In S, without option (a), $P(A) = \{c_A^-, f_A^-\} = P_\rho(A)$ because $\mathrm{hold}^+(c_A) = \rho$ → `Collect` releases $A$ at the end of `CreateRoot`: `End(Ok)` for both pipes at $\rho$; no system execution survives bootstrap, so nothing can ever act.

## T15 — Kill, cancellation and scope revocation
From T4.1: $c: A \to D$, $d: B \to D$, $f_B$, $f_D$.
1. **Withdraw.** $A$ commits `Withdraw(A, c)`: forced `Transfer(c, −, A, none, some(Cancelled))` → `Join` at $A$: $Q(A)(c^+) \mathrel{+\!+}= [\mathrm{End}(\mathrm{Cancelled})]$. $D$ still holds $d^-$ → live.
2. **Kill.** $\rho$ (or a `kill` grantee) commits `Kill(·, Existing(B))`: forced cancel of every $e^- \in P(B)$ — here $f_B$: joined at $\rho$, `End(Cancelled)` at $\rho$. `Collect`: $P_\rho(B) = \varnothing$ → `Release(B)`: $d^+$ is joined at $B$ with `Cancelled` (moving $d^-$ off $D$); then $P(D) = \{f_D^-\}$ → $D$ terminated → `Release(D)`: $f_D$ closed with $(\mathrm{Ok}, \mathrm{none})$.
   Note: $D$ was not killed, it lost all its work, so its root pipe reports `Ok` (termination), not `Cancelled`.
3. **Scope revocation.** `RevokeScope(x, s)` behaves as step 2 for every live execution of scope $s$, in one operation; the cascade includes executions outside $s$ whose last work was for them.
4. **External work.** If $\mathrm{Delivery}(d) = \mathrm{Dispatched}$, the forced cancellation is not blocked: the entry is removed and $B$'s side gets `Cancelled`; what the worker still does happens in $\Omega$.

## T16 — Immediate Effects without recursive allocation

| Operation | Identities allocated | Executions born |
|---|---|---|
| `Send`, `Resolve`, `Withdraw`, `Kill`, `RevokeScope`, `Forward(Existing)`, `EngineDefault`, `Authenticate` | 0 | 0 |
| `Call` | 1 | 0 |
| `InvokeBinding` failure | 1 (joined in the same operation) | 0 |
| `CreateRoot`, `InvokeBinding`, `Forward(Fresh)` | 2 ($c$, $\mathrm{rc}(y)$) | 1 |

A root connection is an ordinary pipe whose performer is the new execution; $\rho$ needs none, so allocation never recurses. Example: $A$ commits `[Send(A, c, +, v), Withdraw(A, g)]` — $N(A)$ unchanged.

## T17 — Delayed result handling
1. $c: A \to B$; $B$ resolves; $Q(A)(c^+) = [\mathrm{End}(r)]$; $c$ annihilated. $A$ still holds $c_A^-$ → live.
2. $A$'s Transition sees $r$ but returns `None` (Rest) while it waits for $g$ too: nothing commits; $\mathrm{End}(r)$ stays.
3. $A$ commits `Withdraw(A, c)` → **accepted, nothing changes** (`S13`: the `End` is already pending).
4. When $g$'s `End` arrives, a Transition consumes both prefixes in one commit — consuming $r$ is processing its `End`; no `Consume` Effect exists.
5. If, instead, $A$ held nothing but $f_A$ and $c^+$, step 1 would terminate $A$ and discard $r$ (T8.2, `D-3`).

## T18 — Crash, uncertainty and replay
$D$ is an Effect-Provider execution; $\mathrm{Delivery}(d) = \mathrm{Dispatched}(D, w, ep)$.
1. Worker $w$ crashes; `RecoverCrash` marks $d$ uncertain (unchanged rule); $\mathcal{I}$, $\mathrm{Ord}$, $Q$, attributions are recovered as committed.
2. $D$ cannot `Forward` $d^-$ (`conflict`); no default handling or transfer fabricates a result.
3. A new worker submits `WorkerResult(d, r)` with a fresh fence → `Resolve` → `Join`. A resubmission with the same receipt → **replay** (reply only; no second `End`, no second dispatch).
4. Alternatively $B$ withdraws $d$ first: `Join` with `Cancelled`; a late worker result for $d$ is refused (`stale`/`forbidden`: $d$ is no longer held).

## T19 — Atomic refusal with allocation, extension and ownership change
$A$ commits $(c', [\mathrm{InvokeBinding}(A, \text{"w"}, …), \mathrm{Forward}(A, h, +, \mathrm{Existing}(D), b, \mathrm{none})])$ in the state of T6.
1. $\llbracket a_1 \rrbracket$ would allocate $(A, n), (A, n{+}1)$, birth $B_2$, extend $A{<}B_2$, deliver `Arrive`.
2. $\llbracket a_2 \rrbracket$ is undefined (`reversed`, T6).
3. **Whole commit refused:** $N(A)$, $\mathrm{Born}$, $\mathcal{I}$, $\mathrm{Ord}$, $Q$, $c_A$, `rev` exactly as before; the consumed items are not consumed; the reply is the refusal of stage 5.
4. **Termination inside a commit.** $B$ (holding only $c^-$ besides $f_B$) commits `[Forward(B, c, −, Existing(D), b, none), Call(B, Existing(D), v)]`: $\llbracket a_1 \rrbracket$ ends with `Collect`, which collects $B$; $\llbracket a_2 \rrbracket$ is undefined ($B$ not live) → whole commit refused, $B$ keeps $c^-$.

---

## Negative traces

### N1 — Access to unknown executions
$B$ commits `Call(B, Existing(Z), v)` for: $Z$ never born; $Z$ dead; $Z$ live with no $\mathrm{Conn}(B, Z)$. All three are **refused `forbidden`** with the same reason: the outcome does not reveal whether $Z$ exists. Same for `Forward(·, Existing(Z))` and `Kill(Z)` without authority. A value carrying `enc(Z)` or `enc(e)` confers nothing.

### N2 — Duplicate endpoints
1. $B$ commits `[Forward(B, c, −, Existing(D), b, none), Forward(B, c, −, Existing(E), b, none)]`: after $a_1$, $c^- \notin P(B)$ → $a_2$ undefined → whole commit refused. No state ever has two copies of $c^-$ ($\mathcal{I}$ is a function).
2. $D$ received `enc(c)` in data and commits `Send(D, c, +, v)` → **refused `forbidden`** ($c^+ \notin P(D)$).

### N3 — Invalid transfers
- moving a root connection: `Forward(B, f_B, −, …)` → `invalid`;
- moving a dispatched/uncertain obligation → `conflict`;
- moving an endpoint not held → `forbidden`;
- handover violating the contract (`out(D) ≰ out(B)`) → `invalid`;
- fresh handover whose `BuildEnv` fails → `invalid` (never a `Failed` interaction);
- reunion without outcome → `invalid` (T7.2).

### N4 — Cyclic management
$A{<}B{<}D$; $\rho$ holds $c_A^+$ and $\mathrm{Conn}(\rho, D)$. $\rho$ commits `Forward(ρ, c_A, +, Existing(D), b, none)`: tentative $(D, A)$, $A \prec D$ → `reversed` → **refused `invalid`**. Not even $\rho$ can create a management cycle; detection is one membership test.

### N5 — Stale submissions
1. $B$'s worker evaluates at $\mathrm{rev}(B) = 7$; then $d^+$ arrives at $B$ by a transfer (view change) → $\mathrm{rev}(B) = 8$; the submission with `snapRev = 7` → **refused `stale`**.
2. `Data` arriving in an existing partition does not advance `rev`: a `Transition(prefix)` submission at the old `rev` is accepted and consumes exactly its prefix; the new item stays.
3. `Handle(e, m)` where $m$ is no longer the head of $Q(B)(e^-)$ → `stale`. An old epoch → `stale` (fencing unchanged).
