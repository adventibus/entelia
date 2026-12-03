# Representative Complete State Traces — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 4**. Every step follows from [`D1.2-execution.md`](D1.2-execution.md) Part II and [`D2-operations.md`](D2-operations.md); where an open decision changes the outcome, the trace shows each outcome.

**Notation.** $e: a \to c$ means $\mathrm{loc}(e^+) = a$, $\mathrm{loc}(e^-) = c$. $Q_x(e^\pm) = [\ldots]$ lists a queue. $f_y$ is $\mathrm{rc}(y)$. `NF` is shown only when it changes something. Every commit's result is checked against $\mathrm{Valid}$ (normal form, acyclic $R$, pair uniqueness, root connectivity).

---

## Setup S — bootstrap
Genesis: $X = \{\rho\}$, $N = \{\rho \mapsto 0\}$. $\rho$'s Bootstrap commits `Create(ρ, Main, v₀)`:
1. `Create(ρ, init)`: $A := [0]$, $N(\rho) = 1$.
2. `Issue(ρ)`: $f_A := (\rho, 1)$, both refs at $\rho$ (an intermediate state, allowed); `Transfer(f_A⁻, ρ, A)`: $f_A: \rho \to A$.
3. `Send(f_A⁺, v₀)` by $\rho$: $Q_A(f_A^-) = [\mathrm{Data}(1, \rho, v_0)]$.
4. `NF`: no redex. $A$ lives on its root connection alone; it is a long-running system agent.

## T1 — Fresh creation with root connectivity
$A$ commits `Step(c', [Create(A, "worker", b)])`; $N(A) = 0$.
1. `Create`: $B := [0, 0]$; `Issue`: $c := (A, 1)$ at $\rho$; `Transfer(c⁻, ρ, B)`: $c: \rho \to B$.
2. `Transfer(c⁺, ρ, A)`: $\Sigma \vdash_p \mathrm{Transfer}(c^+, \rho, A)$ holds ($A$ may hold it; $B$'s Provider accepts $A$). Moving $c^+$ off $\rho$ is the creation's initial placement — the transient $\rho$–$B$ pipe of step 1 is not a committed root connection. $c: A \to B$.
3. `Issue`: $f_B := (A, 2)$; `Transfer(f_B⁻, ρ, B)`: $f_B: \rho \to B$ (unique: $c^+$ already left $\rho$).
4. `Send(c⁺, b)` by $A$: $Q_B(c^-) = [\mathrm{Data}(2, A, b)]$.
5. `NF`: nothing. Reply `{exec: B, pipe: c}`. $R = \{\rho A, \rho B, AB\}$, so $\rho \prec A \prec B$. Pairs +2.

## T2 — Bidirectional communication
From T1.
1. $B$ commits `Handle(c⁻, 2, c_B')`: its Handler takes $b$ into its context and designates handler work: control state $\mathrm{handling}(s_h, s)$.
2. $B$'s Transition (from $s_h$) commits `Step(·, [Send(c⁻, "50%")])`: $Q_A(c^+) = [\mathrm{Data}(3, B, \text{"50\%"})]$.
3. $A$: `Handle(c⁺, 3, ·)`, then `Step(·, [Send(c⁺, "fast")])`: $Q_B(c^-) = [\mathrm{Data}(4, A, \text{"fast"})]$.
One pipe carried data both ways with the same rule; no reverse pipe; no ref moved.

## T3 — Root signal
$\rho$ commits `Step(·, [Send(f_B⁺, Pause)])` with $\mathrm{Pause} \models \mathrm{in}(B)$: $Q_B(f_B^-) = [\mathrm{Data}(5, \rho, \mathrm{Pause})]$.
- Declared → $B$'s Handler updates the context (e.g. designates a paused control state).
- Undeclared → `EngineDefault` removes it; nothing else.

## T4 — Transfer of either ref
From T1. $B$ creates $D$: $d: B \to D$, $f_D: \rho \to D$.
1. **`EventRef`.** $B$ commits `Transfer(B, c⁻, D)`: $\mathrm{Conn}(B, D)$ by $d$; no `Delivery`; $\Sigma \vdash_p \mathrm{Transfer}(c^-, B, D)$ ($D$ may hold it; $A$'s side accepts $D$, with $\mathrm{in}(B) \le \mathrm{in}(D)$, $\mathrm{out}(D) \le \mathrm{out}(B)$). Now $c: A \to D$; the committed result $R = \{\ldots, AD, BD\}$ is acyclic and unique. **$D$ now serves two requesters ($A$ through $c$, $B$ through $d$) without any new pair** — a shared service. Anything still in $Q_B(c^-)$ stays with $B$.
2. **`EffectRef`.** $A$ also created $E$ ($g: A \to E$). $A$ commits `Transfer(A, c⁺, E)`: $\mathrm{Conn}(A, E)$ by $g$; $R'$ gains $ED$, loses $AD$; acyclic, unique → $c: E \to D$.

## T5 — Transfer between incomparable executors
Before T4.2, $E$ and $D$ are incomparable ($E$ is not reachable from $D$ nor $D$ from $E$). After it, $E \mathrel{R} D$, so $E \prec D$ — derived, nothing stored. When $c$ is later returned and joined, the edge disappears and $E$, $D$ are incomparable again (the order keeps no memory).

## T6 — Cycles, uniqueness and the forest theorem
1. **What is checked.** Acyclicity and pair uniqueness are conditions on the committed result. Example of a refused result if it were reachable: $A \to B$, $B \to D$ and a move giving $D \mathrel{R} A$ would close $A \to B \to D \to A$ → commit refused `invalid`.
2. **Theorem (to prove in Phase E; D1.2 Part III).** The non-root pipe graph, taken undirected, stays a forest: creation adds a leaf; moving the ref of pipe $\{a, x\}$ from $x$ to $y$ along an existing edge $\{x, y\}$ (either direction, $\mathrm{Conn}$) replaces $\{a, x\}$ by $\{a, y\}$ inside the same tree; return and `Kill` only remove edges. The only result that violates acyclicity or uniqueness is a handover to $\rho$: $B$ (owning $c^-$, $c: A \to B$) commits `Transfer(B, c⁻, ρ)` → $A \mathrel{R} \rho$ against $\rho \mathrel{R} A$ → refused `invalid`.
3. **What it does not mean.** It does not bound an executor's requesters (T4.1: $D$ has two) and does not forbid shared services. It does mean that executors in **different** non-root trees — e.g. two executors created directly by $\rho$ — are never connected by current operations (`O-3`).

## T7 — Reunion and Join
State: $c: E \to D$.
1. **Completion.** $D$ commits `Step(·, [Send(c⁻, w), Return(c⁻)])`: $Q_E(c^+) \mathrel{+\!+}= [\mathrm{Data}(m, D, w)]$; $c^-$ moves to $E$ → redex → `NF`: `Join(c)`. $Q_E(c^+) = [\ldots, \mathrm{Data}(m, D, w)]$ **remains**; $E$'s view no longer contains $c^+$.
2. **Cancellation.** Instead, $E$ commits `Return(E, c⁺)`: $c^+$ moves to $D$ → `Join`. $D$'s view loses $c^-$; events in $Q_D(c^-)$ stay for its Handler.
3. After the join neither side can send through $c$ (no ref); queued events are data only.

## T8 — Creator termination after transfer
After T4.1: $P_B = \{d^+, f_B^-\}$. $B$ has nothing left to do for $A$.
1. $B$ commits `Step(·, [Return(d⁺), Return(f_B⁻)])`. After `Return(d⁺)` $B$ owns only $f_B^-$, so returning it is lawful (root rule). Returning $d^+$ cancels $B$'s own request to $D$: $D$ sees $d^-$ disappear and keeps working for $A$ through $c$.
2. `NF`: `Join(d)` at $D$, `Join(f_B)` at $\rho$, then `Collect(B)`. $R = \{\rho A, \rho D, AD, \ldots\}$: $A$'s relationship to $D$ (through $c$) is untouched.

## T9 — Fresh handover and refresh
$B$ owns $c^-$ ($A \to B$) and $f_B^-$; its context is large. One commit:
`Step(·, [Create(B, "self", v_compact), Transfer(B, c⁻, B'), Return(g⁺), Return(f_B⁻)])`
1. `Create`: $B' := \mathrm{child}$, $g: B \to B'$, $f_{B'}: \rho \to B'$, $Q_{B'}(g^-) = [\mathrm{Data}(v_{compact})]$.
2. `Transfer(c⁻, B, B')`: Conn by $g$; $A \to B'$ is new; acyclic, unique; contract checks.
3. `Return(g⁺)`: $g^+$ to $B'$ → redex; `Return(f_B⁻)`: last ref → redex.
4. `NF`: `Join(g)`, `Join(f_B)`, `Collect(B)`. The order of the two returns does not matter: root connectivity is judged on the result, where $B$ is gone. $B'$ keeps $Q_{B'}(g^-)$ with $v_{compact}$ and owns $c^-$, $f_{B'}^-$. $A$ notices nothing; data $A$ sent before step 2 stays in $Q_B(c^-)$ and is discarded with $B$ (choice A-9).

## T10 — User Effect via an Auth-Provider Definition
1. System Auth executor $S$ (created like $A$) verifies credentials in $\Omega$ and commits `Authenticate(S, a)`: $\mathrm{Sessions} = \{a\}$.
2. $S$ commits `Create(S, Session, …)` with attribution `User(a)` (allowed: Auth-bound, authorized, $a \in \mathrm{Sessions}$) → $U_0$; $U_0$ creates agent $U$, which inherits `User(a)` **and its issuer** ($S$'s authenticating authority); $U$'s requester is $U_0$, its creator $\rho$, its authorization issuer still $S$'s authority.
3. $U$ commits `Create(U, "ask", q)` targeting Auth Definition `Ask`: $k: U \to K$, $f_K: \rho \to K$, $K$ attributed `User(a)`.
4. $K$'s Handler takes $q$; its runtime presents $q$ to $a$ through $a$'s sessions.
5. $a$ submits $(a, \mathit{req}_1, K, [\mathrm{Send}(k^-, \mathit{ans}), \mathrm{Return}(k^-), \mathrm{Return}(f_K^-)])$: authenticated ($a \in \mathrm{Sessions}$, $K$ Auth-bound, `User(a)`); $\mathit{ans} \models \mathrm{out}(\mathrm{Ask})$ → `NF`: joins $k$ and $f_K$, collects $K$. $Q_U(k^+) = [\mathrm{Data}(\mathit{ans})]$ remains for $U$'s Handler.

## T11 — Multiple concurrent User Effects
$U$ asks twice ($k_1: U \to K_1$, $k_2: U \to K_2$ — distinct executors, so uniqueness holds) and $U'$ (also `User(a)`) asks once ($k_3$). $a$ answers $K_2$ first: only $Q_U(k_2^+)$ grows. Actor $b$ answering $K_1$ → refused (unauthenticated). A second answer to $K_2$ with a new request id → `forbidden` ($K_2$ is dead); with the same id → replay.

## T12 — Refused attribution and refused external requests
1. Agent $U$ commits `Create(U, …)` with attribution `User(b)` → `forbidden`.
2. $a$ addresses agent $U$ directly → unauthenticated ($U$ is not Auth-bound).
3. $a$ answers $K_1$ with a value violating `out(Ask)` → `invalid`; nothing changes.
4. After `RevokeSession(a)`, $a$'s answers are unauthenticated; $K_1$ stays alive until $U$ returns $k_1^+$ or $K_1$ is killed.

## T13 — Queued events across Transfer and Join
$c: A \to B$, $Q_B(c^-) = [\mathrm{Data}(b), \mathrm{Data}(v_1)]$.
1. $B$ handles $b$, then `Transfer(B, c⁻, D)`. $Q_B(c^-) = [\mathrm{Data}(v_1)]$ stays at $B$.
2. $A$: `Send(c⁺, v₂)` → $Q_D(c^-) = [\mathrm{Data}(v_2)]$.
3. $D$: `[Send(c⁻, w), Return(c⁻)]` → $Q_A(c^+) = [\mathrm{Data}(w)]$; `Join(c)`.
4. $Q_A(c^+)$ and $Q_B(c^-)$ outlive the pipe until handled. $B$ may still handle $v_1$; it confers nothing.

## T14 — Normal completion and root connectivity
1. $B$ ($c: A \to B$, $f_B$) completes: `[Send(c⁻, result), Return(c⁻), Return(f_B⁻)]` → `NF`: two joins, `Collect(B)`. $A$ keeps the result in $Q_A(c^+)$.
2. An executor that only waits for signals lives on $f$ alone; it is never collected implicitly.
3. Bootstrap (Setup S) needs no special rule: $A$ lives on its root connection.

## T15 — Kill, cancellation, scope revocation
State: $c: A \to D$, $d: B \to D$, $h: D \to F$, roots for all.
1. `Kill(ρ, D)`: forced returns of $c^-$ (to $A$), $d^-$ (to $B$), $h^+$ (to $F$), $f_D^-$ (to $\rho$) → four joins, `Collect(D)`. $A$, $B$ see their `EffectRef`s disappear (observed through the view; no event says why — see `O-4`); $F$ sees $h^-$ disappear.
2. **Orphan.** $F$ still owns $f_F^-$ and lives, idle, until it returns $f_F^-$ itself or is killed. The core provides `Kill`; whether to kill idle executors is Bootstrap or Provider policy.
3. `RevokeScope(x, s)`: as step 1 for every live executor of scope $s$, in one commit.
4. If $\mathrm{Delivery}(d) = \mathrm{Dispatched}$, the forced return is not blocked; the entry is removed.

## T16 — Operations without recursive allocation

| Commit | Allocated | Pairs |
|---|---|---|
| `Create` by $r \ne \rho$ | executor, 2 identities | +2 |
| `Create` by $\rho$ | executor, 1 identity | +1 |
| `Send`, `Transfer`, `Return`, `Kill`, `Handle`, `EngineDefault`, `Authenticate` | nothing | 0 or −k |

A root connection is an ordinary pair; $\rho$ needs none, so creation never recurses.

## T17 — Delayed handling of data after the pipe is gone
1. $c: A \to B$; $B$ completes (T14.1). $Q_A(c^+) = [\mathrm{Data}(\mathit{result})]$; $c^+ \notin P_A$.
2. $A$'s Transition sees $c^+$ gone from its view; the result is still queued.
3. $A$ handles it whenever its Handler is scheduled; nothing expires. A completion without final datum leaves only the view change; no event is created.

## T18 — Crash, uncertainty, replay
$D$ is an Effect-Provider executor with $\mathrm{Delivery}(d) = \mathrm{Dispatched}(D, w, ep)$.
1. $w$ crashes; `RecoverCrash` marks $d$ uncertain; $X$, $\mathrm{loc}$, $Q$, $C$, $A$ are as committed.
2. `Transfer(D, d⁻, ·)` → `conflict`. No transfer or default fabricates a result.
3. A new worker's `WorkerResult(d, v)` commits `[Send(d⁻, v), Return(d⁻)]`; a resubmission with the same receipt → replay.
4. If $B$ returned $d^+$ first, the late result is refused (`invalid`: $D$ no longer owns $d^-$).

## T19 — Atomic refusal
1. $A$ commits `Step(c', [Create(A, "w", b), Transfer(A, c⁺, Z)])` with no $\mathrm{Conn}(A, Z)$: the second operation is undefined → whole commit refused: $N(A)$, $X$, $\mathrm{loc}$, $Q$, $C_A$ and `rev` unchanged; no identity consumed.
2. **Locality.** $D$ commits `[Return(c⁻), Send(c⁻, v)]`: after the return $D$ no longer owns $c^-$, so `Send` is undefined → refused. No special rule about co-located pairs is involved.
3. **Root connectivity on the result.** $B$ owning $c^-$ and $f_B^-$ commits `[Return(f_B⁻)]` → the result has $B$ live without root connection → refused `invalid`. `[Return(f_B⁻), Return(c⁻)]` → accepted; $B$ is collected.
4. **Kill does not revive a pair.** $A$ ($e: A \to B$, kill authority over $B$, $\mathrm{Conn}(A, C)$) commits `[Kill(A, B), Transfer(A, e⁻, C)]`. The forced return moves $e^-$ to $A$ and `Kill` joins $e$ at once; $A$ does not own $e^-$ at the second operation → refused.
5. **Return, then Kill.** $A$ ($e: A \to B$, kill authority over $B$; $B$ also owns $f_B^-$) commits `[Return(e⁺), Kill(A, B)]`. After the return $B$ owns $e^+$, $e^-$ and $f_B^-$. `Kill` per identity: $e$ — both refs at $B$, nothing moved, `Join(e)`; $f_B$ — $f_B^-$ forced back to $\rho$, `Join(f_B)`. $B$ owns nothing; `NF` collects it. Accepted. (A per-ref `Kill` would have needed `Transfer(e^±, B, B)` and been undefined.)
6. **Creation failure.** Each placement can fail (D2 Part 2 table). Step 3 negative: $e^-$ forced back from $y$ to $\rho$, $e$ joined, $y$ collected. Step 4 negative: $e^-$ forced back from $y$ to $A$, $e$ joined — $A$ loses the $e^+$ it received in step 3 — and `NF` joins $f$ at $\rho$ and collects $y$. Whether this is an accepted commit with consumed identities or a refused commit is open (`O-2`).

---

## Negative traces

### N1 — Access to unknown executors
`Transfer(B, r, Z)` and `Kill(B, Z)` for $Z$ never born, dead, or live without $\mathrm{Conn}(B, Z)$ / kill authority: all `forbidden`, indistinguishable. A value carrying `enc(Z)` or `enc(e)` confers nothing. There is no call to an existing executor at all.

### N2 — Duplicate refs and pipes
1. `[Transfer(B, c⁻, D), Transfer(B, c⁻, E)]`: after the first, $B$ does not own $c^-$ → refused. $\mathrm{loc}$ is a function: no state holds a ref twice.
2. $D$ owning `enc(c)` in data commits `Send(c⁺, v)` → `invalid` (not owned).
3. A second pipe between the same executors cannot be issued (pairs come only with fresh executors) and, by the forest theorem (T6) cannot arise by transfer except toward $\rho$, which is refused.

### N3 — Invalid transfers
Moving a root `EventRef` to anyone but $\rho$ → `invalid`; leaving a live executor without root connection in the result → `invalid`; $\rho$ moving a root `EffectRef` → `invalid`; handing over a dispatched obligation → `conflict`; contract violation → `forbidden` (judgement); moving a ref not owned → `invalid`.

### N4 — Cyclic management
Unreachable except by a handover to $\rho$ (T6), which the committed acyclicity check refuses.

### N5 — Stale submissions
1. $B$ evaluates at $\mathrm{rev}(B) = 7$; a ref arrives at $B$ (view change) → $\mathrm{rev}(B) = 8$; the `Step` with `snapRev = 7` → `stale`.
2. An event arriving does not advance `rev`; a `Handle(r, m, ·)` naming a head that has since been handled → `stale`. Old epoch → `stale`.
