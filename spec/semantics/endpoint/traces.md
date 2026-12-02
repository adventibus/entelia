# Representative Complete State Traces — Endpoint Revision

Status: **CANDIDATE — PHASE D**. Each trace follows only from [`D1.2-execution.md`](D1.2-execution.md) and [`D2-operations.md`](D2-operations.md).

Notation: a pipe is written $e: a \to b$ for $\mathcal{I}(e) = \mathrm{Open}(\mathrm{Held}(a), \mathrm{Held}(b))$, and $a \to b{?}m$ when the $e^-$ side is $\mathrm{Queued}(b, m)$ (likewise $a{?}m \to b$ for a queued $e^+$). $\mathrm{S}(e)@x{:}r$ is $\mathrm{Settled}(x, r)$. Queues list events in order. Order facts other than "creator ≺ child" are stated as assumptions (the instantiation of $\prec$ is open decision `O-1`).

---

### T1 — Ordinary call: admission, execution, response, termination
Executions $\rho$, $u = [0]$ (User, created by $\rho$), $a = [0, 0]$ (Agent created by $u$ via `CreateRoot`): $e_a: u \to a$, $\rho \prec u \prec a$.
1. $a$ commits `InvokeBinding(a, "tool", v)` → $e = (a, 0)$, birth $t = [0,0,0]$: $e: a \to t{?}1$, $Q(t) = [\mathrm{Arrive}(1, a, e, -, v)]$, reply `enc(e)`.
2. $t$ processes `Arrive(1)` (admission): $e: a \to t$. $\mathrm{rev}(t)$ advances.
3. $t$ commits `Resolve(t, e, (Ok, w))`: elide $j = (t, 0)$; $e^-$ moved to $a$ → equal → Join: $\mathrm{S}(e)@a{:}(\mathrm{Ok}, w)$, $Q(a) = [\ldots, \mathrm{Comp}(e)]$. `Collect`: $t$ has no support → $t \in \mathrm{Dead}$; $Q(t), \mathcal{K}(t)$ removed.
4. $a$ handles `Comp(e)` (now Ready) and in the same commit `Consume(a, e)` → $e$ finished; reply carries $(\mathrm{Ok}, w)$.
- **Final:** $t$ dead, $e$ finished, $e_a: u \to a$ unchanged.

### T2 — Bidirectional communication through one relation
From T1 step 2 ($e: a \to t$, $t$'s contract has `up = Str`, `down = Str`).
1. $t$: `Send(t, e, "progress 50%")` → `Data(5, t, e, …)` appended to $Q(a)$ (upstream; former `Emit`).
2. $a$: `Send(a, e, "use fast mode")` → `Data(6, a, e, …)` appended to $Q(t)$ (downstream; new).
3. $t$ processes `Data(6)`, then `Resolve` (drained) → Join as in T1.
- **Observed:** one relation $e$ carried data both ways; the dependency $a \to t$ never changed; no reverse pipe was created.

### T3 — Multiple messages without endpoint consumption
From $e: a \to t$: $t$ sends `Data(7)`, `Data(8)`, `Data(9)`; $a$ processes them in that order (per-relation FIFO: only the earliest event of $e$ is selectable). After each, $\mathcal{I}(e) = \mathrm{Open}(\mathrm{Held}(a), \mathrm{Held}(t))$ — sending and processing never consumed an endpoint. If $t$ then resolves, `Comp(e)` is behind `Data(9)` and cannot overtake it.

### T4 — Immediate Engine-realized Effects
$a$ commits `[Send(a, e, v), Consume(a, e')]` where $(e', r) \in E_{\mathrm{ready}}(a)$:
1. `Send`: $j_1 = (a, n)$ allocated by Split at $a$ → equal positions → Join with no answer → finished; one `Data` delivered.
2. `Consume`: $j_2 = (a, n+1)$ likewise finished; $e'$ finished; reply carries $r$.
3. `InvokeBinding` whose `BuildEnv` fails: $e'' = (a, n+2)$ Split at $a$ with answer $(\mathrm{Failed}, \mathrm{some}(\mathit{err}))$ → $\mathrm{S}(e'')@a$, `Comp(e'')` in $Q(a)$; no child born; reply `enc(e'')`.
- Every accepted Effect got a fresh identity; none created a pipe, an Engine execution or a recursive Effect.

### T5 — Existing handover of the obligation (assume $u \prec y$; $(a, y, \mathrm{call}) \in G$)
$e_a: u \to a$, $a$ drained, $e_a \notin \mathrm{dom}(\mathrm{Delivery})$, contracts compatible (D1.5 Δ3).
1. $a$: `Forward(a, e_a, −, Existing(y), b')` → elide $j$; $e_a: u \to y{?}m$, `Arrive(m, a, e_a, −, b')` in $Q(y)$; identity $e_a$ and issuer $u$ unchanged.
2. `Collect`: if $a$ had no other support, $a$ dies (tail call); $y$ is supported by $u$.
- **Refused variant:** if $y \prec u$ or they are incomparable, Normalize classifies the tentative pipe as reversed/incomparable → `Refused(invalid)`, nothing changes.

### T6 — Fresh handover and context/definition refresh
$e_a: u \to a$; $a$ holds a frozen binding `"next" → agent:v2` (a newer published definition).
1. $a$: `Forward(a, e_a, −, Fresh("next", c_{ov}, …), b')` → elide $j = (a, n)$; birth $y = \mathrm{child}(j) = [0,0,n]$ with $\mathcal{K}(y)$ from `agent:v2` and a fresh context initialized from $c_{ov}$/$b'$; $e_a: u \to y{?}m$.
2. Order: $u \prec a \prec y$ (creator ≺ child, transitivity) — always keeps.
3. `Collect`: $a$ dies; $y$ continues the same request $e_a$ under the new definition and fresh context.
- **Provenance:** $\mathrm{creation}(y) = j$ (issued by $a$), while the transferred obligation remains $e_a$ (issued by $u$).

### T7 — Owner-initiated cancellation
$e: a \to t{?}3$ (not yet admitted), plus `Data(4, a, e, …)` behind it in $Q(t)$.
1. $a$: `Withdraw(a, e)` → elide $j$; forced return of $e^-$ to $a$ → Join: $\mathrm{S}(e)@a{:}(\mathrm{Cancelled}, \mathrm{none})$, `Comp(e)` in $Q(a)$.
2. `Arrive(3)` and `Data(4)` stay in $Q(t)$ as data-only (`KeepMsg`); `Collect` kills $t$ if $e$ was its only support (then its queue goes too).
- **Pending variant:** if $e$ was already `Settled(a, r)` with `Comp(e)` queued, `Withdraw` only elides $j$; $r$ is untouched.

### T8 — Target termination and collection (`Kill`)
$e_1: a \to t$, $e_2: b \to t$ (assume $b \prec t$), $f: t \to s$ (performer $s$ supported only by $t$).
1. $a$ (with kill authority over $t$): `Kill(a, Existing(t))` → elide $j$; in $\le_E$ order forced returns: $\mathrm{S}(e_1)@a$, $\mathrm{S}(e_2)@b$, both `(Cancelled, none)`, `Comp` to $a$ and $b$.
2. `Collect`: $t$ unsupported → dead; $f$'s $e^+$ was at $t$ → $f$ annihilated (ghost `Cancelled`); $s$ unsupported → dead.
- **Final:** no endpoint at $t$ or $s$; their queues, contexts, environments, epochs and revisions removed; dead identities permanent.

### T9 — Deferred completion handling
$\mathrm{S}(e)@a{:}r$ with `Comp(e)` in $Q(a)$ (Pending).
1. $a$'s Controller offers `Comp(e)`; `Handler` returns `None` (Defer) → nothing committed, `Comp(e)` remains, $e$ remains Pending.
2. Later events of other Effects are processed meanwhile (per-relation FIFO only blocks events of $e$).
3. Eventually `Handler` returns `Some`; `ProviderCommit(Event(Comp(e)))` processes it once → Ready.

### T10 — Delayed result consumption
After T9 step 3, $(e, r) \in E_{\mathrm{ready}}(a)$. $a$ performs many unrelated commits; $\mathrm{S}(e)@a$ stays (retaining any `Ref(O)` in $r$). Much later `Consume(a, e)` → finished. If $a$ dies first, `Collect` discards the result with $a$.

### T11 — Refused transaction with unchanged domain state
$a$ commits `[Send(a, e, v), Forward(a, e', −, Existing(y), b)]` where $y \prec \mathrm{at}^+(e')$.
1. Boundary 1 (tentative): $j_1$ allocated, `Data` enqueued.
2. Boundary 2: Normalize finds the tentative pipe reversed → the **whole** transaction is refused `invalid`.
- **Final:** $\Sigma_{\mathrm{dom}}$ identical to before ($N(a)$, `evN`, queues unchanged — $j_1$ and the `Data` never existed); a keyed request records `(content, Refused(invalid))`.

### T12 — Worker crash, recovery and replay
Effect execution $t$ holds $e \in P_{\mathrm{in}}(t)$ with $\mathrm{Assign}(t) = (w, 0)$, `NonRepeatable`.
1. `BeginExternalDispatch(w, t, 0, e)` → `Delivery(e) = Dispatched(t, w, 0)`.
2. Engine crash; `RecoverCrash`: `Workers = Assign = ∅`, `Delivery(e) = Uncertain`; every pipe, queue and result survives.
3. A replayed keyed request with identical content returns its cached reply without re-execution and without authorizing a second dispatch (`TF-22`).
4. `AssignWorker(t, w', recovery)` (`R(t) ≠ ∅`) → $ep = 1$; the recovery computation verifies the outcome and commits `Resolve(t, e, r)` → Join at $\mathrm{at}^+(e)$; `Delivery(e)` removed; `Forward` of $e$ was impossible meanwhile (`conflict`).

### T13 — Elevation along existing pipes (derived pattern, D2 §2.10)
$e_1: U \to A$, $e_2: A \to B$ ($U \prec A \prec B$).
1. $B$: `Send(B, e_2, {target: U, corr: 7, body: "proceed?"})` → $Q(A)$.
2. $A$ relays: `Send(A, e_1, {target: U, corr: 7, body: "proceed?"})` → $Q(U)$.
3. $U$: `Send(U, e_1, {target: B, corr: 7, body: "yes"})` → $Q(A)$; $A$ relays `Send(A, e_2, …)` → $Q(B)$.
- No pipe was created or moved; the support graph and $\prec$ relations are unchanged; `corr` links the answer to the question.
