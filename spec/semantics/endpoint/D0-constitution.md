# Entelia Semantic Constitution (D0) — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 4**  
Supersedes on approval: [`../D1.0-constitution.md`](../D1.0-constitution.md).

> **Creation is the Root's authority, a relationship is a placement of owned refs, communication is the exercise of ownership, and termination is giving the refs back.**

---

## 1. World

$\mathcal{U} = \Sigma \times \Omega$. The logical system $\Sigma$ changes only by atomic Engine commits; the external world $\Omega$ is unmanaged. Physical failure is never logical termination. *(Unchanged.)*

## 2. Core state

$$\boxed{\Sigma_{\mathrm{execution}} = (X, P, Q, C, A)}$$

| Symbol | Meaning |
|---|---|
| $X$ | live executors — every logical participant (agents, effect performers, authentication, user interaction) and the root $\rho$ |
| $P$ | ref ownership: which executor owns each ref $e^+$ (`EffectRef`) and $e^-$ (`EventRef`) of each Effect identity $e$ |
| $Q$ | received events: $Q_x : \mathrm{Ref} \rightharpoonup \mathrm{Event}^*$, per ref, independent of current ownership |
| $C$ | contexts (including each executor's control state) |
| $A$ | authorizations |

Pipes, the management order, the state of an Effect and liveness are **derived** from these, never stored. Registry, allocation history and runtime state are kept separately (D1.4–D1.6). A **pipe is not an object**: it is the placement of the two refs of one identity at two different executors. There are no specialized executor types.

## 3. The root's authority

Only $\rho$ — the logical authority of the Engine — creates executors and issues ref pairs:
$$\mathrm{Create}_\rho() \to x, \qquad \mathrm{Issue}_\rho() \to e^+_\rho + e^-_\rho .$$
Ordinary executors request; they never create executors or refs. **A fresh pair is issued only in the creation of a fresh executor:**
$$\boxed{\text{fresh pair allocation} \implies \text{fresh executor creation}}$$
Creating an executor forms its root connection and its connection to the requester (one pipe when the requester is $\rho$). New adjacencies between existing executors arise only by moving existing refs; there is no call that issues a pair to an existing executor.

## 4. The resource algebra

| Primitive | Form | Pairs |
|---|---|---|
| `Create` | $\to x$ (owning nothing) | — |
| `Issue` | $0 \to e^+_\rho + e^-_\rho$ (only inside a creation) | +1 |
| `Transfer` | $e^\sigma_x \to e^\sigma_y$ (lawful change of ownership) | 0 |
| `Send` | $e^\sigma_x \xrightarrow{v} e^{\bar\sigma}_y$ (event to the complementary ref) | 0 |
| `Join` | $e^+_x + e^-_x \to \varnothing$ (reduction) | −1 |
| `Collect` | $x \to \dagger$ when $x \ne \rho$ owns nothing (reduction) | 0 |

Per operation: creating a fresh executor +2 pairs (+1 when the requester is $\rho$); `Send` 0; `Transfer` 0, or −1 when it returns a ref to its complement; the Handler 0.

**Join removes refs, never data:** $P' = P \setminus \{e^+, e^-\}$, $Q' = Q$. Events already delivered stay in the receiver's queue and are processed as usual. Ref lifetime and data lifetime are separate.

## 5. Commit and normal form

Like reduction in a functional language:
$$\Sigma \xrightarrow{\mathrm{Commit}(a)} \mathrm{NF}(\llbracket a \rrbracket(\Sigma))$$
$\llbracket a \rrbracket$ applies primitives in the operation's defined order; $\mathrm{NF}$ performs the reductions `Join` (of every co-located pair) and `Collect` (of every non-root executor owning nothing). That no reducible pair exists — like acyclicity, uniqueness and root connectivity — is a property of **committed** states, not of intermediate ones; intermediate states are constrained only by each primitive's precondition: $(e^+_\rho, e^-_\rho) \to (e^+_\rho, e^-_B) \to (e^+_A, e^-_B)$ is internal and violates nothing. No `Issued`/`Initialized` state is needed; operations are composed so that a freshly issued pair is placed before normalization. A commit is accepted wholly or refused wholly; there is no public working state or transaction life cycle.

## 6. Transfer carries the semantics of relationships

$$\frac{\mathrm{Owns}_\Sigma(x, e^\sigma) \qquad \Sigma \vdash e^\sigma : x \mapsto y}{\Sigma \xrightarrow{\mathrm{Transfer}(e^\sigma, x, y)} \Sigma'}$$
The judgement $\Sigma \vdash_p \mathrm{Transfer}(e^\sigma, x, y)$ is the Provider runtime's verdict — the new owner's authorization admits holding the ref, the counterpart's Provider accepts the new partner — and must be valid for the commit. A handover goes along an existing pipe, in either direction. Acyclicity and pair uniqueness are conditions on the committed result, not on each step. Refs owned by $\rho$ move only in the initial placement of the creation that issued them, or by forced return; so a committed root connection's `EffectRef` never moves. The same law governs initial placement and handover.

## 7. Structural laws of committed states

- **Conservation:** $\#e^+ = \#e^- \in \{0, 1\}$.
- **Linearity:** $\mathrm{loc} : \mathrm{Ref} \rightharpoonup X$.
- **Normal form:** no co-located pair; no non-root executor owning nothing.
- **Management order:** with $x \mathrel{R} y :\iff \exists e.\ \mathrm{loc}(e^+) = x \land \mathrm{loc}(e^-) = y$, the order is $\prec\; := R^+$, derived from current ownership; $R$ is acyclic, so $\prec$ is a strict partial order, and $\rho$ is least because every live executor is root-connected.
- **Pair uniqueness:** $\forall x \ne y.\ |\{e \mid \mathrm{loc}(e^+) = x \land \mathrm{loc}(e^-) = y\}| \le 1$.
- **Root connectivity:** every live non-root executor owns the `EventRef` of a pipe whose `EffectRef` is owned by $\rho$.

## 8. Communication and computation

Both refs communicate identically. Whatever the polarity, the sender's **Transition** sends and the receiver's **Handler** receives. Requests, responses and signals are payload distinctions; there is no separate signal channel.

- **Handler** — a pure internal function $\mathrm{Handler}_s : \mathrm{View} \times \mathrm{Ref} \times \mathrm{Event} \to \mathrm{Context}$ (the ref the event was received through), runnable at any time: it updates the context and may designate handler work $s_h$, after which Transitions return to the original control state $s$ — return is a structural safety contract, its occurrence a liveness matter. It performs no external action.
- **Transition** — $\mathrm{Transition}_s : \mathrm{View} \to \mathrm{Option}(\mathrm{Proposal})$: the only computation that asks the Engine for external operations (creation, `Send`, `Transfer`).

Data delivered before a transfer stays with the former owner: in $\mathrm{Send}(v_1); \mathrm{Transfer}; \mathrm{Send}(v_2)$ the new owner receives only $v_2$. No migration, no drain; received data never confers a ref.

## 9. Existence and termination

$$x \ne \rho \land P_x = \varnothing \implies \mathrm{Collect}(x)$$
An executor can live on its root connection alone; it ends by giving back every ref, the root `EventRef` included ($f^+_\rho + f^-_x \to f^+_\rho + f^-_\rho \to \varnothing$). An executor whose initial placement fails never keeps a root connection: the creation is aborted by the `Kill` reduction (D2 Part 2) and the executor is collected by the same law. Executors that never give their refs back are ended only by forced return (`Kill`); which executors to end is policy of the Bootstrap or a Provider, not of the core semantics.

## 10. Authorization

Every executor has an authorization (issuer, attribution, rights). Its requester (provenance), its creator ($\rho$) and the issuer of its authorization are three different things; derivation keeps issuer and attribution and narrows rights. Its interpretation and verification are a **Provider runtime feature**; common semantics requires only
$$\mathrm{Authorize}_p(A_x, R) \in \mathbb{B}.$$

| Layer | Responsibility |
|---|---|
| Provider | issuing, interpreting and verifying authorizations |
| Runtime | trust boundary for authentication and authorization checks |
| Engine | state transformation according to valid verification results |
| Executor | requests according to its own authorization |

For transfers the judgement is $\Sigma \vdash_p \mathrm{Transfer}(e^\sigma, x, y)$. A verdict must hold at commit time; a Provider's approval never changes Engine state by itself. Whether a ref may move between executors of different attributions is decided by the Provider's authorization contract. A User Effect is an ordinary Effect of the Auth Provider; the new executor's authorization determines which actual user it interacts with. No elevation, reverse pipe or root relay.

## 11. Fundamental laws

1. **Root authority** — executors and pairs come only from $\rho$, pairs only with fresh executors; identities are fresh and never reused; provenance is immutable.
2. **Conservation and linearity** — refs exist in pairs, are owned once, move only by `Transfer`, disappear only by `Join`.
3. **Lawful relationships** — committed pipes are acyclic and unique per ordered pair of executors; every move satisfied the transfer judgement.
4. **Existence** — every live non-root executor owns a ref and is root-connected; an executor owning nothing is collected; the dead never return.
5. **Data preservation** — annihilating refs never removes delivered data; data stays with whoever owned the ref when it arrived.
6. **Authority confinement** — no operation without a valid authorization verdict; derivation narrows rights and preserves attribution; transfer never amplifies authority.
7. **Atomic commits in normal form** — a commit is accepted wholly or not at all and yields a normal form satisfying every law.
8. **Environment integrity**, 9. **Referential integrity**, 10. **Execution isolation**, 11. **Recovery and replay integrity**, 12. **Conditional progress** — unchanged in meaning (isolation: pipes are the only cross-executor data path).

## 12. Abstractions removed

| Former abstraction | Replaced by |
|---|---|
| `Open` / `Pending` / `Ready` / `Finished` | presence of refs and of queued events |
| `Queued` / `Held` | atomic registration of ownership |
| `Reflect`, `Consume`, separate result space | events already in the receiver's queue |
| `CallExisting` | `Send` on the existing pipe |
| separate signal delivery | ordinary events on the root connection |
| user elevation | Auth Provider and authorization |
| queue migration, drain conditions | the owner at delivery time is responsible |
| fixed execution rank, stored order | $\prec = R^+$ over current pipes |
| Handler effect batches | the Transition |
| transaction state machine | commit normal form |
