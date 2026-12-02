# Semantic Differences from Baseline `c0bed1e`

Status: **CANDIDATE — PHASE D, revision 2**. Three categories are kept strictly apart. A row in A states a *candidate correspondence* that Phase R must prove; it is not claimed as proven. Nothing in A is claimed for any row of B or C.

---

## A. Representational simplifications (candidate correspondences)

| Baseline | Revision 2 | Candidate correspondence |
|---|---|---|
| $I = X \times \mathbb{N}$, $\mathrm{owner}(i)$ | $E = X \times \mathbb{N}$, $\mathrm{req}(e)$ | identity map; `owner` renamed because it never meant the current holder |
| `Phase = Open(l, obs)` | $e \in \mathrm{dom}(\mathcal{I})$ | open ↔ present in $\mathcal{I}$ with both endpoints placed (no `obs`: see B-6) |
| `Pending(r, obs)` / `Ready(r)` / `Finished` | $\mathrm{End}(r)$ queued at the requester side / processed | `Pending` ↔ `End` queued and unprocessed; `Finished` ↔ allocated, absent from $\mathcal{I}$, no queued item. `Ready` has no counterpart (B-5) |
| `MsgEv`, `ObsEv`, `CompEv` | `Arrive`, `Data`, `End` in the partition of the receiving endpoint | same payloads, the receiving endpoint is explicit; ordering differs (B-4) |
| `RealizeOpen`, `RealizeImmediateResult` (failed dynamic creation) | Birth (`Split`, `Split`, `Transfer`) / `Split` + `Transfer` → `Join` with `Failed` | same reply and same queued outcome; intermediate states differ and are not observable |
| `Settle(i, r)`, `Cancel(i)` | `Transfer` of $e^-$ to the $e^+$ holder → `Join` | same post-state under the rows above |
| `Delivery : I ⇀ DispatchState` | `Delivery : E ⇀ DispatchState` | same carrier; aligned with $P^-$ |
| execution order of births (creator before child) | $\mathrm{Ord} \ni$ creator ${<}$ child via `Extend` on `incomparable` | for creation-only histories $\prec$ is ancestry restricted to live pipes; diverges as soon as endpoints move (C-3) |

## B. Intentional semantic changes (observable)

| # | Change | Baseline | Revision 2 |
|---|---|---|---|
| B-1 | **Reaching existing executions** | `Call(Existing(y))` for any live $y$ with `call` grant or typed authorization | only with $\mathrm{Conn}(x, y)$ (holding an `EffectRef` whose `EventRef` is at $y$); `call` grant removed; unknown, dead and unconnected targets all refuse `forbidden` (`D-4`) |
| B-2 | **Management order** | no order constraint on pipes | every open pipe satisfies $\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-)$; `reversed` relationships refused `invalid`; incomparable ones extend the order |
| B-3 | **Existence and termination** | liveness by support from requesters; collection when unsupported | root connectivity; terminated iff only root connections are held; executions created by $\rho$'s own request terminate at birth under the literal rule (`D-1`); a terminated execution's unprocessed data is discarded (`D-3`) |
| B-4 | **Ordering of received data** | one queue per execution with the `ObsEv ≺ CompEv` selectability rule | one queue per execution, FIFO **per receiving endpoint**; no order between partitions |
| B-5 | **Result consumption** | `Reflect` (Pending → Ready) then the `Consume` Effect | processing the `End` item inside a commit is consumption; no `Consume` Effect, no `Ready` state |
| B-6 | **No stored observation** | `obs` kept on open/pending interactions and shown in `View` | observations are `Data` items only; the receiver keeps in its context what it needs |
| B-7 | **No admission** | an arrived request was `Queued` until admitted (`Held`) | registration is atomic with delivery; arrival changes the view and advances `rev` |
| B-8 | **Polarity decides the computation** | events handled by the Handler; Transition driven by the context | items on $e^+$ partitions (responses) → Transition; items on $e^-$ partitions (requests, control, root signals) → Handler; commit contracts per D1.3 §2 |
| B-9 | **Data across a move** | n/a | data received before a transfer stays with the former holder; nothing migrates or is re-delivered |
| B-10 | **No self-call** | `Call(x, Existing(x))` not excluded | refused `invalid` |
| B-11 | **Call contract read bidirectionally** | `in` = request body, `out` = result value | `in` also governs all data and root signals sent to the performer, `out` all data it sends back; definitions whose `in` admits no signal cannot be signalled |
| B-12 | **Sessions and external ingress** | sessions bound to an execution | $\mathrm{Sessions} \subseteq \mathrm{ActorId}$; external requests only to Auth-bound executions attributed to the actor |
| B-13 | **Kill cascade outcome** | killed subtree cancelled | executions that lose their last work through a kill terminate and report `Ok` on their root pipe (T15.2) |
| B-14 | **Forced cancellation of dispatched work** | as baseline `Cancel` | not blocked by `Delivery`; voluntary `Forward` of a dispatched obligation refused `conflict` |

## C. New expressive capabilities

| # | Capability | Enabled by |
|---|---|---|
| C-1 | data from requester to performer and back through one pipe; multi-turn exchanges without new identities | `Send` in both directions |
| C-2 | handing over the **request** side: delegating the wait for an answer | `Transfer` of $e^+$ |
| C-3 | handover between unrelated executions, with the management order extended atomically | `Extend` on `incomparable` |
| C-4 | tail calls and refresh (an execution hands its obligation to a fresh copy of itself and terminates) | fresh `Forward` + termination rule |
| C-5 | root signals to every live execution | root connection + `Send` by $\rho$ |
| C-6 | any number of concurrent user interactions per actor, without routing state | ordinary births of Auth-bound Definitions with inherited attribution |

## D. Guarantees that must not be claimed as preserved without Phase R work

- any guarantee quantifying over callable live targets or relying on the `call` grant (B-1);
- liveness, collection timing and the fate of unprocessed results (B-3, `D-1`, `D-3`);
- anything about `Ready`, `Consume`, `obs` or admission (B-5, B-6, B-7);
- global event order within one execution's queue (B-4);
- baseline traces that call siblings or ancestors by identity, or rely on a Forward to an arbitrary live execution.
