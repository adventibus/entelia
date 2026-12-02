# Semantic Differences from Baseline `c0bed1e`

Status: **CANDIDATE — PHASE D**. Three categories are kept strictly apart. Nothing in the first category is claimed for anything in the second or third. Phase R reconciles guarantees row by row; this is the input to it.

---

## A. Semantically equivalent (representation change only)

| Baseline | Revision | Correspondence (Phase R must prove) |
|---|---|---|
| $I = X \times \mathbb{N}$ interaction identity | $E = X \times \mathbb{N}$ Effect identity | identity map; every baseline accepted Effect also allocated $(x, N(x))$ |
| `Phase = Open(l, obs) \| Pending(r, obs) \| Ready(r) \| Finished` | `Link = Open(l⁺, l⁻) \| Settled(x, r)`; Finished = absent | `Open(l, ·)` ↔ `Open(Held(owner(i)), l)`; `Pending(r, ·)` ↔ `Settled(owner, r)` ∧ `Comp ∈ Q`; `Ready(r)` ↔ `Settled(owner, r)` ∧ `Comp ∉ Q`; `Finished` ↔ allocated ∧ absent |
| `MsgEv(n, s, b)` with `refOf` | `Arrive(n, s, e, −, b)` | the event names its endpoint; `refOf` becomes "this arrival's endpoint is still queued here" |
| `ObsEv(n, s, i, b)` | upstream `Data(n, s, e, v)` | identical routing to the owner; same causal rule |
| `CompEv(s, i)` | `Comp(e)` | sender field was derivable |
| `ObsEv ≺ CompEv` selectability rule | per-relation FIFO | the baseline rule is the restriction of per-relation FIFO to the owner's queue |
| `RealizeOpen`, `RealizeImmediateResult`, `RealizeImmediateElided` | `Split` keep / `Split` at issuer with result / `Split` at issuer without result | case analysis of one transformation |
| `Settle(i, r)`, `Cancel(i)` | `Transfer` of $e^-$ to the $e^+$ side → `Join` | same post-state under the correspondence above |
| `Admit` (Queued → Held) | in-place `Transfer` on processing `Arrive` | same |
| `Kill`, `RevokeScope`, `Collect`, `EngineDefault`, `ProviderCommit`, `S17d` | same, over the algebra | same observable outcomes |
| Reachability $x \to y$ via $R(y)$ | support edge `at(e⁺) → at(e⁻)` | identical while $e^+$ stays at its issuer |
| `Delivery : I ⇀ DispatchState` | `Delivery : E ⇀ DispatchState` | same carrier |

## B. Intentional semantic changes (observable)

| # | Change | Baseline behaviour | New behaviour | Reason |
|---|---|---|---|---|
| C-1 | **Execution order on pipes** | any live target could be called if authorized; a target could even be the caller's ancestor | a pipe may exist only if $\mathrm{loc}(e^+) \prec \mathrm{loc}(e^-)$; reversed/incomparable Split or handover is refused `invalid` | acyclicity becomes a structural law; mutual open calls (callbacks) are excluded and replaced by data on the existing pipe |
| C-2 | **No stored observation** | `Open(l, obs)` / `Pending(r, obs)` kept the latest observation; `View` exposed it | observations are only `Data` events; the requester records what it needs in its context | fewer state components; observations were already delivered as events (open decision `O-2` lets the designer keep it) |
| C-3 | **No ordinary self-call** | `Call(x, Existing(x))` was not excluded by D2 | refused (`y ≠ x`); a Split at the issuer is by definition an immediate Engine completion | Effects are requests external to the issuer |
| C-4 | **Drain before voluntary move/settle** | `Forward`/`Resolve` regardless of unprocessed events of that interaction | refused `conflict` while events of $e$ delivered to the mover are unprocessed | no data silently stranded by the performer; only the requester can send downstream, so no third party can block (`O-3`) |
| C-5 | **Forward never settles** | n/a (forward to owner was not distinguished) | a handover that would reunite the endpoints is refused | settlement must carry an explicit answer (`O-4`) |
| C-6 | **Call contract gains `up`/`down`** | observations unchecked; no downstream data | `up` defaults to `Any`, `down` to `Never` | typing of bidirectional data; defaults keep every old definition's meaning |
| C-7 | **`rev` covers $P_{\mathrm{out}}$ and handed-over endpoints** | `View` = context, `P_in`, `E_live`, `E_ready` | adds $P_{\mathrm{out}}$ | a request can now move between executions |

## C. New expressive capabilities

| # | Capability | Enabled by |
|---|---|---|
| N-1 | downstream data from requester to performer through the same relation (streaming input, cooperative signals to a callee, mid-task instructions) | `Send` by the $e^+$ holder |
| N-2 | multi-turn conversations over one relation without new identities per turn | bidirectional `Send` + endpoint persistence |
| N-3 | handover of the **request** side ($e^+$): an execution can delegate waiting for an answer, and the result is delivered to and consumable by the new holder | `Transfer` of $e^+$ |
| N-4 | elevation: a deep performer reaches an upper execution (e.g. a User) through existing pipes without reverse pipes | composition of `Send` (D2 §2.10) |

## D. Guarantees that must not be claimed as preserved without Phase R work

- Any guarantee quantifying over "every live target may be called" (affected by C-1).
- Any guarantee or trace mentioning stored observations (`obs` in `View`, `Forward` preserving `obs`): affected by C-2 (`TR-2` expectation must be restated over `Data` events).
- `TR-7`, `TR-15`, `TR-17` step 2: admissible only under an instantiation of $\prec$ that orders those executions (see `O-1`).
- Termination behaviour where a performer's pipe has its $e^+$ handed over (new: the supporting execution changes).
