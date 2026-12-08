//! The Distributed Execution Machine, local side and realization (`distributed.md` D2–D5;
//! Lean `Distributed/LocalExecution.lean`, `Distributed/Realization.lean`), with the CEM allocation names
//! (`cem.md` K3.1).

use std::collections::BTreeMap;

use serde_json::Value;

use crate::em::{self, Ids, Label, Machine, Record, TStep};
use crate::values::{ChanName, Endpoint, Payload, Reference, Sign, View};

/// D3 / `LocalExecution.lean` `LocalStep`: local steps, on local names, naming no other executor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LStep {
    Comp { d: Payload },
    Write { p: Endpoint, d: Payload, v: Payload },
    Read { p: Endpoint, u: Payload, v: Payload },
    Spawn { v: Payload, e: ChanName, sign: Sign },
    Dup { q: Endpoint, f: ChanName, sign: Sign },
    Xfer { p: Endpoint, q: Endpoint },
    Close { e: ChanName },
    Term,
}

impl LStep {
    /// Parses one local step in the JSON form of `api.md` §2.3. Panics on a malformed step.
    pub fn from_json(value: &Value) -> LStep {
        let payload = |key: &str| Payload::from_json(&value[key]);
        let endpoint = |key: &str| Endpoint::from_json(&value[key]);
        match value["op"].as_str().expect("local step: op") {
            "comp" => LStep::Comp { d: payload("data") },
            "write" => LStep::Write { p: endpoint("ep"), d: payload("rest"), v: payload("value") },
            "read" => LStep::Read { p: endpoint("ep"), u: payload("rest"), v: payload("value") },
            "spawn" => LStep::Spawn {
                v: payload("init"),
                e: ChanName::from_json(&value["chan"]),
                sign: Sign::from_json(&value["sign"]),
            },
            "dup" => LStep::Dup {
                q: endpoint("via"),
                f: ChanName::from_json(&value["chan"]),
                sign: Sign::from_json(&value["sign"]),
            },
            "xfer" => LStep::Xfer { p: endpoint("ep"), q: endpoint("via") },
            "close" => LStep::Close { e: ChanName::from_json(&value["chan"]) },
            "term" => LStep::Term,
            other => panic!("local step: unknown op {other}"),
        }
    }
}

/// `LocalExecution.lean` `LegalLocalStep(Λ, t)`: the premise of a local step on the view (D3 table). `Err`
/// names the first failed conjunct, in the order the conjuncts are written.
fn local_legal(view: &View, t: &LStep) -> Result<(), &'static str> {
    let check = |ok: bool, premise: &'static str| if ok { Ok(()) } else { Err(premise) };
    match t {
        // ℓ(d, d'): ℓ is unrestricted (K2.2).
        LStep::Comp { .. } => Ok(()),
        // p ∈ O ∧ d = d0 + v
        LStep::Write { p, d, v } => {
            check(view.owns(*p), "endpoint_not_owned")?;
            check(view.data == d.plus(v), "data_mismatch")
        }
        // p ∈ O ∧ h(p) = u + v
        LStep::Read { p, u, v } => {
            check(view.owns(*p), "endpoint_not_owned")?;
            check(view.incoming[p] == u.plus(v), "payload_mismatch")
        }
        // (∃ d0, d = d0 + v) ∧ ¬ names e
        LStep::Spawn { v, e, .. } => {
            check(view.data.has_part(v), "not_contained")?;
            check(!view.names(*e), "name_in_use")
        }
        // q ∈ O ∧ ¬ names f
        LStep::Dup { q, f, .. } => {
            check(view.owns(*q), "endpoint_not_owned")?;
            check(!view.names(*f), "name_in_use")
        }
        // p ∈ O ∧ q ∈ O
        LStep::Xfer { p, q } => check(view.owns(*p) && view.owns(*q), "endpoint_not_owned"),
        // e⁺ ∈ O ∧ e⁻ ∈ O ∧ h(e⁺) = 0 ∧ h(e⁻) = 0
        LStep::Close { e } => {
            let plus = Endpoint::new(*e, Sign::Plus);
            let minus = Endpoint::new(*e, Sign::Minus);
            check(view.owns(plus) && view.owns(minus), "endpoint_not_owned")?;
            check(view.incoming[&plus].is_zero() && view.incoming[&minus].is_zero(), "close_nonempty")
        }
        // ∀ r, r ∉ O
        LStep::Term => check(view.incoming.is_empty(), "term_not_empty"),
    }
}

/// `LocalExecution.lean` `applyLocalStep(Λ, t)`: the effect of a local step on the view; `None` after `term`.
/// A write to `p` adds to `h(p)`, the incoming payload of `p̄`, which is kept only if `p̄ ∈ O`
/// (the value off `O` has no meaning, D2). A dup or xfer across `q` keeps the new peer end, or
/// `p`, exactly when `q̄ ∈ O` (option 3, D12).
fn local_apply(view: &View, t: &LStep) -> Option<View> {
    let mut next = view.clone();
    match t {
        LStep::Comp { d } => next.data = d.clone(),
        LStep::Write { p, d, v } => {
            next.data = d.clone();
            if let Some(h) = next.incoming.get_mut(&p.dual()) {
                *h = h.plus(v);
            }
        }
        LStep::Read { p, u, v } => {
            next.data = view.data.plus(v);
            next.incoming.insert(*p, u.clone());
        }
        LStep::Spawn { e, sign, .. } => {
            next.incoming.insert(Endpoint::new(*e, *sign), Payload::zero());
        }
        LStep::Dup { q, f, sign } => {
            next.incoming.insert(Endpoint::new(*f, *sign), Payload::zero());
            if view.owns(q.dual()) {
                next.incoming.insert(Endpoint::new(*f, sign.flip()), Payload::zero());
            }
        }
        LStep::Xfer { p, q } => {
            if !view.owns(q.dual()) {
                next.incoming.remove(p);
            }
        }
        LStep::Close { e } => {
            next.incoming.remove(&Endpoint::new(*e, Sign::Plus));
            next.incoming.remove(&Endpoint::new(*e, Sign::Minus));
        }
        LStep::Term => return None,
    }
    Some(next)
}

/// `LocalExecution.lean` `LocalView.Closed(Λ)`: every endpoint of the view has its peer in the view.
pub fn closed(view: &View) -> bool {
    view.incoming.keys().all(|p| view.owns(p.dual()))
}

/// D3 / `LocalExecution.lean` `LocalExecutionAtCount(n, Λ, ŵ)`: `LExec(Λ, ŵ, Λ')`, and if
/// `term ∈ ŵ` then `n = 0` and `Closed(Λ)`. Returns `Λ'` (`None` for `⊥`), or the 1-based
/// index of the failing step with the name of its premise. The walk checks steps in order; at
/// the `term` step its `LExec` premise (`O = ∅`) comes first, then the two conditions of
/// `LExec_n`; a step after `term` fails `LExec` (nothing follows `term`). `ŵ` is non-empty (the
/// empty list is the empty commit, not an `LExec`).
pub fn lexec_n(n: u64, view: &View, steps: &[LStep]) -> Result<Option<View>, (usize, &'static str)> {
    assert!(!steps.is_empty(), "LExec needs a non-empty local execution");
    let mut current = Some(view.clone());
    for (i0, t) in steps.iter().enumerate() {
        let index = i0 + 1;
        let Some(here) = &current else { return Err((index, "step_after_term")) };
        local_legal(here, t).map_err(|premise| (index, premise))?;
        if *t == LStep::Term {
            if n != 0 {
                return Err((index, "term_not_first_commit"));
            }
            if !closed(view) {
                return Err((index, "term_view_not_closed"));
            }
        }
        current = local_apply(here, t);
    }
    Ok(current)
}

/// `Realization.lean` `writesTo(q, ε)`: the values written to resource `q` by the steps of `ε`.
fn writes_to(q: Endpoint, steps: &[TStep]) -> Payload {
    steps.iter().fold(Payload::zero(), |sum, t| match t {
        TStep::Write { p, v, .. } if *p == q => sum.plus(v),
        _ => sum,
    })
}

/// `Realization.lean` `allocIndex`: the record index `i` of `at(g, i, n)`; `0` for genesis or an
/// unknown channel.
fn alloc_index(r: Option<&Reference>) -> u64 {
    match r {
        Some(Reference::At(_, i, _)) => *i,
        _ => 0,
    }
}

/// D4 / `Realization.lean` `arrivals`: `Arr_J(j, cre, p)`, the sum, over records numbered after
/// `max(j, i_J(p))` whose actor is not `cre`, of the values they wrote to `h(p̄)`. `i_J(p)` is
/// read from `CId_J` of the current journal. Nothing is subtracted.
pub fn arr(
    journal: &[Record],
    obs: u64,
    cre: Reference,
    cid: &BTreeMap<ChanName, Reference>,
    p: Endpoint,
) -> Payload {
    let start = obs.max(alloc_index(cid.get(&p.chan)));
    journal
        .iter()
        .enumerate()
        .filter(|(i0, _)| *i0 as u64 + 1 > start)
        .filter(|(_, j)| j.cre != cre)
        .fold(Payload::zero(), |sum, (_, j)| sum.plus(&writes_to(p.dual(), &j.steps)))
}

/// D4 / `Realization.lean` `ViewRelated(Λ, j, k, cre)`: with `a` the executor of identity `cre`,
/// `Γ(a) = d`; every `p ∈ O^Λ` is `a`'s; `h(p̄) = h^Λ(p) + Arr(p)`; and a channel known at both
/// ends has no arrivals.
pub fn rel(m0: &Machine, view: &View, obs: u64, m: &Machine, journal: &[Record], cre: Reference) -> bool {
    let ids = em::ids(m0, journal);
    ids.exec.iter().filter(|(_, c)| **c == cre).any(|(a, _)| {
        m.gamma.get(a) == Some(&view.data)
            && view.incoming.iter().all(|(p, inc)| {
                let arrivals = arr(journal, obs, cre, &ids.chan, *p);
                m.owner_of(*p) == Some(*a)
                    && m.payload_of(p.dual()) == Some(inc.plus(&arrivals))
                    && (!view.owns(p.dual()) || arrivals.is_zero())
            })
    })
}

/// D5 `TermCond` / `Realization.lean` `TerminationCondition(k, a, Λ, ŵ)`: if `term ∈ ŵ`, every
/// endpoint `a` owns at `k` is in the view.
pub fn term_side(m: &Machine, a: Label, view: &View, steps: &[LStep]) -> bool {
    !steps.contains(&LStep::Term) || m.owned_refs(a).iter().all(|p| view.owns(*p))
}

/// The renaming `ρ : E → E` of the walk; the identity where it was never set.
#[derive(Clone, Debug, Default)]
pub struct Renaming(BTreeMap<ChanName, ChanName>);

impl Renaming {
    /// `ρ(e)`.
    pub fn of(&self, e: ChanName) -> ChanName {
        self.0.get(&e).copied().unwrap_or(e)
    }

    /// `rn ρ p = (ρ(p.chan), p.sign)`.
    pub fn rn(&self, p: Endpoint) -> Endpoint {
        Endpoint::new(self.of(p.chan), p.sign)
    }

    /// `setAt ρ e e'`.
    fn set(&mut self, e: ChanName, actual: ChanName) {
        self.0.insert(e, actual);
    }
}

/// The recorded arrivals `α` of the walk: it starts as `Arr_J(j, cre, ·)` and is reset to `0`
/// on both ends of a local name when that name is allocated (`zeroAt`).
struct Arrivals<'a> {
    journal: &'a [Record],
    obs: u64,
    cre: Reference,
    cid: &'a BTreeMap<ChanName, Reference>,
    zeroed: Vec<ChanName>,
}

impl Arrivals<'_> {
    /// `α(p)`.
    fn of(&self, p: Endpoint) -> Payload {
        if self.zeroed.contains(&p.chan) {
            Payload::zero()
        } else {
            arr(self.journal, self.obs, self.cre, self.cid, p)
        }
    }

    /// `zeroAt α e`.
    fn zero_at(&mut self, e: ChanName) {
        self.zeroed.push(e);
    }
}

/// The right under which a commit is realized, with the commit's position in the journal:
/// what the free choices of the walk are made from (K3.1, E4.1).
pub struct Commit<'a> {
    pub m: &'a Machine,
    pub journal: &'a [Record],
    pub ids: &'a Ids,
    pub eta: u64,
    pub a: Label,
    pub cre: Reference,
    pub x: u64,
    pub n: u64,
    pub obs: u64,
}

/// D5 / `Realization.lean` `RealizationWalk` and `Realize`: the walk of `ŵ` from `ρ = id` and
/// `α = Arr_J(j, cre, ·)`, giving one concrete step of actor `a` per local step:
///
/// | local | concrete | maps after |
/// |---|---|---|
/// | `comp(d')` | `comp(a, d')` | |
/// | `write(p, d0, v)` | `write(ρp, d0, v)` | |
/// | `read(p, u, v)` | `read(\overline{ρp}, u + α(p), v)` | |
/// | `spawn(v, e, σ)` | `spawn(a, c, v, e', σ)` | `ρ(e) := e'`, `α(e^±) := 0` |
/// | `dup(q, f, σ)` | `dup(a, c, ρq, f', σ)` | `ρ(f) := f'`, `α(f^±) := 0` |
/// | `xfer(p, q)` | `xfer(ρp, ρq, c)` | |
/// | `close(e)` | `redc(ρ(e))` | |
/// | `term` | `rede(a)` | |
///
/// The free choices are fixed as the CEM prescribes: the allocation at step `i` of commit `n`
/// under right `x` is `alloc(x, n, i)` (K3.1); the child of a spawn at step `i` is labelled
/// with its identity `at(η, |J| + 1, i)` (see `em`); the target `c` of a dup or xfer is the
/// current owner of `\overline{ρq}` in the state reached so far (Rules 5.5, 5.6). Returns `w`
/// and the final `ρ`. Whether `w` is an execution of `a` (the second half of `Realize`) is
/// checked by the caller with `em::exec`.
pub fn realize(commit: &Commit, steps: &[LStep]) -> (Vec<TStep>, Renaming) {
    let mut rho = Renaming::default();
    let mut alpha = Arrivals {
        journal: commit.journal,
        obs: commit.obs,
        cre: commit.cre,
        cid: &commit.ids.chan,
        zeroed: vec![],
    };
    let record_index = commit.journal.len() as u64 + 1;
    let mut state = commit.m.clone();
    let mut w = Vec::new();
    for (i0, local) in steps.iter().enumerate() {
        let i = i0 as u64 + 1;
        let target_across = |state: &Machine, q: Endpoint| {
            state.owner_of(q.dual()).expect("realization: the dual of the via endpoint is live")
        };
        let t = match local {
            LStep::Comp { d } => TStep::Comp { a: commit.a, d: d.clone() },
            LStep::Write { p, d, v } => TStep::Write { p: rho.rn(*p), d: d.clone(), v: v.clone() },
            LStep::Read { p, u, v } => {
                TStep::Read { p: rho.rn(*p).dual(), u: u.plus(&alpha.of(*p)), v: v.clone() }
            }
            LStep::Spawn { v, e, sign } => {
                let actual = ChanName::Alloc(commit.x, commit.n, i);
                let child = Reference::At(commit.eta, record_index, i);
                rho.set(*e, actual);
                alpha.zero_at(*e);
                TStep::Spawn { a: commit.a, c: child, v: v.clone(), e: actual, sign: *sign }
            }
            LStep::Dup { q, f, sign } => {
                let actual = ChanName::Alloc(commit.x, commit.n, i);
                let via = rho.rn(*q);
                let target = target_across(&state, via);
                rho.set(*f, actual);
                alpha.zero_at(*f);
                TStep::Dup { a: commit.a, c: target, q: via, f: actual, sign: *sign }
            }
            LStep::Xfer { p, q } => {
                let via = rho.rn(*q);
                TStep::Xfer { p: rho.rn(*p), q: via, c: target_across(&state, via) }
            }
            LStep::Close { e } => TStep::Redc { e: rho.of(*e) },
            LStep::Term => TStep::Rede { a: commit.a },
        };
        assert!(
            em::legal_step(&state, &t) && em::actor(&state, &t) == Some(commit.a),
            "realization failed at step {i} ({t:?}); D-T at the DEM says this cannot happen"
        );
        state = em::apply(&state, &t);
        w.push(t);
    }
    (w, rho)
}

/// D5 / `Realization.lean` `ViewAfterCommit(ρ, Λ', Λ'')`: `Λ''` keeps the data of `Λ'`, has the endpoints
/// `ρ(O^{Λ'})` and the local payloads `h''(ρp) = h'(p)`.
pub fn upd(rho: &Renaming, after: &View) -> View {
    View {
        data: after.data.clone(),
        incoming: after.incoming.iter().map(|(p, h)| (rho.rn(*p), h.clone())).collect(),
    }
}

/// D2 / `LocalExecution.lean` `observe(k, a)`: the executor's data, its own endpoints and their incoming
/// payloads. It is the context `context(M, a)` of a live executor.
pub fn observe(m: &Machine, a: Label) -> View {
    em::ctx(m, a).expect("observe: a live executor")
}
