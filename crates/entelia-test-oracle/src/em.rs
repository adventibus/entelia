//! The Execution Machine (`execution.md` E1–E7, E12; Lean `Execution/GlobalStep.lean`,
//! `Execution.lean`, `History.lean`, `Commit.lean`, `Worker.lean`).
//!
//! Executor labels (the Foundation's `U`) are free choices (Definition 2.1). This oracle uses
//! the executor's identity as its label: `gen(k)` for executor `k` of `M0`, and
//! `at(η, |J| + 1, s)` for the child of a spawn at step `s` of the next record. These are fresh
//! (E-D3: distinct allocations never share a reference), and they are what realized steps show
//! (`engine.md` §1.1). Identities are nevertheless always computed by replay (`ids`), never
//! read off a label.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use serde_json::{Value, json};

use crate::values::{ChanName, Endpoint, Payload, Reference, Sign, View};

/// An executor label `a ∈ U` (see the module note).
pub type Label = Reference;

/// E1: an `M5` state `M = (L, o, h, Γ)`: live channels, ownership `o : P_L → A`, directional
/// payloads `h : P_L → C`, private data `Γ : A → C`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Machine {
    pub l: BTreeSet<ChanName>,
    pub o: BTreeMap<Endpoint, Label>,
    pub h: BTreeMap<Endpoint, Payload>,
    pub gamma: BTreeMap<Label, Payload>,
}

impl Machine {
    /// `ownerOf(M, p)`: `o(p)` if the channel of `p` is live.
    pub fn owner_of(&self, p: Endpoint) -> Option<Label> {
        if self.l.contains(&p.chan) { self.o.get(&p).copied() } else { None }
    }

    /// `payloadOf(M, p)`: `h(p)` if the channel of `p` is live.
    pub fn payload_of(&self, p: Endpoint) -> Option<Payload> {
        if self.l.contains(&p.chan) { self.h.get(&p).cloned() } else { None }
    }

    /// `O_a = o⁻¹(a)`.
    pub fn owned_refs(&self, a: Label) -> BTreeSet<Endpoint> {
        self.o.iter().filter(|(p, owner)| **owner == a && self.l.contains(&p.chan)).map(|(p, _)| *p).collect()
    }

    /// `addChannelOrient σ e a b`: a fresh channel `e` with `a` owning `e^σ` and `b` owning
    /// `e^{−σ}`, both payloads `0` (Lean `CapabilityMachine.lean` `SharedState.addChannelOrient`).
    fn add_channel_orient(&mut self, sign: Sign, e: ChanName, a: Label, b: Label) {
        self.l.insert(e);
        self.o.insert(Endpoint::new(e, sign), a);
        self.o.insert(Endpoint::new(e, sign.flip()), b);
        self.h.insert(Endpoint::new(e, Sign::Plus), Payload::zero());
        self.h.insert(Endpoint::new(e, Sign::Minus), Payload::zero());
    }

    /// `removeChannel e`: `e` leaves `L`, with both entries of `o` and `h`.
    fn remove_channel(&mut self, e: ChanName) {
        self.l.remove(&e);
        for sign in [Sign::Plus, Sign::Minus] {
            self.o.remove(&Endpoint::new(e, sign));
            self.h.remove(&Endpoint::new(e, sign));
        }
    }

    /// Foundation Definition 4.5 (`Valid4`): every live channel has both endpoints, each with
    /// one owner among the live executors and a payload; nothing else is in `o` or `h`.
    pub fn valid4(&self) -> bool {
        let endpoints: BTreeSet<Endpoint> = self
            .l
            .iter()
            .flat_map(|e| [Endpoint::new(*e, Sign::Plus), Endpoint::new(*e, Sign::Minus)])
            .collect();
        endpoints == self.o.keys().copied().collect()
            && endpoints == self.h.keys().copied().collect()
            && self.o.values().all(|a| self.gamma.contains_key(a))
    }
}

/// E1 / `GlobalStep.lean` `GlobalStep`: one global `M5` step with every choice fixed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TStep {
    /// Rule 4.8: `comp(a, d')`.
    Comp { a: Label, d: Payload },
    /// Rule 4.9: `write(p, d, v)`, remainder `d`, written value `v`.
    Write { p: Endpoint, d: Payload, v: Payload },
    /// Rule 4.10: `read(p, u, v)` on resource `p`, remainder `u`, consumed value `v`.
    Read { p: Endpoint, u: Payload, v: Payload },
    /// Rule 5.4: `spawn(a, c, v, e, σ)`.
    Spawn { a: Label, c: Label, v: Payload, e: ChanName, sign: Sign },
    /// Rule 5.5: `dup(a, c, q, f, σ)`.
    Dup { a: Label, c: Label, q: Endpoint, f: ChanName, sign: Sign },
    /// Rule 5.6: `xfer(p, q, c)`.
    Xfer { p: Endpoint, q: Endpoint, c: Label },
    /// Rule 4.14: `redc(e)`.
    Redc { e: ChanName },
    /// Rule 4.15: `rede(a)`.
    Rede { a: Label },
}

impl TStep {
    /// The realized-step JSON of `api.md` §2.4.
    pub fn to_json(&self) -> Value {
        match self {
            TStep::Comp { a, d } => json!({"op": "comp", "actor": a.to_json(), "data": d.to_json()}),
            TStep::Write { p, d, v } => {
                json!({"op": "write", "ep": p.to_json(), "rest": d.to_json(), "value": v.to_json()})
            }
            TStep::Read { p, u, v } => {
                json!({"op": "read", "ep": p.to_json(), "rest": u.to_json(), "value": v.to_json()})
            }
            TStep::Spawn { a, c, v, e, sign } => json!({"op": "spawn", "actor": a.to_json(),
                "child": c.to_json(), "init": v.to_json(), "chan": e.to_json(), "sign": sign.to_json()}),
            TStep::Dup { a, c, q, f, sign } => json!({"op": "dup", "actor": a.to_json(),
                "target": c.to_json(), "via": q.to_json(), "chan": f.to_json(), "sign": sign.to_json()}),
            TStep::Xfer { p, q, c } => {
                json!({"op": "xfer", "ep": p.to_json(), "via": q.to_json(), "target": c.to_json()})
            }
            TStep::Redc { e } => json!({"op": "close", "chan": e.to_json()}),
            TStep::Rede { a } => json!({"op": "term", "actor": a.to_json()}),
        }
    }
}

/// `GlobalStep.lean` `LegalStep(M, t)`: the premises of the corresponding `RawStep5` rule
/// (E1 table). `ℓ` is unrestricted in the CEM (K2.2), so `comp` needs only a live `a`.
pub fn legal_step(m: &Machine, t: &TStep) -> bool {
    match t {
        // ∃ d, Γ(a) = d ∧ ℓ(d, d')
        TStep::Comp { a, .. } => m.gamma.contains_key(a),
        // p.chan ∈ L ∧ Γ(o(p)) = d + v
        TStep::Write { p, d, v } => {
            m.owner_of(*p).and_then(|owner| m.gamma.get(&owner)).is_some_and(|data| *data == d.plus(v))
        }
        // p.chan ∈ L ∧ h(p) = u + v ∧ o(p̄) is live
        TStep::Read { p, u, v } => {
            m.payload_of(*p).is_some_and(|hp| hp == u.plus(v))
                && m.owner_of(p.dual()).is_some_and(|reader| m.gamma.contains_key(&reader))
        }
        // ∃ d, Γ(a) = d + v ∧ c ∉ dom Γ ∧ e ∉ L
        TStep::Spawn { a, c, v, e, .. } => {
            m.gamma.get(a).is_some_and(|data| data.has_part(v))
                && !m.gamma.contains_key(c)
                && !m.l.contains(e)
        }
        // q.chan ∈ L ∧ o(q) = a ∧ o(q̄) = c ∧ f ∉ L   (c = a allowed, Remark 5.6a)
        TStep::Dup { a, c, q, f, .. } => {
            m.owner_of(*q) == Some(*a) && m.owner_of(q.dual()) == Some(*c) && !m.l.contains(f)
        }
        // p.chan ∈ L ∧ q.chan ∈ L ∧ o(q) = o(p) ∧ o(q̄) = c   (p = q and c = o(p) allowed)
        TStep::Xfer { p, q, c } => {
            m.owner_of(*p).is_some() && m.owner_of(*q) == m.owner_of(*p) && m.owner_of(q.dual()) == Some(*c)
        }
        // e ∈ L ∧ o(e⁺) = o(e⁻) ∧ h(e⁺) = h(e⁻) = 0
        TStep::Redc { e } => {
            let plus = Endpoint::new(*e, Sign::Plus);
            let minus = Endpoint::new(*e, Sign::Minus);
            m.l.contains(e)
                && m.owner_of(plus) == m.owner_of(minus)
                && m.payload_of(plus).is_some_and(|h| h.is_zero())
                && m.payload_of(minus).is_some_and(|h| h.is_zero())
        }
        // a ∈ dom Γ ∧ O_a = ∅
        TStep::Rede { a } => m.gamma.contains_key(a) && m.owned_refs(*a).is_empty(),
    }
}

/// `GlobalStep.lean` `apply(M, t)`: the update a step performs. Only called on legal steps.
pub fn apply(m: &Machine, t: &TStep) -> Machine {
    let mut next = m.clone();
    match t {
        // Γ(a) := d'
        TStep::Comp { a, d } => {
            next.gamma.insert(*a, d.clone());
        }
        // a[d + v] + p[u] → a[d] + p[u + v], a = o(p)
        TStep::Write { p, d, v } => {
            let owner = m.o[p];
            next.h.insert(*p, m.h[p].plus(v));
            next.gamma.insert(owner, d.clone());
        }
        // p[u + v] + b[d] → p[u] + b[d + v], b = o(p̄)
        TStep::Read { p, u, v } => {
            let reader = m.o[&p.dual()];
            next.h.insert(*p, u.clone());
            next.gamma.insert(reader, m.gamma[&reader].plus(v));
        }
        // a[d + v] → a[d + v] + c[v] + e_{ac}[0, 0], oriented by σ
        TStep::Spawn { a, c, v, e, sign } => {
            next.add_channel_orient(*sign, *e, *a, *c);
            next.gamma.insert(*c, v.clone());
        }
        // a fresh channel f with a owning f^σ and c owning f^{−σ}
        TStep::Dup { a, c, f, sign, .. } => next.add_channel_orient(*sign, *f, *a, *c),
        // o' = o[p ↦ c]
        TStep::Xfer { p, c, .. } => {
            next.o.insert(*p, *c);
        }
        TStep::Redc { e } => next.remove_channel(*e),
        TStep::Rede { a } => {
            next.gamma.remove(a);
        }
    }
    next
}

/// `Execution.lean` `actor(M, t)`: the actor of a step, read from the state before it.
pub fn actor(m: &Machine, t: &TStep) -> Option<Label> {
    match t {
        TStep::Comp { a, .. } | TStep::Spawn { a, .. } | TStep::Dup { a, .. } | TStep::Rede { a } => Some(*a),
        TStep::Write { p, .. } | TStep::Xfer { p, .. } => m.owner_of(*p),
        TStep::Read { p, .. } => m.owner_of(p.dual()),
        TStep::Redc { e } => m.owner_of(Endpoint::new(*e, Sign::Plus)),
    }
}

/// `ApplyPath(M, w)`.
pub fn apply_path(m: &Machine, w: &[TStep]) -> Machine {
    w.iter().fold(m.clone(), |state, t| apply(&state, t))
}

/// E2 `Exec(M, a, ε, M')`: `ε` non-empty, every step legal in the state before it with actor
/// `a`; returns `M'`, or `None` if `ε` is not an execution of `a` from `M`.
pub fn exec(m: &Machine, a: Label, w: &[TStep]) -> Option<Machine> {
    if w.is_empty() {
        return None;
    }
    let mut state = m.clone();
    for t in w {
        if !legal_step(&state, t) || actor(&state, t) != Some(a) {
            return None;
        }
        state = apply(&state, t);
    }
    Some(state)
}

/// The journal `J`, in chunks shared between clones. The history checker clones the oracle at
/// every choice of its depth-first search, which is as deep as the history is long: a clone that
/// copied the records would make its memory the product of the two. A clone here copies one
/// pointer per chunk, and a push after a clone copies at most the last chunk.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Journal {
    chunks: Vec<Arc<Vec<Record>>>,
    len: usize,
}

/// Records per shared chunk.
const CHUNK: usize = 64;

impl Journal {
    /// `|J|`.
    pub fn len(&self) -> usize {
        self.len
    }

    /// `J = []`.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Record `i0` (0-based).
    pub fn get(&self, i0: usize) -> Option<&Record> {
        self.chunks.get(i0 / CHUNK)?.get(i0 % CHUNK)
    }

    /// The records, oldest first.
    pub fn iter(&self) -> impl Iterator<Item = &Record> + Clone {
        self.chunks.iter().flat_map(|chunk| chunk.iter())
    }

    /// `J · [record]`.
    pub fn push(&mut self, record: Record) {
        if self.chunks.last().is_none_or(|chunk| chunk.len() == CHUNK) {
            self.chunks.push(Arc::new(Vec::with_capacity(CHUNK)));
        }
        if let Some(last) = self.chunks.last_mut() {
            Arc::make_mut(last).push(record);
        }
        self.len += 1;
    }

    /// `J.take(n)`.
    pub fn truncate(&mut self, n: usize) {
        if n >= self.len {
            return;
        }
        self.chunks.truncate(n.div_ceil(CHUNK));
        if n % CHUNK != 0 {
            if let Some(last) = self.chunks.last_mut() {
                Arc::make_mut(last).truncate(n % CHUNK);
            }
        }
        self.len = n;
    }
}

/// E3 / `History.lean` `Record`: `(η_j, cre_j, ε_j)`, and (E12.3) the declared context `V̄`
/// exactly when `ε_j` is empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub generation: u64,
    pub cre: Reference,
    pub steps: Arc<Vec<TStep>>,
    pub decl: Option<View>,
}

/// E4.2: the two partial maps `Id_J : A ⇀ Cre` and `CId_J : L ⇀ Cre_E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ids {
    pub exec: BTreeMap<Label, Reference>,
    pub chan: BTreeMap<ChanName, Reference>,
}

/// E4.2 / `History.lean` `identitiesStep`: the identity change of step `n` of record `i` of
/// generation `g`.
fn id_step(g: u64, i: u64, n: u64, ids: &mut Ids, t: &TStep) {
    match t {
        TStep::Spawn { c, e, .. } => {
            ids.exec.insert(*c, Reference::At(g, i, n));
            ids.chan.insert(*e, Reference::At(g, i, n));
        }
        TStep::Dup { f, .. } => {
            ids.chan.insert(*f, Reference::At(g, i, n));
        }
        TStep::Redc { e } => {
            ids.chan.remove(e);
        }
        TStep::Rede { a } => {
            ids.exec.remove(a);
        }
        _ => {}
    }
}

/// E4.2 / `History.lean` `identities`: `Id_J` and `CId_J` by replay from genesis
/// (`initialIdentities`: `gen` for every executor and channel of `M0`), records numbered from 1,
/// steps from 1.
pub fn ids(m0: &Machine, journal: &Journal) -> Ids {
    let mut ids = Ids {
        exec: m0.gamma.keys().map(|a| (*a, genesis_ref_of_label(*a))).collect(),
        chan: m0.l.iter().map(|e| (*e, genesis_ref_of_chan(*e))).collect(),
    };
    for (i0, record) in journal.iter().enumerate() {
        for (n0, t) in record.steps.iter().enumerate() {
            id_step(record.generation, i0 as u64 + 1, n0 as u64 + 1, &mut ids, t);
        }
    }
    ids
}

/// `gen(a)` for an executor of `M0`: its label is `gen:k`, and `gen(a)` is that reference.
fn genesis_ref_of_label(a: Label) -> Reference {
    a
}

/// `gen(e)` for a channel of `M0`: `init(k)` has the identity `gen:k` (`engine.md` §1.1).
fn genesis_ref_of_chan(e: ChanName) -> Reference {
    match e {
        ChanName::Init(k) => Reference::Gen(k),
        ChanName::Alloc(..) => panic!("M0 has only init channel names (K5)"),
    }
}

/// E5 `Replay(M₀, J)`: re-applies the recorded steps, record by record.
pub fn replay(m0: &Machine, journal: &Journal) -> Machine {
    journal.iter().fold(m0.clone(), |state, record| apply_path(&state, &record.steps))
}

/// E12 / `Worker.lean` `context`: `V_a(k) = (d_a, O_a, (h(p̄))_{p ∈ O_a})`; `None` if `a` is not
/// live.
pub fn ctx(m: &Machine, a: Label) -> Option<View> {
    let data = m.gamma.get(&a)?.clone();
    let incoming = m.owned_refs(a).into_iter().map(|p| (p, m.h[&p.dual()].clone())).collect();
    Some(View { data, incoming })
}

/// E12.3 / `Worker.lean` `lastDeclaredContext`: the context carried by the last record of identity
/// `cre`; `None` if there is no such record or the last one is non-empty.
pub fn last_decl(cre: Reference, journal: &Journal) -> Option<View> {
    journal.iter().fold(None, |acc, j| if j.cre == cre { j.decl.clone() } else { acc })
}

/// E12.3 / `Worker.lean` `Executable`: the live executors `a` with `Id_J(a) = cre` whose
/// `lastDeclaredContext(cre)` is absent or differs from `context(M, a)`. Returned as identities.
pub fn executable_em(m0: &Machine, m: &Machine, journal: &Journal) -> BTreeSet<Reference> {
    let ids = ids(m0, journal);
    let mut result = BTreeSet::new();
    for a in m.gamma.keys() {
        let Some(cre) = ids.exec.get(a) else { continue };
        let executable = match last_decl(*cre, journal) {
            None => true,
            Some(v) => ctx(m, *a) != Some(v),
        };
        if executable {
            result.insert(*cre);
        }
    }
    result
}
