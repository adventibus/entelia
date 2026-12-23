//! The independent test oracle of Milestone 1 (`docs/spec/verification.md` §4).
//!
//! A literal transcription of the formal execution model of `entelia-formal` `v0.1.2`
//! (`1912d7b`): the EM (`spec/execution.md`), the DEM (`spec/distributed.md`) and the CEM
//! instance (`spec/cem.md` K2.1, K3.1), with the Lean definitions under `lean/Entelia/` as the
//! reference for every detail. It is written from the formal text, not from the Engine, and
//! shares no code with it. It is used only by tests. Speed is irrelevant: everything derived
//! from the journal (`Id_J`, `CId_J`, `context`, `lastDeclaredContext`, `Executable`) is recomputed from
//! scratch whenever it is read, and the state is checked against `Valid_E` after every
//! transition.
//!
//! Modules: `values` (payloads, names, references, views), `em` (the EM), `dem` (local views,
//! local execution, arrivals, realization).

mod base64;
pub mod check;
pub mod dem;
pub mod em;
pub mod values;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use serde_json::{Map, Value, json};

use crate::dem::LStep;
use crate::em::{Label, Machine, Record};
use crate::values::{ChanName, Endpoint, Payload, Reference, Sign, View};

/// Why a transition is refused. Each variant is the failure of one formal premise; the names
/// are the error codes of `engine.md` §17.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// D6 acquire: no live executor `a` with `Id_J(a) = cre`.
    NotLive,
    /// D6 acquire: `Right(cre) ≠ ⊥`.
    RightHeld,
    /// D6 acquire (D12): `a ∉ Executable_EM(k)`.
    NotExecutable,
    /// D6 commit, release: no right `(w, x[, n])` for the executor.
    StaleRight,
    /// D6 commit premise 3: not `LExec_n` on the right's view. `index` is 1-based.
    IllegalStep { index: usize, premise: String },
    /// E6 restore: `i > |J|`; D13 forget: `i > |J|`.
    BadPrefix,
    /// D13 restore: `i ∈ F`, a forgotten point (the API's `beyond_retention`).
    Forgotten,
}

/// D1 / `Machine.lean` `Right`: `(w, x, n, Λ, j)`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Right {
    worker: String,
    x: u64,
    n: u64,
    view: View,
    obs: u64,
}

/// D1: the DEM state `e = (k, Right, Issued)` with `k = (M, J, η)` (E3), and the initial
/// state `M0` that replay starts from. Cloned by the history checker to try one order of
/// operations against another.
#[derive(Clone)]
pub struct Oracle {
    m0: Machine,
    m: Machine,
    journal: em::Journal,
    eta: u64,
    rights: BTreeMap<Reference, Right>,
    issued: BTreeSet<u64>,
    /// D13 `F`, the forgotten points. The journal is kept whole: the oracle is the abstract DEM,
    /// whose state keeps `J` (a realization keeps less, D-R6).
    forgotten: BTreeSet<u64>,
}

/// One journal record as the snapshot shows it (1-based index).
fn record_json(i0: usize, j: &Record) -> Value {
    json!({
        "index": i0 + 1,
        "generation": j.generation,
        "actor": j.cre.to_json(),
        "steps": j.steps.iter().map(em::TStep::to_json).collect::<Vec<_>>(),
        "decl": j.decl.as_ref().map_or(Value::Null, View::to_json),
    })
}

/// Parses an identity argument; an unparsable one names no executor.
fn identity(text: &str) -> Option<Reference> {
    Reference::parse(text)
}

impl Oracle {
    /// D6 `e₀ = (k₀, ⊥, ∅)` with E3 `k₀ = (M0, [], 0)`. `m0` is
    /// `{"executors": [{"cre": "gen:k", "data": P}], "channels": [{"name": {"init": k},
    /// "plus": {"owner": "gen:k", "payload": P}, "minus": {…}}]}`. Panics unless `M0` is a
    /// valid `M5` state with `gen`/`init` names (`engine.md` §12, Foundation Definition 4.5).
    pub fn new(m0: &Value) -> Oracle {
        let mut state =
            Machine { l: BTreeSet::new(), o: BTreeMap::new(), h: BTreeMap::new(), gamma: BTreeMap::new() };
        for executor in m0["executors"].as_array().expect("M0: executors") {
            let cre = identity(executor["cre"].as_str().expect("M0: cre")).expect("M0: cre form");
            assert!(matches!(cre, Reference::Gen(_)), "M0: executors are gen:k");
            let previous = state.gamma.insert(cre, Payload::from_json(&executor["data"]));
            assert!(previous.is_none(), "M0: distinct executors");
        }
        for channel in m0["channels"].as_array().expect("M0: channels") {
            let name = ChanName::from_json(&channel["name"]);
            assert!(matches!(name, ChanName::Init(_)), "M0: channels are init(k)");
            assert!(state.l.insert(name), "M0: distinct channels");
            for (key, sign) in [("plus", Sign::Plus), ("minus", Sign::Minus)] {
                let end = &channel[key];
                let owner = identity(end["owner"].as_str().expect("M0: owner")).expect("M0: owner form");
                state.o.insert(Endpoint::new(name, sign), owner);
                state.h.insert(Endpoint::new(name, sign), Payload::from_json(&end["payload"]));
            }
        }
        assert!(state.valid4(), "M0: not a valid M5 state");
        let oracle = Oracle {
            m0: state.clone(),
            m: state,
            journal: em::Journal::default(),
            eta: 0,
            rights: BTreeMap::new(),
            issued: BTreeSet::new(),
            forgotten: BTreeSet::new(),
        };
        oracle.check_valid_e();
        oracle
    }

    /// E4.2 `Live(k, cre)`: the executor `a` with `Id_J(a) = cre`, if any.
    fn live(&self, cre: Reference) -> Option<Label> {
        em::ids(&self.m0, &self.journal).exec.into_iter().find(|(_, c)| *c == cre).map(|(a, _)| a)
    }

    /// E7 `Valid_E(k)`, checked after every transition as a self-test of the transcription:
    /// `M` is valid, `Replay(M0, J) = M`, generations do not decrease and are at most `η`, and
    /// `Id_J`, `CId_J` are defined exactly on the live executors and channels and injective.
    /// (`LegalHistory` holds by construction: every record is appended only after `Exec`.)
    fn check_valid_e(&self) {
        assert!(self.m.valid4(), "Valid_E: M is not a valid M5 state");
        assert_eq!(em::replay(&self.m0, &self.journal), self.m, "Valid_E: Replay(M0, J) ≠ M");
        assert!(
            self.journal.iter().zip(self.journal.iter().skip(1)).all(|(a, b)| a.generation <= b.generation),
            "Valid_E: generations decrease"
        );
        assert!(self.journal.iter().all(|j| j.generation <= self.eta), "Valid_E: a record after η");
        let ids = em::ids(&self.m0, &self.journal);
        assert!(ids.exec.keys().eq(self.m.gamma.keys()), "Valid_E: Id_J is not defined exactly on A");
        assert!(ids.chan.keys().eq(self.m.l.iter()), "Valid_E: CId_J is not defined exactly on L");
        let exec_values: BTreeSet<_> = ids.exec.values().collect();
        let chan_values: BTreeSet<_> = ids.chan.values().collect();
        assert_eq!(exec_values.len(), ids.exec.len(), "Valid_E: Id_J is not injective");
        assert_eq!(chan_values.len(), ids.chan.len(), "Valid_E: CId_J is not injective");
        assert!(
            self.rights.keys().all(|cre| self.live(*cre).is_some()),
            "a right is held for an executor that is not live"
        );
    }

    /// D6 acquire, named: premises `Live(k, cre) = a` (`not_live`), `Right(cre) = ⊥`
    /// (`right_held`), `a ∈ Executable_EM(k)` (`not_executable`), `x ∉ Issued` with `x` the
    /// smallest number not in `Issued`. Effect: `Right(cre) := (w, x, 0, Observe(k, a), |J|)`
    /// and `x` joins `Issued`. Returns `(x, Λ, j)`.
    pub fn acquire(&mut self, cre: &str, worker: &str) -> Result<(u64, Value, u64), Rejection> {
        let cre = identity(cre).ok_or(Rejection::NotLive)?;
        let a = self.live(cre).ok_or(Rejection::NotLive)?;
        if self.rights.contains_key(&cre) {
            return Err(Rejection::RightHeld);
        }
        if !em::executable_em(&self.m0, &self.m, &self.journal).contains(&cre) {
            return Err(Rejection::NotExecutable);
        }
        let x = (0..).find(|x| !self.issued.contains(x)).expect("an unissued right");
        let view = dem::observe(&self.m, a);
        let obs = self.journal.len() as u64;
        self.rights.insert(cre, Right { worker: worker.to_string(), x, n: 0, view: view.clone(), obs });
        self.issued.insert(x);
        self.check_valid_e();
        Ok((x, view.to_json(), obs))
    }

    /// D6 commit (`steps` non-empty) and empty commit (`steps = []`).
    ///
    /// Premises, in order: `Right(cre) = (w, x, n, Λ, j)` (`stale_right`); `a = Live(k, cre)`
    /// (implied by a held right); for a non-empty commit `LExec_n(Λ, ŵ, Λ')` (`illegal_step`)
    /// and `Realize(k, a, cre, j, ŵ, w, ρ)` with the CEM names (always holds: D-T at the DEM,
    /// asserted).
    ///
    /// Non-empty: the EM commit of `w` by `a` appends `(η, cre, w, none)`; the right ends if
    /// `Λ' = ⊥`, else becomes `(w, x, n + 1, Λ'', j)` with `Upd^ρ(Λ', Λ'')`. Empty: the EM empty
    /// commit appends `(η, cre, [], V)` with `Rep(Λ, V)`, and the right becomes
    /// `(w, x, n + 1, Λ, j)`. Returns the right's new view, or `None` if it ended with `term`.
    pub fn commit(
        &mut self,
        cre: &str,
        worker: &str,
        x: u64,
        n: u64,
        steps: &Value,
    ) -> Result<Option<Value>, Rejection> {
        let local: Vec<LStep> =
            steps.as_array().expect("steps: an array").iter().map(LStep::from_json).collect();
        self.commit_steps(cre, worker, x, n, &local)
    }

    /// `commit` with its steps already parsed (the history checker parses each commit once).
    pub fn commit_steps(
        &mut self,
        cre: &str,
        worker: &str,
        x: u64,
        n: u64,
        local: &[LStep],
    ) -> Result<Option<Value>, Rejection> {
        let cre = identity(cre).ok_or(Rejection::StaleRight)?;
        let right = match self.rights.get(&cre) {
            Some(r) if r.worker == worker && r.x == x && r.n == n => r.clone(),
            _ => return Err(Rejection::StaleRight),
        };
        let a = self.live(cre).expect("D6 commit premise 2: a held right belongs to a live executor");

        if local.is_empty() {
            // E12.3 EmptyCommit: a live; only the journal changes. V is Λ (Rep, see `View`).
            self.journal.push(Record {
                generation: self.eta,
                cre,
                steps: Arc::new(vec![]),
                decl: Some(right.view.clone()),
            });
            self.rights.insert(cre, Right { n: n + 1, ..right.clone() });
            self.check_valid_e();
            return Ok(Some(right.view.to_json()));
        }

        let after = dem::lexec_n(n, &right.view, local)
            .map_err(|(index, premise)| Rejection::IllegalStep { index, premise: premise.to_string() })?;
        assert!(
            dem::term_side(&self.m, a, &right.view, local),
            "TermCond fails under a held right; D-I says this cannot happen"
        );
        let ids = em::ids(&self.m0, &self.journal);
        let commit = dem::Commit {
            m: &self.m,
            journal: &self.journal,
            ids: &ids,
            eta: self.eta,
            a,
            cre,
            x,
            n,
            obs: right.obs,
        };
        let (w, rho) = dem::realize(&commit, local);
        // E3 commit: Exec(M, a, w, M'), cre = Id_J(a), J := J ‖ (η, cre, w, none).
        let next = em::exec(&self.m, a, &w).expect("Realize: w is an execution of a");
        assert_eq!(ids.exec.get(&a), Some(&cre), "E3 commit: Id_J(a) = cre");
        self.m = next;
        self.journal.push(Record { generation: self.eta, cre, steps: Arc::new(w), decl: None });
        let result = match after {
            None => {
                self.rights.remove(&cre);
                None
            }
            Some(view_after) => {
                let updated = dem::upd(&rho, &view_after);
                self.rights.insert(cre, Right { n: n + 1, view: updated.clone(), ..right });
                Some(updated.to_json())
            }
        };
        self.check_valid_e();
        Ok(result)
    }

    /// D6 release: premise `Right(cre) = (w, x, ·, ·, ·)` (`stale_right`); `Right(cre) := ⊥`.
    pub fn release(&mut self, cre: &str, worker: &str, x: u64) -> Result<(), Rejection> {
        let cre = identity(cre).ok_or(Rejection::StaleRight)?;
        match self.rights.get(&cre) {
            Some(r) if r.worker == worker && r.x == x => {
                self.rights.remove(&cre);
                self.check_valid_e();
                Ok(())
            }
            _ => Err(Rejection::StaleRight),
        }
    }

    /// D6 revoke: no premise; `Right(cre) := ⊥`.
    pub fn revoke(&mut self, cre: &str) {
        if let Some(cre) = identity(cre) {
            self.rights.remove(&cre);
        }
        self.check_valid_e();
    }

    /// D6 restore / E6: premise `i ≤ |J|` (`bad_prefix`); `k := (Replay(M0, J≤i), J≤i, η + 1)`,
    /// every right ends, `Issued` is kept.
    pub fn restore(&mut self, prefix: u64) -> Result<(), Rejection> {
        if prefix > self.journal.len() as u64 {
            return Err(Rejection::BadPrefix);
        }
        if self.forgotten.contains(&prefix) {
            return Err(Rejection::Forgotten);
        }
        // D13: `F := F ∩ {f < i}`
        self.forgotten.retain(|f| *f < prefix);
        self.journal.truncate(prefix as usize);
        self.m = em::replay(&self.m0, &self.journal);
        self.eta += 1;
        self.rights.clear();
        self.check_valid_e();
        Ok(())
    }

    /// D13 forget: premise `i ≤ |J|` (`bad_prefix`); `F := F ∪ {i}`. Nothing else changes (D-R1).
    pub fn forget(&mut self, i: u64) -> Result<(), Rejection> {
        if i > self.journal.len() as u64 {
            return Err(Rejection::BadPrefix);
        }
        self.forgotten.insert(i);
        Ok(())
    }

    /// The Engine's `forget(before h)` (engine.md §3.7): the path `forget(H)`, …, `forget(h − 1)`
    /// from the current horizon `H` (D-R5 `horizon_advance`), or nothing if `h ≤ H`.
    pub fn forget_before(&mut self, h: u64) -> Result<(), Rejection> {
        if h > self.journal.len() as u64 {
            return Err(Rejection::BadPrefix);
        }
        for i in self.horizon()..h {
            self.forget(i)?;
        }
        Ok(())
    }

    /// The horizon: the least point not forgotten (D-R5 `HorizonAt` when `F` is an initial
    /// segment, as the Engine keeps it).
    pub fn horizon(&self) -> u64 {
        (0..).find(|f| !self.forgotten.contains(f)).expect("F is finite")
    }

    /// Whether point `i` is forgotten (`i ∈ F`).
    pub fn is_forgotten(&self, i: u64) -> bool {
        self.forgotten.contains(&i)
    }

    /// The right held for `cre`, as `(worker, x, n)`; `None` if it holds none.
    pub fn right(&self, cre: &str) -> Option<(String, u64, u64)> {
        let r = self.rights.get(&identity(cre)?)?;
        Some((r.worker.clone(), r.x, r.n))
    }

    /// Every held right, as `(cre, worker, x, n)`, in canonical identity order.
    pub fn rights(&self) -> Vec<(String, String, u64, u64)> {
        self.rights.iter().map(|(c, r)| (c.text(), r.worker.clone(), r.x, r.n)).collect()
    }

    /// How many rights were ever issued (`|Issued|`).
    pub fn issued_count(&self) -> usize {
        self.issued.len()
    }

    /// `|J|`.
    pub fn journal_len(&self) -> u64 {
        self.journal.len() as u64
    }

    /// `η`.
    pub fn generation(&self) -> u64 {
        self.eta
    }

    /// The generation of record `index` (1-based), if it is in `J`.
    pub fn record_generation(&self, index: u64) -> Option<u64> {
        let i = usize::try_from(index).ok()?.checked_sub(1)?;
        self.journal.get(i).map(|r| r.generation)
    }

    /// E12.3 `Executable_EM(k)`, in canonical identity order.
    pub fn executable_em(&self) -> Vec<String> {
        em::executable_em(&self.m0, &self.m, &self.journal).into_iter().map(Reference::text).collect()
    }

    /// D12 `Executable_DEM(e) = {a ∈ Executable_EM(k) | Right(a) = ⊥}`.
    pub fn executable_dem(&self) -> Vec<String> {
        em::executable_em(&self.m0, &self.m, &self.journal)
            .into_iter()
            .filter(|cre| !self.rights.contains_key(cre))
            .map(Reference::text)
            .collect()
    }

    /// D4 `Rel(Λ, j, k, cre)` for the right held by `cre`; `None` if it holds no right.
    pub fn rel_holds(&self, cre: &str) -> Option<bool> {
        let cre = identity(cre)?;
        let right = self.rights.get(&cre)?;
        Some(dem::rel(&self.m0, &right.view, right.obs, &self.m, &self.journal, cre))
    }

    /// The logical snapshot of `engine.md` §14. Executors and owners are shown by their
    /// identity `Id_J`, channels by `CId_J`, both recomputed from the journal.
    pub fn snapshot(&self) -> Value {
        let mut snapshot = self.snapshot_but_journal();
        snapshot["journal"] = self.kept().map(|(i0, j)| record_json(i0, j)).collect();
        snapshot
    }

    /// `snapshot() == theirs`, without building the journal's part whole: the records are
    /// compared one at a time (a long history's journal is hundreds of MB as JSON).
    pub fn snapshot_is(&self, theirs: &Value) -> bool {
        let mine = self.snapshot_but_journal();
        let (Some(mine), Some(theirs)) = (mine.as_object(), theirs.as_object()) else { return false };
        let Some(journal) = theirs.get("journal").and_then(Value::as_array) else { return false };
        theirs.len() == mine.len() + 1
            && mine.iter().all(|(k, v)| theirs.get(k) == Some(v))
            && journal.len() == self.kept().count()
            && self.kept().zip(journal).all(|((i0, j), t)| record_json(i0, j) == *t)
    }

    /// The first difference between a journal page read from record `from` on (1-based; `api.md`
    /// §5) and this state, or `None`. A page may hold fewer records than there are (its limits),
    /// but not none where there is one.
    pub fn page_difference(&self, from: u64, page: &Value) -> Option<String> {
        let position = json!([self.eta, self.journal_len()]);
        let theirs = json!([page["generation"], page["journal_length"]]);
        if position != theirs {
            return Some(format!("(generation, journal length): oracle {position}, server {theirs}"));
        }
        if from <= self.horizon() {
            return Some(format!("a page from record {from}, at or below the horizon {}", self.horizon()));
        }
        let Some(records) = page["records"].as_array() else { return Some("no records".into()) };
        let mut mine = self.kept().skip((from - 1 - self.horizon()) as usize);
        for (k, theirs) in records.iter().enumerate() {
            let Some((i0, j)) = mine.next() else {
                return Some(format!("record {}: the journal has none", from + k as u64));
            };
            let mut record = record_json(i0, j);
            if j.decl.is_none() {
                record.as_object_mut().expect("a record").remove("decl"); // a page leaves it out
            }
            if record != *theirs {
                return Some(format!("record {}: oracle {record}, server {theirs}", i0 + 1));
            }
        }
        (records.is_empty() && mine.next().is_some()).then(|| format!("no record {from} in the page"))
    }

    /// The records a horizon representation keeps (D-R6 `drop H J`), with their 0-based index.
    fn kept(&self) -> impl Iterator<Item = (usize, &Record)> {
        let h = self.horizon() as usize;
        self.journal.iter().enumerate().skip(h)
    }

    fn snapshot_but_journal(&self) -> Value {
        let ids = em::ids(&self.m0, &self.journal);
        let executors: Map<String, Value> =
            self.m.gamma.iter().map(|(a, d)| (ids.exec[a].text(), json!({"data": d.to_json()}))).collect();
        let end =
            |p: Endpoint| json!({"owner": ids.exec[&self.m.o[&p]].to_json(), "h": self.m.h[&p].to_json()});
        let channels: Map<String, Value> = self
            .m
            .l
            .iter()
            .map(|e| {
                let value = json!({
                    "ref": ids.chan[e].to_json(),
                    "+": end(Endpoint::new(*e, Sign::Plus)),
                    "-": end(Endpoint::new(*e, Sign::Minus)),
                });
                (e.key(), value)
            })
            .collect();
        let rights: Map<String, Value> = self
            .rights
            .iter()
            .map(|(cre, r)| {
                let value = json!({"worker": r.worker, "right": r.x, "n": r.n,
                                   "view": r.view.to_json(), "observed_at": r.obs});
                (cre.text(), value)
            })
            .collect();
        // `issued` is shown as the next number: the set is always {0, …, issued − 1}.
        let next = self.issued.len() as u64;
        assert!(self.issued.iter().copied().eq(0..next), "Issued is {{0, …, n − 1}}");
        json!({
            "generation": self.eta,
            "executors": executors,
            "channels": channels,
            "rights": rights,
            "issued": next,
            "executable": self.executable_em(),
            "horizon": self.horizon(),
        })
    }
}
