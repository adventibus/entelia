import Entelia
import Lean.Data.Json

/-!
# The kernel oracle (reference runtime, step 04)

The verified execution model's own definitions, applied to a state held in memory. `V = String`: canonical JSON text.
Every operation is guarded exactly as its `Step` / `ActorStep` rule and returns `none` (a refusal) otherwise. The
kernel never chooses which step happens — the driver does.

`applyReqU` is `applyReq` for a user principal; `applyReqU_actor` proves it applies only actor steps.
-/

open Entelia.Model Lean

namespace Entelia.Kernel

abbrev S := Sys String

/-! ## A user's requests (as `applyReq`, for `p = .user n`) -/

def applyReqU (σ : S) (p : Principal) : Req String → Option S
  | .ask t body =>
    if σ.active p = true ∧ σ.can p t .msg = true then
      some (if σ.receives t = true then σ.doAsk p t body else σ.doFail p)
    else none
  | .spawn k a => if σ.active p = true then some (σ.doSpawn p k a) else none
  | .send t k body r =>
    if validKR k r = true ∧ σ.active p = true ∧ σ.can p t r = true then
      some (if σ.receives t = true then σ.doSend p t k body else σ.doFail p)
    else none
  | .forward u t =>
    match σ.box p with
    | some b =>
      if σ.receives p = true ∧ u ∈ b.pin ∧ σ.can p t .msg = true then
        some (if σ.receives t = true then σ.doForward p u t else σ.doFail p)
      else none
    | none => none
  | .resolve u o body =>
    match σ.box p with
    | some b => if σ.receives p = true ∧ u ∈ b.pin then some (σ.doResolve p u o body) else none
    | none => none
  | .consume u =>
    match σ.box p with
    | some b =>
      if σ.computing p = true ∧ ∃ y ∈ b.pout, y.1 = u ∧ y.2.isLive = false then some (σ.doConsume p u) else none
    | none => none
  | .grant q t r =>
    if σ.receives p = true ∧ σ.can p t r = true then some (σ.doGrant p q t r) else none
  | .emit u body =>
    match σ.box p with
    | some b =>
      if σ.receives p = true ∧ u ∈ b.pin ∧ σ.receives u.owner = true then some (σ.doEmit p u body) else none
    | none => none
  | .kill b =>
    if σ.receives p = true ∧ σ.can p (.exec b) .ctl = true ∧ σ.receives (.exec b) = true then
      some (σ.closeSubtree b .cancelled none)
    else none
  | .withdraw u =>
    match σ.holderOf u with
    | some (q, none) =>
      match σ.box q with
      | some b =>
        if σ.receives p = true ∧ u.owner = p ∧ σ.receives q = true ∧ u ∈ b.pin then some (σ.doWithdraw p q u)
        else none
      | none => none
    | some (q, some _) =>
      match σ.box q with
      | some b =>
        match b.inbox.find? (fun e => e.ref == some u) with
        | some e =>
          if σ.receives p = true ∧ u.owner = p ∧ σ.receives q = true ∧ e.kind = .message then
            some (σ.doWithdrawQ p q u)
          else none
        | none => none
      | none => none
    | none => none
  | _ => none

theorem applyReqU_actor {σ σ' : S} {p : Principal} {r : Req String} (h : applyReqU σ p r = some σ') :
    ActorStep p σ σ' := by
  cases r with
  | ask t body =>
    simp only [applyReqU] at h; split at h
    · next hg =>
      cases h; split
      · next ht => exact ActorStep.ask σ t body hg.1 hg.2 ht
      · next ht => exact ActorStep.askFail σ t hg.1 hg.2 (by simpa using ht)
    · cases h
  | spawn k a =>
    simp only [applyReqU] at h; split at h
    · next hg => cases h; exact ActorStep.spawn σ k a hg
    · cases h
  | send t k body r =>
    simp only [applyReqU] at h; split at h
    · next hg =>
      cases h; split
      · next ht => exact ActorStep.send σ t k body r (validKR_spec hg.1) hg.2.1 hg.2.2 ht
      · next ht => exact ActorStep.sendFail σ t r hg.2.1 hg.2.2 (by simpa using ht)
    · cases h
  | forward u t =>
    simp only [applyReqU] at h; split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h; split
        · next ht => exact ActorStep.forward σ u t b hg.1 hb hg.2.1 hg.2.2 ht
        · next ht => exact ActorStep.forwardFail σ u t b hg.1 hb hg.2.1 hg.2.2 (by simpa using ht)
      · cases h
    · cases h
  | resolve u o body =>
    simp only [applyReqU] at h; split at h
    · next b hb =>
      split at h
      · next hg => cases h; exact ActorStep.resolve σ u o body b hg.1 hb hg.2
      · cases h
    · cases h
  | consume u =>
    simp only [applyReqU] at h; split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        obtain ⟨y, hy, hu, hl⟩ := hg.2
        obtain ⟨u', s⟩ := y
        cases s with
        | live d => simp [EStat.isLive] at hl
        | ready o v => simp only at hu; subst hu; exact ActorStep.consume σ u' o v b hg.1 hb hy
      · cases h
    · cases h
  | grant q t r =>
    simp only [applyReqU] at h; split at h
    · next hg => cases h; exact ActorStep.grant σ q t r hg.1 hg.2
    · cases h
  | emit u body =>
    simp only [applyReqU] at h; split at h
    · next b hb =>
      split at h
      · next hg => cases h; exact ActorStep.emit σ u body b hg.1 hb (Or.inl hg.2.1) hg.2.2
      · cases h
    · cases h
  | kill b =>
    simp only [applyReqU] at h; split at h
    · next hg => cases h; exact ActorStep.kill σ b hg.1 hg.2.1 hg.2.2
    · cases h
  | withdraw u =>
    simp only [applyReqU] at h
    split at h
    · split at h
      · split at h
        · next hg => cases h; exact ActorStep.withdraw σ _ u _ hg.1 hg.2.1 hg.2.2.1 (by assumption) hg.2.2.2
        · cases h
      · cases h
    · split at h
      · split at h
        · next e hf =>
          split at h
          · next hg =>
            cases h
            have hm := List.mem_of_find?_eq_some hf
            have hr : e.ref = some u := by simpa using List.find?_some hf
            exact ActorStep.withdrawQ σ _ e u _ hg.1 hg.2.1 hg.2.2.1 (by assumption) hm hg.2.2.2 hr
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => simp [applyReqU] at h

/-! ## The engine's protocol steps, guarded as their rules -/

def findEv (b : Box String) (i : EvId) : Option (Event String) := b.inbox.find? (·.id == i)

def join (σ : S) (n : Nat) : Option S :=
  if σ.node (.user n) = none then some { σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } else none

def reflect (σ : S) (p : Principal) (i : EvId) : Option S := do
  let b ← σ.box p
  let e ← findEv b i
  match e.kind, e.about with
  | .completion o, some u =>
    if σ.receives p = true ∧ σ.liveAt p u = true then some (σ.doReflect p e u o) else none
  | _, _ => none

def observe (σ : S) (p : Principal) (i : EvId) : Option S := do
  let b ← σ.box p
  let e ← findEv b i
  match e.kind, e.about with
  | .observation, some u => if σ.receives p = true ∧ σ.liveAt p u = true then some (σ.doObserve p e u) else none
  | _, _ => none

def admit (σ : S) (p : Principal) (i : EvId) : Option S := do
  let b ← σ.box p
  let e ← findEv b i
  if σ.receives p = true ∧ e.kind = .message then some (σ.doAdmit p e) else none

def forwardQ (σ : S) (p : Principal) (i : EvId) (t : Principal) : Option S := do
  let b ← σ.box p
  let e ← findEv b i
  match e.ref with
  | some _ =>
    if σ.receives p = true ∧ e.kind = .message ∧ σ.can p t .msg = true ∧ σ.receives t = true then
      some (σ.doForwardQ p e t) else none
  | none => none

def resolveQ (σ : S) (p : Principal) (i : EvId) (o : Outcome) : Option S := do
  let b ← σ.box p
  let e ← findEv b i
  match e.ref with
  | some u => if σ.receives p = true ∧ e.kind = .message then some (σ.doResolveQ p e u o) else none
  | none => none

def ignoreMsg (σ : S) (p : Principal) (i : EvId) : Option S := do
  let b ← σ.box p
  let e ← findEv b i
  let drop : Bool := (e.kind == .message && e.ref == none) ||
    (e.kind == .observation && match e.about with | some u => !σ.liveAt p u | none => true) ||
    (match e.kind, p with
     | .control c, .exec x => match σ.xi x with | some i => (c.apply i.life).isNone | none => false
     | _, _ => false)
  if σ.receives p = true ∧ drop = true then some (σ.doIgnore p e) else none

def control (σ : S) (x : ExecId) (i : EvId) : Option S := do
  let nd ← σ.node (.exec x)
  let xi ← nd.x
  let e ← findEv nd.box i
  match e.kind with
  | .control c => match c.apply xi.life with
    | some l => some (σ.doControl x nd xi e l)
    | none => none
  | _ => none

def finish (σ : S) (x : ExecId) (v : Option String) : Option S := do
  let nd ← σ.node (.exec x)
  let i ← nd.x
  match i.life with
  | .ending o =>
    if nd.box.pout = [] ∧ nd.box.pin = [] ∧ nd.box.inbox.all (·.ref == none) then some (σ.doFinish x i o v)
    else none
  | _ => none

def nativeEnd (σ : S) (x : ExecId) (o : Outcome) (v : Option String) : Option S := do
  let i ← σ.xi x
  if i.kind = .native ∧ i.life.isEnded = false then some (σ.closeSubtree x o v) else none

/-! ## Soundness: every kernel operation is a step of the verified model -/

theorem findEv_mem {b : Box String} {i : EvId} {e : Event String} (h : findEv b i = some e) : e ∈ b.inbox :=
  List.mem_of_find?_eq_some h

theorem join_step {σ σ' : S} {n : Nat} (h : join σ n = some σ') : Step σ σ' := by
  unfold join at h; split at h
  · next hn => cases h; exact Step.join σ n hn
  · cases h

theorem reflect_step {σ σ' : S} {p : Principal} {i : EvId} (h : reflect σ p i = some σ') : Step σ σ' := by
  unfold reflect at h
  cases hb : σ.box p with
  | none => simp [hb] at h
  | some b =>
    cases he : findEv b i with
    | none => simp [hb, he] at h
    | some e =>
      simp only [hb, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next o u hk ha =>
        split at h
        · next hg => cases h; exact Step.reflect σ p e u o b hg.1 hb (findEv_mem he) hk ha hg.2
        · cases h
      · cases h

theorem observe_step {σ σ' : S} {p : Principal} {i : EvId} (h : observe σ p i = some σ') : Step σ σ' := by
  unfold observe at h
  cases hb : σ.box p with
  | none => simp [hb] at h
  | some b =>
    cases he : findEv b i with
    | none => simp [hb, he] at h
    | some e =>
      simp only [hb, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next u hk ha =>
        split at h
        · next hg => cases h; exact Step.observe σ p e u b hg.1 hb (findEv_mem he) hk ha hg.2
        · cases h
      · cases h

theorem admit_step {σ σ' : S} {p : Principal} {i : EvId} (h : admit σ p i = some σ') : Step σ σ' := by
  unfold admit at h
  cases hb : σ.box p with
  | none => simp [hb] at h
  | some b =>
    cases he : findEv b i with
    | none => simp [hb, he] at h
    | some e =>
      simp only [hb, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next hg => cases h; exact Step.admit σ p e b hg.1 hb (findEv_mem he) hg.2
      · cases h

theorem forwardQ_step {σ σ' : S} {p t : Principal} {i : EvId} (h : forwardQ σ p i t = some σ') : Step σ σ' := by
  unfold forwardQ at h
  cases hb : σ.box p with
  | none => simp [hb] at h
  | some b =>
    cases he : findEv b i with
    | none => simp [hb, he] at h
    | some e =>
      simp only [hb, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next u hr =>
        split at h
        · next hg => cases h; exact Step.forwardQ σ p e u t b hg.1 hb (findEv_mem he) hg.2.1 hr hg.2.2.1 hg.2.2.2
        · cases h
      · cases h

theorem resolveQ_step {σ σ' : S} {p : Principal} {i : EvId} {o : Outcome} (h : resolveQ σ p i o = some σ') :
    Step σ σ' := by
  unfold resolveQ at h
  cases hb : σ.box p with
  | none => simp [hb] at h
  | some b =>
    cases he : findEv b i with
    | none => simp [hb, he] at h
    | some e =>
      simp only [hb, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next u hr =>
        split at h
        · next hg => cases h; exact Step.resolveQ σ p e u o b hg.1 hb (findEv_mem he) hg.2 hr
        · cases h
      · cases h

theorem finish_step {σ σ' : S} {x : ExecId} {v : Option String} (h : finish σ x v = some σ') : Step σ σ' := by
  unfold finish at h
  cases hn : σ.node (.exec x) with
  | none => simp [hn] at h
  | some nd =>
    cases hi : nd.x with
    | none => simp [hn, hi] at h
    | some i =>
      simp only [hn, hi, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next o hl =>
        split at h
        · next hg =>
          cases h
          refine Step.finish σ x nd i o v hn hi hl hg.1 hg.2.1 (fun e he => ?_)
          have := List.all_eq_true.mp hg.2.2 e he
          simpa using this
        · cases h
      · cases h

theorem nativeEnd_step {σ σ' : S} {x : ExecId} {o : Outcome} {v : Option String} (h : nativeEnd σ x o v = some σ') :
    Step σ σ' := by
  unfold nativeEnd at h
  cases hi : σ.xi x with
  | none => simp [hi] at h
  | some i =>
    simp only [hi, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · next hg => cases h; exact Step.nativeEnd σ x i o v hi hg.1 hg.2
    · cases h

theorem control_step {σ σ' : S} {x : ExecId} {i : EvId} (h : control σ x i = some σ') : Step σ σ' := by
  unfold control at h
  cases hn : σ.node (.exec x) with
  | none => simp [hn] at h
  | some nd =>
    cases hx : nd.x with
    | none => simp [hn, hx] at h
    | some xi =>
      cases he : findEv nd.box i with
      | none => simp [hn, hx, he] at h
      | some e =>
        simp only [hn, hx, he, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · next c hk =>
          split at h
          · next l hl => cases h; exact Step.control σ x nd xi e c l hn hx (findEv_mem he) hk hl
          · cases h
        · cases h

end Entelia.Kernel
