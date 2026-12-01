/- Executable checks of the v2.4 execution model (Entelia.Model): a full request–answer–end run across a user, an
   agent and a native worker, and refusals. `#guard` fails the build. Not a module, so `#guard` can evaluate. -/
import Entelia.Model.Durability
import Entelia.Model.Progress
import Entelia.Model.Liveness

namespace Entelia.ModelChecks
open Entelia.Model

abbrev S := Sys Nat

def inboxOf (σ : S) (p : Principal) : List (Event Nat) :=
  match σ.box p with
  | some b => b.inbox
  | none => []

def pinOf (σ : S) (p : Principal) : List IxId :=
  match σ.box p with
  | some b => b.pin
  | none => []

def poutOf (σ : S) (p : Principal) : List (IxId × EStat Nat) :=
  match σ.box p with
  | some b => b.pout
  | none => []

def lifeOf (σ : S) (x : ExecId) : Option Life := (σ.xi x).map (·.life)

def firstEv (σ : S) (p : Principal) : Event Nat :=
  match inboxOf σ p with
  | e :: _ => e
  | [] => ⟨.msg 999, .message, .user 999, none, none, none⟩

def usr : Principal := .user 0
def ag : ExecId := ⟨0, [0]⟩          -- the agent the user creates
def wk : ExecId := ⟨0, [0, 0]⟩       -- the native worker the agent creates
def A : Principal := .exec ag
def W : Principal := .exec wk

/-! A normal run. -/
def s0 : S := Sys.init
def s1 : S := { s0 with node := upd s0.node usr (some ⟨Box.empty, none⟩) }   -- join
#guard s1.active usr
def s2 : S := s1.doSpawn usr .agent none                                    -- the user creates the agent
#guard s2.execs == [ag]
#guard (s2.xi ag).map (·.holdsOwn) == some true
#guard poutOf s2 usr == [(⟨usr, 0⟩, .live none)]
#guard ag.creation == ⟨usr, 0⟩
#guard s2.active A
def s3 : S := s2.doSpawn A .native none                                     -- the agent creates a worker
#guard s3.execs == [ag, wk]
#guard wk.parent == A
#guard s3.can W A .msg                                                 -- the worker may message its requester
#guard s3.can A W .ctl                                                 -- the agent controls its worker
#guard !s3.can W usr .msg                                              -- but not the user
#guard s3.receives A
def s4 : S := s3.doAsk W A (some 7)                                    -- the worker asks the agent a question
def q : IxId := ⟨W, 0⟩
#guard poutOf s4 W == [(q, .live none)]
#guard (inboxOf s4 A).map (·.ref) == [some q]
def e4 : Event Nat := firstEv s4 A
def s5 : S := s4.doAdmit A e4                                          -- the agent takes the question in
#guard pinOf s5 A == [q]
#guard inboxOf s5 A == []
def s6 : S := s5.doResolve A q .ok (some 42)                           -- and answers it
#guard pinOf s6 A == []
#guard (inboxOf s6 W).map (·.id) == [.comp q]
def s7 : S := s6.doReflect W (firstEv s6 W) q .ok                      -- the worker reflects the answer
#guard poutOf s7 W == [(q, .ready .ok (some 42))]
def s8 : S := s7.doConsume W q                                         -- and consumes it
#guard poutOf s8 W == []
#guard s8.fin.contains q
def s9 : S := s8.closeSubtree wk .ok (some 7)                             -- the worker ends with Ok and value 7 (M1)
#guard lifeOf s9 wk == some (.ended .ok)
#guard (inboxOf s9 A).map (·.id) == [.comp ⟨A, 0⟩]                     -- the agent gets its creation completion
#guard (inboxOf s9 A).map (·.body) == [some 7]                          -- carrying the end value
#guard s9.res ⟨A, 0⟩ == some (.ok, some 7)
def s10 : S := s9.doReflect A (firstEv s9 A) ⟨A, 0⟩ .ok
def s11 : S := s10.doConsume A ⟨A, 0⟩
#guard poutOf s11 A == []
def nA : Node Nat := (s11.node A).getD ⟨Box.empty, none⟩
def iA : XInfo := (s11.xi ag).getD ⟨.agent, .active, false⟩
def s12 : S := s11.doBeginEnd ag nA iA .ok
def iA' : XInfo := (s12.xi ag).getD ⟨.agent, .active, false⟩
#guard iA'.life == .ending .ok && poutOf s12 A == [] && pinOf s12 A == []
def s13 : S := s12.doFinish ag iA' .ok (some 99)                       -- the orderly end, with value 99 (M1)
#guard lifeOf s13 ag == some (.ended .ok)
#guard (inboxOf s13 usr).map (·.id) == [.comp ⟨usr, 0⟩]
#guard (inboxOf s13 usr).map (·.body) == [some 99]                      -- the creator receives (Ok, 99)
def s14 : S := (s13.doReflect usr (firstEv s13 usr) ⟨usr, 0⟩ .ok).doConsume usr ⟨usr, 0⟩
#guard poutOf s14 usr == []
#guard [⟨usr, 0⟩, ⟨A, 0⟩, q].all (s14.fin.contains ·)

/-! Refusals: no authority, ended targets, a stopped requester. -/
#guard !s14.receives A                                                 -- the agent has ended
#guard !s14.can usr A .ctl                                             -- its creation EffectRef is gone
def t1 : S := s3.doSend A W (.control .stop) none                      -- STOP the worker
#guard (inboxOf t1 W).map (·.kind) == [.control .stop]

/-! KILL: the user kills the agent while the worker's question is open. -/
def k0 : S := s4                                                       -- the question is queued at the agent
#guard s4.can usr A .ctl
def k1 : S := k0.closeSubtree ag .cancelled none
#guard lifeOf k1 ag == some (.ended .cancelled)
#guard lifeOf k1 wk == some (.ended .cancelled)
#guard (inboxOf k1 usr).map (·.id) == [.comp ⟨usr, 0⟩]                 -- the user learns the agent was cancelled
#guard [⟨A, 0⟩, q].all (k1.fin.contains ·)                             -- the subtree's requests are finished

/-! ## Non-vacuity: the normal run is reachable through `Step`, rule by rule -/

def bx (σ : S) (p : Principal) : Box Nat := (σ.box p).getD Box.empty
def s14a : S := s13.doReflect usr (firstEv s13 usr) ⟨usr, 0⟩ .ok

theorem run_reachable : Reach Sys.init s14 := by
  have r1 : Reach Sys.init s1 := Reach.tail (Reach.refl _) (Step.join s0 0 rfl)
  have r2 : Reach Sys.init s2 := Reach.tail r1 (Step.spawn s1 usr .agent none rfl)
  have r3 : Reach Sys.init s3 := Reach.tail r2 (Step.spawn s2 A .native none rfl)
  have r4 : Reach Sys.init s4 := Reach.tail r3 (Step.ask s3 W A (some 7) rfl rfl rfl)
  have r5 : Reach Sys.init s5 := Reach.tail r4 (Step.admit s4 A e4 (bx s4 A) rfl rfl (by decide) rfl)
  have r6 : Reach Sys.init s6 := Reach.tail r5 (Step.resolve s5 A q .ok (some 42) (bx s5 A) rfl rfl (by decide))
  have r7 : Reach Sys.init s7 :=
    Reach.tail r6 (Step.reflect s6 W (firstEv s6 W) q .ok (bx s6 W) rfl rfl (by decide) rfl rfl rfl)
  have r8 : Reach Sys.init s8 := Reach.tail r7 (Step.consume s7 W q .ok (some 42) (bx s7 W) rfl rfl (by decide))
  have r9 : Reach Sys.init s9 :=
    Reach.tail r8 (Step.nativeEnd s8 wk ⟨.native, .active, true⟩ .ok (some 7) rfl rfl rfl)
  have r10 : Reach Sys.init s10 :=
    Reach.tail r9 (Step.reflect s9 A (firstEv s9 A) ⟨A, 0⟩ .ok (bx s9 A) rfl rfl (by decide) rfl rfl rfl)
  have r11 : Reach Sys.init s11 := Reach.tail r10 (Step.consume s10 A ⟨A, 0⟩ .ok (some 7) (bx s10 A) rfl rfl (by decide))
  have r12 : Reach Sys.init s12 := Reach.tail r11 (Step.beginEnd s11 ag nA iA .ok rfl rfl rfl)
  have r13 : Reach Sys.init s13 :=
    Reach.tail r12 (Step.finish s12 ag ((s12.node A).getD ⟨Box.empty, none⟩) iA' .ok (some 99) rfl rfl rfl rfl rfl (by decide))
  have r14a : Reach Sys.init s14a :=
    Reach.tail r13 (Step.reflect s13 usr (firstEv s13 usr) ⟨usr, 0⟩ .ok (bx s13 usr) rfl rfl (by decide) rfl rfl rfl)
  exact Reach.tail r14a (Step.consume s14a usr ⟨usr, 0⟩ .ok (some 99) (bx s14a usr) rfl rfl (by decide))

/-- The global invariant holds at the end of the normal run (an instance of T1, so the invariant is not vacuous on
    the states the rules reach). -/
theorem run_valid : Inv s14 := structural_validity run_reachable

/-- The full global invariant (structure and causal integrity) holds on the concrete run. -/
theorem run_globalInv : GlobalInv s14 := global_validity_full run_reachable

/-- KILL is reachable too: the user kills the agent while the worker's question is queued. -/
theorem kill_reachable : Reach Sys.init k1 := by
  have r1 : Reach Sys.init s1 := Reach.tail (Reach.refl _) (Step.join s0 0 rfl)
  have r2 : Reach Sys.init s2 := Reach.tail r1 (Step.spawn s1 usr .agent none rfl)
  have r3 : Reach Sys.init s3 := Reach.tail r2 (Step.spawn s2 A .native none rfl)
  have r4 : Reach Sys.init s4 := Reach.tail r3 (Step.ask s3 W A (some 7) rfl rfl rfl)
  exact Reach.tail r4 (Step.kill s4 usr ag rfl rfl rfl)

/-! ## Non-vacuity: a second run that uses every remaining rule

  From `s3` (user → agent → worker): the agent creates a second worker `W2`, which ends at once, so the three refusal
  rules have a target that no longer receives. Then a grant delegates the user's message right to the worker, a plain
  message is ignored, the worker's question to the user is forwarded from the queue, taken in, emitted on, observed,
  refused onward to the ended worker, forwarded back, resolved from the queue by the engine, reflected, and finally the
  agent stops the worker with a control. -/

def pick (σ : S) (p : Principal) (f : Event Nat → Bool) : Event Nat :=
  ((inboxOf σ p).find? f).getD ⟨.msg 999, .message, .user 999, none, none, none⟩
def isMsg (e : Event Nat) : Bool := e.kind == .message
def isObs (e : Event Nat) : Bool := e.kind == .observation
def isComp (e : Event Nat) : Bool := match e.kind with | .completion _ => true | _ => false
def isCtl (e : Event Nat) : Bool := match e.kind with | .control _ => true | _ => false

def w2 : ExecId := ⟨0, [0, 1]⟩
def W2 : Principal := .exec w2

def h1 : S := s3.doSpawn A .native none                                     -- a second worker
#guard h1.execs == [ag, wk, w2]
def h2 : S := h1.closeSubtree w2 .ok none                                   -- which ends at once
#guard !h2.receives W2 && h2.can A W2 .msg                             -- the agent may still address it
def g1 : S := h2.doGrant A W usr .msg                                  -- the agent delegates "message the user" to W
#guard g1.can W usr .msg
def g2 : S := g1.doSend W A .message (some 1)                          -- a plain message, no EventRef
def g3 : S := g2.doIgnore A (pick g2 A isMsg)                          -- dropped: it carries no obligation
#guard (inboxOf g3 A).all (fun e => !isMsg e)
def q2 : IxId := g3.fresh W
def g4 : S := g3.doAsk W usr (some 7)                                  -- the worker asks the user (delegated right)
def g5 : S := g4.doForwardQ usr (pick g4 usr isMsg) A                  -- the user forwards it, unread, to the agent
#guard (inboxOf g5 A).any (fun e => e.ref == some q2)
def g6 : S := g5.doAdmit A (pick g5 A isMsg)                           -- the agent takes it in
#guard pinOf g6 A == [q2]
def g7 : S := g6.doEmit A q2 (some 3)                                  -- and reports progress on it
def g8 : S := g7.doObserve W (pick g7 W isObs) q2                      -- the worker sees the progress
#guard poutOf g8 W == [(q2, .live (some 3))]
def f1 : S := g8.doFail A                                              -- ask W2: it has ended (askFail)
def f2 : S := f1.doFail A                                              -- control W2 (sendFail)
def f3 : S := f2.doFail A                                              -- forward q2 to W2 (forwardFail): q2 stays
#guard pinOf f3 A == [q2]
#guard ((poutOf f3 A).filter (fun x => x.2 == EStat.ready .failed none)).length == 3
def g9 : S := f3.doForward A q2 usr                                    -- the agent forwards it back to the user
def g10 : S := g9.doResolveQ usr (pick g9 usr isMsg) q2 .ok            -- the engine resolves it from the queue
#guard (inboxOf g10 W).any (fun e => e.id == .comp q2)
def g11 : S := g10.doReflect W (pick g10 W isComp) q2 .ok
#guard poutOf g11 W == [(q2, .ready .ok none)]
def g12 : S := g11.doSend A W (.control .stop) none                    -- the agent stops the worker
def nW : Node Nat := (g12.node W).getD ⟨Box.empty, none⟩
def iW : XInfo := (g12.xi wk).getD ⟨.native, .active, false⟩
def g13 : S := g12.doControl wk nW iW (pick g12 W isCtl) .stopped
#guard lifeOf g13 wk == some .stopped

theorem run2_reachable : Reach Sys.init g13 := by
  have r1 : Reach Sys.init s1 := Reach.tail (Reach.refl _) (Step.join s0 0 rfl)
  have r2 : Reach Sys.init s2 := Reach.tail r1 (Step.spawn s1 usr .agent none rfl)
  have r3 : Reach Sys.init s3 := Reach.tail r2 (Step.spawn s2 A .native none rfl)
  have r4 : Reach Sys.init h1 := Reach.tail r3 (Step.spawn s3 A .native none rfl)
  have r5 : Reach Sys.init h2 := Reach.tail r4 (Step.nativeEnd h1 w2 ⟨.native, .active, true⟩ .ok none rfl rfl rfl)
  have r6 : Reach Sys.init g1 := Reach.tail r5 (Step.grant h2 A W usr .msg rfl rfl)
  have r7 : Reach Sys.init g2 := Reach.tail r6 (Step.send g1 W A .message (some 1) .msg (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl)
  have r8 : Reach Sys.init g3 :=
    Reach.tail r7 (Step.ignore g2 A (pick g2 A isMsg) (bx g2 A) rfl rfl (by decide) (Or.inl ⟨rfl, rfl⟩))
  have r9 : Reach Sys.init g4 := Reach.tail r8 (Step.ask g3 W usr (some 7) rfl rfl rfl)
  have r10 : Reach Sys.init g5 :=
    Reach.tail r9 (Step.forwardQ g4 usr (pick g4 usr isMsg) q2 A (bx g4 usr) rfl rfl (by decide) rfl rfl rfl rfl)
  have r11 : Reach Sys.init g6 := Reach.tail r10 (Step.admit g5 A (pick g5 A isMsg) (bx g5 A) rfl rfl (by decide) rfl)
  have r12 : Reach Sys.init g7 := Reach.tail r11 (Step.emit g6 A q2 (some 3) (bx g6 A) rfl rfl (Or.inl (by decide)) rfl)
  have r13 : Reach Sys.init g8 :=
    Reach.tail r12 (Step.observe g7 W (pick g7 W isObs) q2 (bx g7 W) rfl rfl (by decide) rfl rfl rfl)
  have r14 : Reach Sys.init f1 := Reach.tail r13 (Step.askFail g8 A W2 rfl rfl rfl)
  have r15 : Reach Sys.init f2 := Reach.tail r14 (Step.sendFail f1 A W2 .ctl rfl rfl rfl)
  have r16 : Reach Sys.init f3 := Reach.tail r15 (Step.forwardFail f2 A q2 W2 (bx f2 A) rfl rfl (by decide) rfl rfl)
  have r17 : Reach Sys.init g9 := Reach.tail r16 (Step.forward f3 A q2 usr (bx f3 A) rfl rfl (by decide) rfl rfl)
  have r18 : Reach Sys.init g10 :=
    Reach.tail r17 (Step.resolveQ g9 usr (pick g9 usr isMsg) q2 .ok (bx g9 usr) rfl rfl (by decide) rfl rfl)
  have r19 : Reach Sys.init g11 :=
    Reach.tail r18 (Step.reflect g10 W (pick g10 W isComp) q2 .ok (bx g10 W) rfl rfl (by decide) rfl rfl rfl)
  have r20 : Reach Sys.init g12 :=
    Reach.tail r19 (Step.send g11 A W (.control .stop) none .ctl (Or.inr ⟨.stop, rfl, rfl⟩) rfl rfl rfl)
  exact Reach.tail r20 (Step.control g12 wk nW iW (pick g12 W isCtl) .stop .stopped rfl rfl (by decide) rfl rfl)

/-- The full global invariant holds at the end of the second run. Together with `run_globalInv` and `kill_reachable`,
    every one of the 23 rules fires on a reachable state. -/
theorem run2_globalInv : GlobalInv g13 := global_validity_full run2_reachable

/-! ## Non-vacuity of the agent model

  A small agent program: from business state 0 its transition moves to 1 and requests a native worker; at 1 it rests.
  The engine handles every business message on the handling subgraph: `h_e` sets D to 2, `t_H` counts D down to 0
  (measure D), and Return restores S. -/

theorem notAgent_user (σ : S) (n : Nat) : NotAgent σ (.user n) := fun _ h => by cases h

theorem notAgent_of_xi {σ : S} {x : ExecId} {i : XInfo} (hi : σ.xi x = some i) (hk : i.kind = .native) :
    NotAgent σ (.exec x) := by
  rintro y hy ⟨j, hj, hjk⟩
  cases hy; rw [hi] at hj; cases hj; rw [hk] at hjk; cases hjk

def tH0 (c : Ctx Nat Nat) : Option (Ctx Nat Nat × List (Req Nat)) :=
  if c.d > 0 then some (⟨c.s, c.d - 1⟩, []) else none

theorem tH0_dec (c c' : Ctx Nat Nat) (rs : List (Req Nat)) (h : tH0 c = some (c', rs)) : c'.d < c.d := by
  unfold tH0 at h; split at h
  · cases h; simp only; omega
  · cases h

def prog : Program Nat Nat Nat where
  init := ⟨0, 0⟩
  t := fun v => if v.ctx.s = 0 then (⟨1, v.ctx.d⟩, [.spawn .native none]) else (v.ctx, [])
  Rt := fun a b => b = a + 1
  Rh := fun _ _ => False
  declared := fun _ => false
  accepts := fun _ _ => false
  h := fun _ v => v.ctx
  engineHandled := fun e => e.kind == .message
  hE := fun _ v => ⟨v.ctx.s, 2⟩
  tH := tH0
  μ := fun c => c.d
  dec := tH0_dec

theorem prog_phi_nil (e : Event Nat) (v : View Nat Nat Nat) : (prog.Phi e v).2 = [] :=
  prog.runH_reqs_nil (fun c c' rs h => by
    show rs = []; unfold prog tH0 at h; simp only at h; split at h
    · cases h; rfl
    · cases h) _

abbrev AS := AState Nat Nat Nat
def a0 : AS := AState.init
def a1 : AS := ⟨s1, a0.ctx, a0.rev⟩                                     -- the user joins (a protocol step)
def a2 : AS := ⟨s2, a0.ctx, a0.rev⟩                                     -- and creates the agent (its own request)
def a3 : AS := ⟨s2, upd a0.ctx ag (some prog.init), a0.rev⟩             -- which gets its initial context
def v3 : View Nat Nat Nat := ⟨ag, .active, prog.init, [], [], 0, [(usr, .msg)]⟩        -- what its transition sees
def a4 : AS := ⟨s3, upd a3.ctx ag (some (prog.t v3).1), upd a3.rev ag (a3.rev ag + 1)⟩   -- it commits
def a5 : AS := ⟨s4, a4.ctx, a4.rev⟩                                     -- the worker asks the agent
def v5 : View Nat Nat Nat := ⟨ag, .active, ⟨1, 0⟩, [], [(⟨A, 0⟩, .live none)], 1, [(usr, .msg)]⟩
def a6 : AS := ⟨s5, upd a5.ctx ag (some (prog.Phi e4 v5).1), a5.rev⟩    -- the engine handles the question
#guard (prog.Phi e4 v5).1.s == 1 && (prog.Phi e4 v5).1.d == 0 && (prog.Phi e4 v5).2.isEmpty
#guard (prog.runH (prog.hE e4 v5)).2.2 == 2                             -- two handling steps, then Return

theorem a3_view : a3.view ag = some v3 := rfl
theorem v3_not_rest : ¬ prog.Rest v3 := by
  intro h; have := congrArg (·.2) h; simp [prog, v3] at this
theorem commit_a4 : Commit prog ag a3 a4 :=
  Commit.mk a3 v3 s3 ⟨_, rfl, rfl⟩ rfl a3_view v3_not_rest (Or.inr rfl) rfl

theorem agent_run : AReach prog AState.init a6 := by
  have r1 : AReach prog a0 a1 :=
    AReach.tail (AReach.refl _) (AgentStep.internal _ _ (Internal.proto a0 s1 (ProtoStep.join s0 0 rfl)))
  have r2 : AReach prog a0 a2 :=
    AReach.tail r1 (AgentStep.actor a1 usr 0 s2 ⟨(notAgent_user _ 0), rfl, ActorStep.spawn s1 .agent none rfl⟩)
  have r3 : AReach prog a0 a3 := AReach.tail r2 (AgentStep.internal _ _ (Internal.start a2 ag ⟨_, rfl, rfl⟩ rfl))
  have r4 : AReach prog a0 a4 := AReach.tail r3 (AgentStep.internal _ _ (Internal.commit ag a3 a4 commit_a4))
  have r5 : AReach prog a0 a5 :=
    AReach.tail r4 (AgentStep.actor a4 W 0 s4 ⟨(notAgent_of_xi (i := ⟨.native, .active, true⟩) rfl rfl), rfl, ActorStep.ask s3 A (some 7) rfl rfl rfl⟩)
  exact AReach.tail r5 (AgentStep.internal _ _ (Internal.engineHandle ag a5 a6
    (EngineHandle.mk a5 v5 e4 (bx s4 A) s5 ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl (by decide) rfl
      (by rw [prog_phi_nil]; intro r hr; cases hr) (by rw [prog_phi_nil]; rfl))))

/-- The agent run projects to a valid execution state (T4 → T1 on a concrete program). -/
theorem agent_run_valid : GlobalInv a6.α := agent_global_validity agent_run

/-- After its commit the agent rests: its transition is a fixpoint, and no commit is enabled. -/
theorem agent_rests : prog.Rest v5 := rfl

/-! ## Non-vacuity of asynchronous resume: request → rest → completion → reflect → resume → consume

  An agent asks the user a question and waits. While its EffectRef is Live, its transition rests. The user answers
  (42); the engine reflects the completion, so the agent's view shows a Ready result; the transition resumes on it,
  reads the value into D and consumes the result, in one commit. -/

/-- The first Ready result with outcome Ok in a reference space. -/
def readyOk (l : List (IxId × EStat Nat)) : Option (IxId × Option Nat) :=
  l.findSome? (fun y => match y.2 with | .ready .ok w => some (y.1, w) | _ => none)

def prog2 : Program Nat Nat (Option Nat) where
  init := ⟨0, none⟩
  t := fun v =>
    if v.ctx.s = 0 then (⟨1, none⟩, [.ask usr (some 7)])
    else if v.ctx.s = 1 then
      match readyOk v.pout with
      | some (u, w) => (⟨2, w⟩, [.consume u])
      | none => (v.ctx, [])
    else (v.ctx, [])
  Rt := fun a b => b = a + 1
  Rh := fun _ _ => False
  declared := fun _ => false
  accepts := fun _ _ => false
  h := fun _ v => v.ctx
  engineHandled := fun _ => false
  hE := fun _ v => v.ctx
  tH := fun _ => none
  μ := fun _ => 0
  dec := fun _ _ _ h => by cases h

abbrev BS := AState Nat Nat (Option Nat)
def u0 : IxId := ⟨A, 0⟩                                                  -- the agent's question
def b3 : BS := ⟨s2, upd (fun _ => none) ag (some prog2.init), fun _ => 0⟩  -- the agent has its initial context
def w3 : View Nat Nat (Option Nat) := ⟨ag, .active, prog2.init, [], [], 0, [(usr, .msg)]⟩
def c4 : S := s2.doAsk A usr (some 7)
def b4 : BS := ⟨c4, upd b3.ctx ag (some (prog2.t w3).1), upd b3.rev ag (b3.rev ag + 1)⟩  -- it asks the user
def w4 : View Nat Nat (Option Nat) := ⟨ag, .active, ⟨1, none⟩, [], [(u0, .live none)], 1, [(usr, .msg)]⟩
def eq4 : Event Nat := pick c4 usr isMsg
def c5 : S := c4.doAdmit usr eq4                                         -- the user takes the question in
def c6 : S := c5.doResolve usr u0 .ok (some 42)                          -- and answers 42
def ec6 : Event Nat := pick c6 A isComp
def c7 : S := c6.doReflect A ec6 u0 .ok                                  -- the engine reflects the completion
def b7 : BS := ⟨c7, b4.ctx, b4.rev⟩
def w7 : View Nat Nat (Option Nat) := ⟨ag, .active, ⟨1, none⟩, [], [(u0, .ready .ok (some 42))], 1, [(usr, .msg)]⟩
def c8 : S := c7.doConsume A u0
def b8 : BS := ⟨c8, upd b7.ctx ag (some (prog2.t w7).1), upd b7.rev ag (b7.rev ag + 1)⟩  -- it resumes and consumes
#guard (inboxOf c6 A).map (·.id) == [.comp u0]
#guard poutOf c7 A == [(u0, .ready .ok (some 42))]
#guard poutOf c8 A == [] && c8.fin.contains u0

theorem b4_view : b4.view ag = some w4 := rfl
theorem b7_view : b7.view ag = some w7 := rfl

/-- **While the request is open, the agent rests.** -/
theorem async_rests_while_waiting : prog2.Rest w4 := rfl

/-- **Once the result is reflected, the transition resumes on it**: the view now shows the Ready result, and the
    transition reads the value into D and consumes the result. -/
theorem async_resumes : prog2.t w7 = (⟨2, some 42⟩, [.consume u0]) := rfl

theorem async_run : AReach prog2 AState.init b8 := by
  have r1 : AReach prog2 AState.init ⟨s1, fun _ => none, fun _ => 0⟩ :=
    AReach.tail (AReach.refl _) (AgentStep.internal _ _ (Internal.proto _ s1 (ProtoStep.join s0 0 rfl)))
  have r2 : AReach prog2 AState.init ⟨s2, fun _ => none, fun _ => 0⟩ :=
    AReach.tail r1 (AgentStep.actor _ usr 0 s2 ⟨(notAgent_user _ 0), rfl, ActorStep.spawn s1 .agent none rfl⟩)
  have r3 : AReach prog2 AState.init b3 :=
    AReach.tail r2 (AgentStep.internal _ _ (Internal.start _ ag ⟨_, rfl, rfl⟩ rfl))
  have r4 : AReach prog2 AState.init b4 :=
    AReach.tail r3 (AgentStep.internal _ _ (Internal.commit ag b3 b4
      (Commit.mk b3 w3 c4 ⟨_, rfl, rfl⟩ rfl rfl (by intro h; have := congrArg (·.2) h; simp [prog2, w3] at this)
        (Or.inr rfl) rfl)))
  have r5 : AReach prog2 AState.init ⟨c5, b4.ctx, b4.rev⟩ :=
    AReach.tail r4 (AgentStep.intake b4 usr eq4 (bx c4 usr) (notAgent_user _ 0) rfl rfl (by decide) rfl)
  have r6 : AReach prog2 AState.init ⟨c6, b4.ctx, b4.rev⟩ :=
    AReach.tail r5 (AgentStep.actor _ usr 1 c6 ⟨(notAgent_user _ 0), rfl, ActorStep.resolve c5 u0 .ok (some 42) (bx c5 usr) rfl rfl (by decide)⟩)
  have r7 : AReach prog2 AState.init b7 :=
    AReach.tail r6 (AgentStep.internal _ _ (Internal.proto _ c7
      (ProtoStep.reflect c6 A ec6 u0 .ok (bx c6 A) rfl rfl (by decide) rfl rfl rfl)))
  exact AReach.tail r7 (AgentStep.internal _ _ (Internal.commit ag b7 b8
    (Commit.mk b7 w7 c8 ⟨_, rfl, rfl⟩ rfl b7_view (by intro h; have := congrArg (·.2) h; simp [prog2, w7, readyOk] at this)
      (Or.inr rfl) rfl)))

/-- The asynchronous run is valid, and the agent ends with the answer in its data. -/
theorem async_run_valid : GlobalInv b8.α ∧ b8.ctx ag = some ⟨2, some 42⟩ := ⟨agent_global_validity async_run, rfl⟩

/-! ## Non-vacuity of recovery: a crash between evaluation and commit

  The store commits up to `a3`. The agent's transition is evaluated, the runtime crashes, recovers, re-evaluates and
  commits: the store ends at `a4`, the same state as without the crash. -/

def rt3 : Runtime Nat Nat Nat := ⟨a3, none⟩
def pd : Pending Nat Nat Nat := ⟨ag, 0, v3, prog.t v3⟩
def rtE : Runtime Nat Nat Nat := ⟨a3, some pd⟩

theorem crash_run : RReach prog Runtime.init ⟨a4, none⟩ := by
  have r1 : RReach prog Runtime.init ⟨a1, none⟩ :=
    RReach.tail (RReach.refl _) (RStep.atomic _ a1 (AgentStep.internal _ _ (Internal.proto a0 s1 (ProtoStep.join s0 0 rfl))))
  have r2 : RReach prog Runtime.init ⟨a2, none⟩ :=
    RReach.tail r1 (RStep.atomic _ a2 (AgentStep.actor a1 usr 0 s2 ⟨(notAgent_user _ 0), rfl, ActorStep.spawn s1 .agent none rfl⟩))
  have r3 : RReach prog Runtime.init rt3 :=
    RReach.tail r2 (RStep.atomic _ a3 (AgentStep.internal _ _ (Internal.start a2 ag ⟨_, rfl, rfl⟩ rfl)))
  have r4 : RReach prog Runtime.init rtE := RReach.tail r3 (RStep.eval rt3 ag v3 a3_view)       -- evaluate
  have r5 : RReach prog Runtime.init rtE.crash := RReach.tail r4 (RStep.crash rtE)              -- crash
  have r6 : RReach prog Runtime.init rtE := RReach.tail r5 (RStep.eval rtE.crash ag v3 a3_view)  -- re-evaluate
  exact RReach.tail r6 (RStep.commit rtE pd a4 rfl ⟨rfl, a3_view, commit_a4⟩)                    -- commit

/-- The store after the crash run holds exactly the state of the crash-free run, and it is valid. -/
theorem crash_run_valid : GlobalInv (Runtime.π ⟨a4, none⟩ : AState Nat Nat Nat).α := recovery_preserves_validity crash_run

/-- After the commit, the old proposal is stale for ever, although re-evaluating would give the same proposal. -/
theorem crash_run_no_duplicate : ∀ a', ¬ CommitsPending prog a4 pd a' :=
  stale_after_commit commit_a4 (AReach.refl _) rfl (Nat.le_refl _)

/-! ## Non-vacuity of the concurrent engine (T5)

  The store commits up to `a3`. Worker 0 takes the lease and evaluates the agent's transition, then crashes. Worker 1
  takes the lease (a new epoch), evaluates again and commits by compare-and-swap; the provider then executes the new
  native worker's intent, once. In a second run a message arrives between evaluation and commit: the agent's view is
  unchanged, so the evaluation still commits. In a third, the agent is killed in between: its view changed, so the
  evaluation aborts. -/

abbrev CS := CState Nat Nat Nat
def cc0 : CS := CState.init
def cc1 : CS := { cc0 with store := a1 }
def cc2 : CS := { cc1 with store := a2 }
def cc3 : CS := { cc2 with store := a3 }
def cc4 : CS := { cc3 with lease := upd cc3.lease ag (some (0, cc3.epoch + 1)), epoch := cc3.epoch + 1, workers := upd cc3.workers 0 ⟨cc3.epoch + 1, none⟩ }
def cc5 : CS := { cc4 with workers := upd cc4.workers 0 ⟨(cc4.workers 0).ep, some (ag, cc4.store.rev ag, v3)⟩ }
def cc6 : CS := { cc5 with workers := upd cc5.workers 0 ⟨(cc5.workers 0).ep, none⟩, lease := fun y => if ((cc5.lease y).map (·.1)) = some 0 then none else cc5.lease y }
def cc7 : CS := { cc6 with lease := upd cc6.lease ag (some (1, cc6.epoch + 1)), epoch := cc6.epoch + 1, workers := upd cc6.workers 1 ⟨cc6.epoch + 1, none⟩ }
def cc8 : CS := { cc7 with workers := upd cc7.workers 1 ⟨(cc7.workers 1).ep, some (ag, cc7.store.rev ag, v3)⟩ }
def cc9 : CS := { cc8 with store := a4, workers := upd cc8.workers 1 ⟨(cc8.workers 1).ep, none⟩ }
def cc10 : CS := { cc9 with exec := upd cc9.exec wk (cc9.exec wk + 1) }

theorem cc3_reach : CReach prog CState.init cc3 :=
  CReach.tail (CReach.tail (CReach.tail (CReach.refl _)
    (CStep.store cc0 a1 (AgentStep.internal _ _ (Internal.proto a0 s1 (ProtoStep.join s0 0 rfl)))))
    (CStep.store cc1 a2 (AgentStep.actor a1 usr 0 s2 ⟨notAgent_user _ 0, rfl, ActorStep.spawn s1 .agent none rfl⟩)))
    (CStep.store cc2 a3 (AgentStep.internal _ _ (Internal.start a2 ag ⟨_, rfl, rfl⟩ rfl)))

theorem cc5_reach : CReach prog CState.init cc5 :=
  CReach.tail (CReach.tail cc3_reach (CStep.acquire cc3 0 ag rfl)) (CStep.begin cc4 0 ag v3 rfl rfl a3_view)

theorem conc_run : CReach prog CState.init cc10 := by
  have r6 : CReach prog CState.init cc6 := CReach.tail cc5_reach (CStep.crash cc5 0)           -- worker 0 crashes
  have r7 : CReach prog CState.init cc7 := CReach.tail r6 (CStep.acquire cc6 1 ag rfl)
  have r8 : CReach prog CState.init cc8 := CReach.tail r7 (CStep.begin cc7 1 ag v3 rfl rfl a3_view)
  have r9 : CReach prog CState.init cc9 := CReach.tail r8
    (CStep.commit cc8 cc9 1 ag 0 v3 (CCommit.mk a4 rfl rfl rfl a3_view commit_a4))
  exact CReach.tail r9 (CStep.dispatch cc9 wk ⟨.native, .active, true⟩ rfl rfl rfl rfl)

/-- The concurrent run is valid and safe, and the worker's intent ran once. -/
theorem conc_run_valid : (GlobalInv cc10.store.α ∧ SafeRun Sys.init cc10.store.α) ∧ cc10.exec wk = 1 :=
  ⟨concurrent_validity conc_run, rfl⟩

/-- A message arrives between evaluation and commit: the view is unchanged, the evaluation still commits. -/
def mA : AS := ⟨s2.doSend usr A .message (some 5), a3.ctx, a3.rev⟩
def cm6 : CS := { cc5 with store := mA }
def a4' : AS := ⟨mA.sys.doSpawn A .native none, upd mA.ctx ag (some (prog.t v3).1), upd mA.rev ag (mA.rev ag + 1)⟩
def cm7 : CS := { cm6 with store := a4', workers := upd cm6.workers 0 ⟨(cm6.workers 0).ep, none⟩ }

theorem mA_view : mA.view ag = some v3 := rfl

theorem arrival_keeps_evaluation_run : CReach prog CState.init cm7 := by
  have r6 : CReach prog CState.init cm6 := CReach.tail cc5_reach (CStep.store cc5 _ (AgentStep.actor a3 usr 1 _
    ⟨notAgent_user _ 0, rfl, ActorStep.send s2 A .message (some 5) .msg (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl⟩))
  exact CReach.tail r6 (CStep.commit cm6 cm7 0 ag 0 v3
    (CCommit.mk a4' rfl rfl rfl mA_view (Commit.mk mA v3 _ ⟨_, rfl, rfl⟩ rfl mA_view v3_not_rest (Or.inr rfl) rfl)))

/-- The agent is killed between evaluation and commit: its view changed, so the evaluation aborts. -/
def mK : AS := ⟨s2.closeSubtree ag .cancelled none, a3.ctx, a3.rev⟩
def ck6 : CS := { cc5 with store := mK }
def ck7 : CS := { ck6 with workers := upd ck6.workers 0 ⟨(ck6.workers 0).ep, none⟩ }

theorem mK_view_changed : mK.view ag ≠ some v3 := by
  intro h; have := congrArg (Option.map (·.life)) h; simp [AState.view, mK, Sys.view, v3] at this
  revert this; decide

theorem stale_abort_run : CReach prog CState.init ck7 := by
  have r6 : CReach prog CState.init ck6 := CReach.tail cc5_reach (CStep.store cc5 _ (AgentStep.actor a3 usr 1 _
    ⟨notAgent_user _ 0, rfl, ActorStep.kill s2 ag rfl rfl rfl⟩))
  exact CReach.tail r6 (CStep.abort ck6 0 ag 0 v3 rfl (Or.inr (Or.inr mK_view_changed)))

/-! ## M21: withdrawing a question, and killing an ended target -/

-- The user holds the agent's question u0 in P_in (c5). The agent withdraws it: the engine finds the holder.
#guard (c5.holderOf u0).map (·.1) == some usr
def cw6 : S := (c5.applyReq ag (.withdraw u0)).getD c5
#guard (c5.applyReq ag (.withdraw u0)).isSome
#guard pinOf cw6 usr == []                                              -- the user no longer holds it
#guard cw6.res u0 == some (.cancelled, none)                            -- it resolved Cancelled
#guard (inboxOf cw6 A).any (fun e => e.id == .comp u0)                 -- the agent gets the completion
def cw7 : S := (cw6.doReflect A (pick cw6 A isComp) u0 .cancelled).doConsume A u0
#guard poutOf cw7 A == []                                               -- and consumes it: nothing is left open
-- Withdrawn while still queued (c4): the question stays in the user's queue, without its EventRef.
def cq5 : S := (c4.applyReq ag (.withdraw u0)).getD c4
#guard (c4.applyReq ag (.withdraw u0)).isSome
#guard (inboxOf cq5 usr).any (fun e => isMsg e && e.ref == none)
#guard (inboxOf cq5 usr).all (fun e => e.ref != some u0)
-- Only the requester may withdraw.
#guard (c5.applyReq wk (.withdraw u0)).isNone
-- KILL of a target that has already ended is a no-op (the worker wk has ended in s9).
#guard (s9.applyReq ag (.kill wk)).isSome
#guard ((s9.applyReq ag (.kill wk)).map (fun σ => poutOf σ A)) == some (poutOf s9 A)

end Entelia.ModelChecks
