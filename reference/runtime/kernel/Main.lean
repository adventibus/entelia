import KernelLib

/-!
# entelia-kernel: JSON lines over stdio

Each input line is one command; each output line is `{"ok": true, ...}` or `{"ok": false, "refused": ...}`. The
state lives in this process; the driver journals accepted commands and replays them after a simulated crash.
Encodings follow `spec/types/types.md`; values (bodies) are canonical JSON text carried as strings.
-/

open Lean Entelia.Model Entelia.Kernel

/-! ## Encoding -/

def jPrincipal : Principal → Json
  | .user n => Json.mkObj [("user", n)]
  | .exec e => Json.mkObj [("exec", Json.mkObj [("user", e.user), ("path", toJson e.path)])]

def jIx (u : IxId) : Json := Json.mkObj [("owner", jPrincipal u.owner), ("n", u.n)]

def jOutcome : Outcome → Json
  | .ok => "ok" | .failed => "failed" | .cancelled => "cancelled" | .rejected => "rejected"

def jEvId : EvId → Json
  | .msg n => Json.mkObj [("msg", n)]
  | .comp u => Json.mkObj [("comp", jIx u)]

def jKind : Kind → Json
  | .message => "message"
  | .observation => "observation"
  | .completion o => Json.mkObj [("completion", jOutcome o)]
  | .control c => Json.mkObj [("control", match c with | .stop => "stop" | .cont => "cont" | .term => "term")]

def jOpt {α} (f : α → Json) : Option α → Json
  | some a => f a
  | none => Json.null

def jEvent (e : Event String) : Json :=
  Json.mkObj [("id", jEvId e.id), ("kind", jKind e.kind), ("sender", jPrincipal e.sender),
    ("about", jOpt jIx e.about), ("ref", jOpt jIx e.ref), ("body", jOpt (fun s => (s : Json)) e.body)]

def jLife : Life → Json
  | .active => "active" | .stopped => "stopped"
  | .ending o => Json.mkObj [("ending", jOutcome o)]
  | .ended o => Json.mkObj [("ended", jOutcome o)]

def jEStat : EStat String → Json
  | .live d => Json.mkObj [("live", jOpt (fun s => (s : Json)) d)]
  | .ready o v => Json.mkObj [("ready", Json.mkObj [("outcome", jOutcome o), ("value", jOpt (fun s => (s : Json)) v)])]

def jRight : Right → Json | .msg => "msg" | .ctl => "ctl"

/-! ## Decoding -/

def gNat (j : Json) (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
def gStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

def dPrincipal (j : Json) : Except String Principal :=
  match j.getObjVal? "user" with
  | .ok u => do return .user (← u.getNat?)
  | .error _ => do
    let e ← j.getObjVal? "exec"
    let path ← (← e.getObjVal? "path").getArr?
    return .exec ⟨← gNat e "user", (← path.toList.mapM (·.getNat?))⟩

def dExec (j : Json) : Except String ExecId := do
  let path ← (← j.getObjVal? "path").getArr?
  return ⟨← gNat j "user", (← path.toList.mapM (·.getNat?))⟩

def dIx (j : Json) : Except String IxId := do return ⟨← dPrincipal (← j.getObjVal? "owner"), ← gNat j "n"⟩

def dOutcome : String → Except String Outcome
  | "ok" => .ok .ok | "failed" => .ok .failed | "cancelled" => .ok .cancelled | "rejected" => .ok .rejected
  | s => .error s!"outcome {s}"

def dEvId (j : Json) : Except String EvId :=
  match j.getObjVal? "msg" with
  | .ok n => do return .msg (← n.getNat?)
  | .error _ => do return .comp (← dIx (← j.getObjVal? "comp"))

def dBody (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def dControl : String → Except String Control
  | "stop" => .ok .stop | "cont" => .ok .cont | "term" => .ok .term | s => .error s!"control {s}"

def dReq (j : Json) : Except String (Req String) := do
  let op ← gStr j "op"
  match op with
  | "ask" => return .ask (← dPrincipal (← j.getObjVal? "to")) (dBody j "body")
  | "spawn" =>
    let k ← match (← gStr j "kind") with
      | "native" => pure XKind.native | "agent" => pure XKind.agent | s => throw s!"kind {s}"
    return .spawn k (dBody j "intent")
  | "send" =>
    let to ← dPrincipal (← j.getObjVal? "to")
    match j.getObjVal? "control" with
    | .ok (.str c) => return .send to (.control (← dControl c)) none .ctl
    | _ => return .send to .message (dBody j "body") .msg
  | "grant" =>
    let r ← match (← gStr j "right") with
      | "msg" => pure Right.msg | "ctl" => pure Right.ctl | s => throw s!"right {s}"
    return .grant (← dPrincipal (← j.getObjVal? "holder")) (← dPrincipal (← j.getObjVal? "to")) r
  | "forward" => return .forward (← dIx (← j.getObjVal? "ref")) (← dPrincipal (← j.getObjVal? "to"))
  | "resolve" => return .resolve (← dIx (← j.getObjVal? "ref")) (← dOutcome (← gStr j "outcome")) (dBody j "value")
  | "emit" => return .emit (← dIx (← j.getObjVal? "ref")) (dBody j "body")
  | "consume" => return .consume (← dIx (← j.getObjVal? "ref"))
  | "kill" => return .kill (← dExec (← j.getObjVal? "exec"))
  | "withdraw" => return .withdraw (← dIx (← j.getObjVal? "ref"))
  | "beginEnd" => return .beginEnd (← dOutcome (← gStr j "outcome"))
  | s => throw s!"unknown request {s}"

/-! ## Views -/

def boxJson (σ : S) (p : Principal) : Json :=
  match σ.box p with
  | some b => Json.mkObj [("inbox", Json.arr (b.inbox.map jEvent).toArray),
                          ("pin", Json.arr (b.pin.map jIx).toArray),
                          ("pout", Json.arr (b.pout.map (fun x => Json.arr #[jIx x.1, jEStat x.2])).toArray)]
  | none => Json.null

def execJson (σ : S) (x : ExecId) : Json :=
  match σ.xi x with
  | some i => Json.mkObj [("id", jPrincipal (.exec x)), ("kind", if i.kind == .agent then "agent" else "native"),
      ("life", jLife i.life), ("next", σ.ctr (.exec x)), ("box", boxJson σ (.exec x)),
      ("rights", Json.arr ((σ.rightsOf x).map (fun g => Json.arr #[jPrincipal g.1, jRight g.2])).toArray),
      ("intent", jOpt (fun s => (s : Json)) (σ.intent x))]
  | none => Json.null

def dump (σ : S) (users : List Nat) : Json :=
  Json.mkObj [("execs", Json.arr (σ.execs.map (execJson σ)).toArray),
              ("users", Json.arr (users.map (fun (n : Nat) => Json.mkObj [("user", n), ("next", σ.ctr (.user n)),
                                                                   ("box", boxJson σ (.user n))])).toArray),
              ("fin", Json.arr (σ.fin.map jIx).toArray)]

/-! ## Commands -/

def step (σ : S) (users : List Nat) (j : Json) : Except String (S × List Nat × Json) := do
  let cmd ← gStr j "cmd"
  let ok (σ' : Option S) (us := users) : Except String (S × List Nat × Json) :=
    match σ' with
    | some s => .ok (s, us, Json.mkObj [("ok", true)])
    | none => .ok (σ, users, Json.mkObj [("ok", false), ("refused", cmd)])
  match cmd with
  | "join" => let n ← gNat j "user"; ok (join σ n) (users ++ [n])
  | "req" =>
    let p ← dPrincipal (← j.getObjVal? "actor")
    let r ← dReq (← j.getObjVal? "req")
    match p with
    | .exec x => ok (σ.applyReq x r)
    | .user _ => ok (applyReqU σ p r)
  | "batch" =>
    let x ← dExec (← j.getObjVal? "exec")
    let rs ← (← (← j.getObjVal? "reqs").getArr?).toList.mapM dReq
    ok (σ.applyReqs x rs)
  | "reflect" => ok (reflect σ (← dPrincipal (← j.getObjVal? "at")) (← dEvId (← j.getObjVal? "event")))
  | "observe" => ok (observe σ (← dPrincipal (← j.getObjVal? "at")) (← dEvId (← j.getObjVal? "event")))
  | "admit" => ok (admit σ (← dPrincipal (← j.getObjVal? "at")) (← dEvId (← j.getObjVal? "event")))
  | "forwardQ" => ok (forwardQ σ (← dPrincipal (← j.getObjVal? "at")) (← dEvId (← j.getObjVal? "event"))
                   (← dPrincipal (← j.getObjVal? "to")))
  | "resolveQ" => ok (resolveQ σ (← dPrincipal (← j.getObjVal? "at")) (← dEvId (← j.getObjVal? "event"))
                   (← dOutcome (← gStr j "outcome")))
  | "ignore" => ok (ignoreMsg σ (← dPrincipal (← j.getObjVal? "at")) (← dEvId (← j.getObjVal? "event")))
  | "control" => ok (control σ (← dExec (← j.getObjVal? "exec")) (← dEvId (← j.getObjVal? "event")))
  | "finish" => ok (finish σ (← dExec (← j.getObjVal? "exec")) (dBody j "value"))
  | "nativeEnd" => ok (nativeEnd σ (← dExec (← j.getObjVal? "exec")) (← dOutcome (← gStr j "outcome"))
                    (dBody j "value"))
  | "dump" => .ok (σ, users, Json.mkObj [("ok", true), ("state", dump σ users)])
  | s => throw s!"unknown command {s}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (σ : S) (users : List Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let out : S × List Nat × Json :=
    match Json.parse line with
    | .error e => (σ, users, Json.mkObj [("ok", false), ("error", e)])
    | .ok j => match step σ users j with
      | .ok r => r
      | .error e => (σ, users, Json.mkObj [("ok", false), ("error", e)])
  stdout.putStrLn out.2.2.compress
  stdout.flush
  loop stdin stdout out.1 out.2.1

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) Sys.init []
