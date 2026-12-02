---------------------------- MODULE Abstract002 ----------------------------
(***************************************************************************)
(* Entelia 0.0.2 — Abstract Execution & Interaction Kernel (D1.2 / D2)     *)
(*                                                                         *)
(* Models one execution x over bounded interactions 1..MaxIx, covering:    *)
(* - 4-way Phase (Open, Pending, Ready, Finished) + unborn None            *)
(* - Live vs permanent Dead (zero L1 Active/Ending/Ended modes, S14a)      *)
(* - Selectable causality: ObsEv < CompEv per interaction (G-d2-6)         *)
(* - S12 Kill refused on Dead target; 1-step idempotent Collect            *)
(* - S13 Withdraw on Open (cancels) and on Pending (preserves result)      *)
(* - Context-mutating Handler commits (M5 / AF3) + strict monotone rev     *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS
    MaxIx,      \* e.g. 2
    MaxMsg,     \* e.g. 1
    MaxCtx,     \* e.g. 1
    MaxRev      \* e.g. 6

IxIds == 1..MaxIx
Phases == {"None", "Open", "Pending", "Ready", "Finished"}
ResVals == {"None", "Ok", "Cancelled", "Failed"}

VARIABLES
    live,           \* BOOLEAN: x \in L(\Sigma_X)
    phase,          \* [IxIds -> Phases]
    settledRes,     \* [IxIds -> ResVals]: ghost settlement finality
    obsQueued,      \* [IxIds -> BOOLEAN]: earlier ObsEv for k in Q(x)
    compQueued,     \* [IxIds -> BOOLEAN]: CompEv for k in Q(x)
    msgQueued,      \* 0..MaxMsg: queued external MsgEv count
    ctx,            \* 0..MaxCtx: execution context
    rev             \* 0..MaxRev: Engine-owned revision counter

vars == <<live, phase, settledRes, obsQueued, compQueued, msgQueued, ctx, rev>>

TypeOK ==
    /\ live \in BOOLEAN
    /\ phase \in [IxIds -> Phases]
    /\ settledRes \in [IxIds -> ResVals]
    /\ obsQueued \in [IxIds -> BOOLEAN]
    /\ compQueued \in [IxIds -> BOOLEAN]
    /\ msgQueued \in 0..MaxMsg
    /\ ctx \in 0..MaxCtx
    /\ rev \in 0..MaxRev

Init ==
    /\ live = TRUE
    /\ phase = [k \in IxIds |-> "None"]
    /\ settledRes = [k \in IxIds |-> "None"]
    /\ obsQueued = [k \in IxIds |-> FALSE]
    /\ compQueued = [k \in IxIds |-> FALSE]
    /\ msgQueued = 0
    /\ ctx = 0
    /\ rev = 0

\* Invoke allocates a fresh interaction k in Open
AInvoke(k) ==
    /\ live
    /\ rev < MaxRev
    /\ phase[k] = "None"
    /\ phase' = [phase EXCEPT ![k] = "Open"]
    /\ rev' = rev + 1
    /\ UNCHANGED <<live, settledRes, obsQueued, compQueued, msgQueued, ctx>>

\* Callee emits an observation event ObsEv(k) while k is Open
AEmitObs(k) ==
    /\ live
    /\ phase[k] = "Open"
    /\ ~obsQueued[k]
    /\ obsQueued' = [obsQueued EXCEPT ![k] = TRUE]
    /\ UNCHANGED <<live, phase, settledRes, compQueued, msgQueued, ctx, rev>>

\* Callee resolves Open interaction k -> Pending(res) + CompEv(k)
AResolve(k, res) ==
    /\ live
    /\ res \in {"Ok", "Failed"}
    /\ phase[k] = "Open"
    /\ phase' = [phase EXCEPT ![k] = "Pending"]
    /\ settledRes' = [settledRes EXCEPT ![k] = res]
    /\ compQueued' = [compQueued EXCEPT ![k] = TRUE]
    /\ UNCHANGED <<live, obsQueued, msgQueued, ctx, rev>>

\* S13: Withdraw on Open settles to Cancelled + CompEv(k)
AWithdrawOpen(k) ==
    /\ live
    /\ rev < MaxRev
    /\ phase[k] = "Open"
    /\ phase' = [phase EXCEPT ![k] = "Pending"]
    /\ settledRes' = [settledRes EXCEPT ![k] = "Cancelled"]
    /\ compQueued' = [compQueued EXCEPT ![k] = TRUE]
    /\ rev' = rev + 1
    /\ UNCHANGED <<live, obsQueued, msgQueued, ctx>>

\* S13 / AF2: Withdraw on Pending is accepted and preserves Pending + settledRes!
AWithdrawPending(k) ==
    /\ live
    /\ rev < MaxRev
    /\ phase[k] = "Pending"
    /\ rev' = rev + 1
    /\ UNCHANGED <<live, phase, settledRes, obsQueued, compQueued, msgQueued, ctx>>

\* Process ObsEv(k) (optionally mutating ctx in a Handler commit, M5/AF3)
AProcessObs(k, nextCtx) ==
    /\ live
    /\ obsQueued[k]
    /\ nextCtx \in 0..MaxCtx
    /\ (nextCtx = ctx \/ rev < MaxRev)
    /\ obsQueued' = [obsQueued EXCEPT ![k] = FALSE]
    /\ ctx' = nextCtx
    /\ rev' = IF rev < MaxRev THEN rev + 1 ELSE rev
    /\ UNCHANGED <<live, phase, settledRes, compQueued, msgQueued>>

\* Selectable (ObsEv < CompEv): Reflect Pending -> Ready ONLY when ~obsQueued[k]!
AReflect(k, nextCtx) ==
    /\ live
    /\ phase[k] = "Pending"
    /\ compQueued[k]
    /\ ~obsQueued[k]
    /\ nextCtx \in 0..MaxCtx
    /\ (nextCtx = ctx \/ rev < MaxRev)
    /\ phase' = [phase EXCEPT ![k] = "Ready"]
    /\ compQueued' = [compQueued EXCEPT ![k] = FALSE]
    /\ ctx' = nextCtx
    /\ rev' = IF rev < MaxRev THEN rev + 1 ELSE rev
    /\ UNCHANGED <<live, settledRes, obsQueued, msgQueued>>

\* Consume moves Ready -> Finished
AConsume(k) ==
    /\ live
    /\ rev < MaxRev
    /\ phase[k] = "Ready"
    /\ phase' = [phase EXCEPT ![k] = "Finished"]
    /\ rev' = rev + 1
    /\ UNCHANGED <<live, settledRes, obsQueued, compQueued, msgQueued, ctx>>

\* Context-mutating Handler for external MsgEv (M5 / AF3)
AHandleMsg(nextCtx) ==
    /\ live
    /\ msgQueued > 0
    /\ rev < MaxRev
    /\ nextCtx \in 0..MaxCtx
    /\ msgQueued' = msgQueued - 1
    /\ ctx' = nextCtx
    /\ rev' = rev + 1
    /\ UNCHANGED <<live, phase, settledRes, obsQueued, compQueued>>

\* External MsgEv arrives on Q(x)
AArriveMsg ==
    /\ live
    /\ msgQueued < MaxMsg
    /\ msgQueued' = msgQueued + 1
    /\ UNCHANGED <<live, phase, settledRes, obsQueued, compQueued, ctx, rev>>

\* S12 / AF1: Kill ONLY on live target; cancels Open interactions & Collects in 1 atomic step
AKill ==
    /\ live
    /\ live' = FALSE
    /\ settledRes' = [k \in IxIds |-> IF phase[k] = "Open" THEN "Cancelled" ELSE settledRes[k]]
    /\ phase' = [k \in IxIds |-> IF phase[k] = "None" THEN "None" ELSE "Finished"]
    /\ obsQueued' = [k \in IxIds |-> FALSE]
    /\ compQueued' = [k \in IxIds |-> FALSE]
    /\ msgQueued' = 0
    /\ UNCHANGED <<ctx, rev>>

Next ==
    \/ \E k \in IxIds: AInvoke(k)
    \/ \E k \in IxIds: AEmitObs(k)
    \/ \E k \in IxIds, r \in {"Ok", "Failed"}: AResolve(k, r)
    \/ \E k \in IxIds: AWithdrawOpen(k)
    \/ \E k \in IxIds: AWithdrawPending(k)
    \/ \E k \in IxIds, c \in 0..MaxCtx: AProcessObs(k, c)
    \/ \E k \in IxIds, c \in 0..MaxCtx: AReflect(k, c)
    \/ \E k \in IxIds: AConsume(k)
    \/ \E c \in 0..MaxCtx: AHandleMsg(c)
    \/ AArriveMsg
    \/ AKill

Spec == Init /\ [][Next]_vars

\* Abstract Invariants
ValidAbstract ==
    /\ TypeOK
    /\ \A k \in IxIds:
        /\ (phase[k] = "None" <=> settledRes[k] = "None" /\ ~obsQueued[k] /\ ~compQueued[k])
           \/ phase[k] = "Open"
           \/ (phase[k] = "Pending" /\ settledRes[k] # "None" /\ compQueued[k])
           \/ (phase[k] = "Ready" /\ settledRes[k] # "None" /\ ~compQueued[k])
           \/ (phase[k] = "Finished" /\ settledRes[k] # "None")
        /\ (phase[k] = "Open" => settledRes[k] = "None" /\ ~compQueued[k])
        /\ (compQueued[k] => phase[k] = "Pending")
        /\ (obsQueued[k] => live)
    /\ (~live => \A k \in IxIds: phase[k] \in {"None", "Finished"} /\ ~obsQueued[k] /\ ~compQueued[k])
    /\ (~live => msgQueued = 0)

\* Action invariants: Dead permanence & Settlement finality
DeadPermanent == [][~live => ~live' /\ phase' = phase /\ ctx' = ctx /\ rev' = rev]_vars
SettlementFinal == [][\A k \in IxIds: settledRes[k] # "None" => settledRes'[k] = settledRes[k]]_vars
RevMonotone == [][rev' >= rev]_vars

=============================================================================
