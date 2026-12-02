---------------------------- MODULE Durable002 -----------------------------
(***************************************************************************)
(* Entelia 0.0.2 — Bounded Durable Concurrent Engine & Worker Refinement   *)
(* (D1.6 §2–§4, D2 §6.2–§6.5, G-dur-9, G-disp-9, G-sched-5, fixes AF14)    *)
(*                                                                         *)
(* Addresses every AF14 defect of DurableV24:                              *)
(* 1. Non-vacuous live epoch fencing: stale workers actively submit and    *)
(*    are refused by Engine Commit (witnessed via StaleSubmitRefused).     *)
(* 2. Strict rev compare-and-swap (snapRev = rev) with context-mutating    *)
(*    Handlers (M5 / AF3) preventing ABA even when ctx returns to 0.       *)
(* 3. Repeatable vs NonRepeatable external dispatch + crash recovery:      *)
(*    - Repeatable crash -> Idle -> retried AssignWorker + Dispatch        *)
(*    - NonRepeatable crash -> Uncertain -> BeginExternalDispatch blocked  *)
(*      (at-most-once <= 1) -> reused AssignWorker + Recovery Resolve.     *)
(* 4. Post-assignment Restrict blocking BeginExternalDispatch.             *)
(* 5. S12 Kill refused on Dead target; S13 Withdraw on Open & Pending;     *)
(*    Selectable ObsEv < CompEv per interaction.                           *)
(* 6. Refinement of Abstract002 + bounded liveness (G-disp-9, G-sched-5).  *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS
    Workers,        \* e.g. {"w1", "w2"}
    NoWorker,       \* e.g. "none"
    MaxIx,          \* 2 (ix 1 = Repeatable, ix 2 = NonRepeatable)
    MaxMsg,         \* 1
    MaxCtx,         \* 1
    MaxRev,         \* 3
    MaxEpoch,       \* 2
    MaxCrashes,     \* 1
    MaxExtExec      \* 2

IxIds == 1..MaxIx
Phases == {"None", "Open", "Pending", "Ready", "Finished"}
ResVals == {"None", "Ok", "Cancelled", "Failed"}
ExtStatuses == {"Idle", "Dispatched", "Uncertain", "Completed"}

\* Fixed effect repeatability class per interaction (1 = Repeatable, 2 = NonRepeatable)
EffClass(k) == IF k = 1 THEN "Repeatable" ELSE "NonRepeatable"

VARIABLES
    \* --- Domain state (maps directly to Abstract002) ---
    live,           \* BOOLEAN
    phase,          \* [IxIds -> Phases]
    settledRes,     \* [IxIds -> ResVals]
    obsQueued,      \* [IxIds -> BOOLEAN]
    compQueued,     \* [IxIds -> BOOLEAN]
    msgQueued,      \* 0..MaxMsg
    ctx,            \* 0..MaxCtx
    rev,            \* 0..MaxRev

    \* --- Runtime protocol state (D1.6 §2–§3) ---
    connected,      \* SUBSET Workers
    assigned,       \* Workers \cup {NoWorker}
    epoch,          \* 0..MaxEpoch
    crashes,        \* 0..MaxCrashes (finite fault budget for liveness)
    allowed,        \* [IxIds -> BOOLEAN]: post-assignment Restrict gate
    extStatus,      \* [IxIds -> ExtStatuses]
    extWorker,      \* [IxIds -> Workers \cup {NoWorker}]
    extExecCount,   \* [IxIds -> 0..MaxExtExec]

    \* --- Worker in-flight evaluation snapshots (canonicalized to 0 when inactive) ---
    wSnapActive,    \* [Workers -> BOOLEAN]
    wSnapRev,       \* [Workers -> 0..MaxRev]
    wSnapEpoch      \* [Workers -> 0..MaxEpoch]

domainVars == <<live, phase, settledRes, obsQueued, compQueued, msgQueued, ctx, rev>>
protoVars  == <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount,
                wSnapActive, wSnapRev, wSnapEpoch>>
vars       == <<live, phase, settledRes, obsQueued, compQueued, msgQueued, ctx, rev,
                connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount,
                wSnapActive, wSnapRev, wSnapEpoch>>

\* Refinement mapping to Abstract002
A == INSTANCE Abstract002

TypeOK ==
    /\ A!TypeOK
    /\ connected \subseteq Workers
    /\ assigned \in Workers \cup {NoWorker}
    /\ epoch \in 0..MaxEpoch
    /\ crashes \in 0..MaxCrashes
    /\ allowed \in [IxIds -> BOOLEAN]
    /\ extStatus \in [IxIds -> ExtStatuses]
    /\ extWorker \in [IxIds -> Workers \cup {NoWorker}]
    /\ extExecCount \in [IxIds -> 0..MaxExtExec]
    /\ wSnapActive \in [Workers -> BOOLEAN]
    /\ wSnapRev \in [Workers -> 0..MaxRev]
    /\ wSnapEpoch \in [Workers -> 0..MaxEpoch]

Init ==
    /\ A!Init
    /\ connected = Workers
    /\ assigned = NoWorker
    /\ epoch = 0
    /\ crashes = 0
    /\ allowed = [k \in IxIds |-> TRUE]
    /\ extStatus = [k \in IxIds |-> "Idle"]
    /\ extWorker = [k \in IxIds |-> NoWorker]
    /\ extExecCount = [k \in IxIds |-> 0]
    /\ wSnapActive = [w \in Workers |-> FALSE]
    /\ wSnapRev = [w \in Workers |-> 0]
    /\ wSnapEpoch = [w \in Workers |-> 0]

\* Helper: valid live fencing predicate for worker w
Fenced(w) ==
    /\ assigned = w
    /\ w \in connected
    /\ wSnapActive[w]
    /\ wSnapEpoch[w] = epoch

ClearSnap(w) ==
    /\ wSnapActive' = [wSnapActive EXCEPT ![w] = FALSE]
    /\ wSnapRev'    = [wSnapRev    EXCEPT ![w] = 0]
    /\ wSnapEpoch'  = [wSnapEpoch  EXCEPT ![w] = 0]

\* ---------------------------------------------------------------------------
\* Runtime Protocol Transitions (Assignment, Snapshots, Disconnect, Crash)
\* ---------------------------------------------------------------------------

AssignWorker(w) ==
    /\ live
    /\ w \in connected
    /\ assigned = NoWorker
    /\ epoch < MaxEpoch
    /\ assigned' = w
    /\ epoch' = epoch + 1
    /\ UNCHANGED <<domainVars, connected, crashes, allowed, extStatus, extWorker, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

TakeSnapshot(w) ==
    /\ live
    /\ assigned = w
    /\ w \in connected
    /\ ~wSnapActive[w]
    /\ wSnapActive' = [wSnapActive EXCEPT ![w] = TRUE]
    /\ wSnapRev' = [wSnapRev EXCEPT ![w] = rev]
    /\ wSnapEpoch' = [wSnapEpoch EXCEPT ![w] = epoch]
    /\ UNCHANGED <<domainVars, connected, assigned, epoch, crashes, allowed,
                   extStatus, extWorker, extExecCount>>

\* Voluntary release / reassignment (leaves stale snapshot in w to test live epoch fencing!)
ReleaseAssignment(w) ==
    /\ live
    /\ assigned = w
    /\ crashes < MaxCrashes
    /\ \A k \in IxIds: extWorker[k] # w
    /\ assigned' = NoWorker
    /\ crashes' = crashes + 1
    /\ UNCHANGED <<domainVars, connected, epoch, allowed, extStatus, extWorker, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

\* Worker crash / disconnect (D1.6 §3, D2 §6.4):
\* - Repeatable Dispatched -> Idle (retryable)
\* - NonRepeatable Dispatched -> Uncertain (blocks BeginExternalDispatch!)
CrashWorker(w) ==
    /\ live
    /\ w \in connected
    /\ crashes < MaxCrashes
    /\ crashes' = crashes + 1
    /\ connected' = connected \ {w}
    /\ assigned' = IF assigned = w THEN NoWorker ELSE assigned
    /\ extStatus' = [k \in IxIds |->
        IF extStatus[k] = "Dispatched" /\ extWorker[k] = w
        THEN IF EffClass(k) = "Repeatable" THEN "Idle" ELSE "Uncertain"
        ELSE extStatus[k]]
    /\ extWorker' = [k \in IxIds |->
        IF extWorker[k] = w THEN NoWorker ELSE extWorker[k]]
    /\ UNCHANGED <<domainVars, epoch, allowed, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

ReconnectWorker(w) ==
    /\ w \in Workers \ connected
    /\ connected' = connected \cup {w}
    /\ UNCHANGED <<domainVars, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

\* Post-assignment Restrict (D1.5 / D2 §6.4): blocks subsequent BeginExternalDispatch
RestrictAction(k) ==
    /\ live
    /\ phase[k] = "Open"
    /\ allowed[k]
    /\ allowed' = [allowed EXCEPT ![k] = FALSE]
    /\ UNCHANGED <<domainVars, connected, assigned, epoch, crashes, extStatus, extWorker, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

\* ---------------------------------------------------------------------------
\* Non-vacuous Refusal Actions (Stale Epoch, Rev Conflict, Restricted Dispatch)
\* ---------------------------------------------------------------------------

\* Stale worker submits with wrong epoch or lost assignment -> Engine refuses stale!
StaleSubmitRefused(w) ==
    /\ wSnapActive[w]
    /\ (assigned # w \/ wSnapEpoch[w] # epoch)
    /\ ClearSnap(w)
    /\ UNCHANGED <<domainVars, connected, assigned, epoch, crashes, allowed,
                   extStatus, extWorker, extExecCount>>

\* Assigned worker submits with stale snapRev # rev -> Engine refuses conflict (ABA-proof)!
ConflictSubmitRefused(w) ==
    /\ Fenced(w)
    /\ wSnapRev[w] # rev
    /\ ClearSnap(w)
    /\ UNCHANGED <<domainVars, connected, assigned, epoch, crashes, allowed,
                   extStatus, extWorker, extExecCount>>

\* Guard predicate for post-assignment Restrict blocking BeginExternalDispatch
RestrictedDispatchBlocked(w, k) ==
    /\ live
    /\ assigned = w
    /\ w \in connected
    /\ phase[k] = "Open"
    /\ extStatus[k] = "Idle"
    /\ ~allowed[k]

\* ---------------------------------------------------------------------------
\* Fenced + Rev-Checked Domain Commits (Refining Abstract002)
\* ---------------------------------------------------------------------------

CommitInvoke(w, k) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AInvoke(k)
    /\ ClearSnap(w)
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount>>

CommitWithdrawOpen(w, k) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AWithdrawOpen(k)
    /\ ClearSnap(w)
    /\ extStatus' = [extStatus EXCEPT ![k] = "Completed"]
    /\ extWorker' = [extWorker EXCEPT ![k] = NoWorker]
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extExecCount>>

CommitWithdrawPending(w, k) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AWithdrawPending(k)
    /\ ClearSnap(w)
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount>>

CommitProcessObs(w, k, nextCtx) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AProcessObs(k, nextCtx)
    /\ ClearSnap(w)
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount>>

CommitReflect(w, k, nextCtx) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AReflect(k, nextCtx)
    /\ ClearSnap(w)
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount>>

\* Direct Engine ProcessEvent for ObsEv/CompEv (for progress even when rev = MaxRev)
EngineProcessObs(k) ==
    /\ live
    /\ assigned \in connected
    /\ A!AProcessObs(k, ctx)
    /\ UNCHANGED <<protoVars>>

EngineReflect(k) ==
    /\ live
    /\ assigned \in connected
    /\ A!AReflect(k, ctx)
    /\ UNCHANGED <<protoVars>>

CommitConsume(w, k) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AConsume(k)
    /\ ClearSnap(w)
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount>>

CommitHandleMsg(w, nextCtx) ==
    /\ Fenced(w)
    /\ wSnapRev[w] = rev
    /\ A!AHandleMsg(nextCtx)
    /\ ClearSnap(w)
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extStatus, extWorker, extExecCount>>

\* ---------------------------------------------------------------------------
\* External Effect Dispatch & Crash Recovery (D1.6 §3, D2 §6.4)
\* ---------------------------------------------------------------------------

\* BeginExternalDispatch: STRICTLY requires extStatus[k] = "Idle" (blocks Uncertain!)
\* AND allowed[k] = TRUE (blocks post-assignment Restrict!)
BeginExternalDispatch(w, k) ==
    /\ live
    /\ assigned = w
    /\ w \in connected
    /\ phase[k] = "Open"
    /\ extStatus[k] = "Idle"
    /\ allowed[k]
    /\ extExecCount[k] < MaxExtExec
    /\ extStatus' = [extStatus EXCEPT ![k] = "Dispatched"]
    /\ extWorker' = [extWorker EXCEPT ![k] = w]
    /\ extExecCount' = [extExecCount EXCEPT ![k] = @ + 1]
    /\ UNCHANGED <<domainVars, connected, assigned, epoch, crashes, allowed,
                   wSnapActive, wSnapRev, wSnapEpoch>>

\* Dispatched worker emits ObsEv before resolving
ExternalEmitObs(w, k) ==
    /\ live
    /\ assigned = w
    /\ w \in connected
    /\ extStatus[k] = "Dispatched"
    /\ extWorker[k] = w
    /\ A!AEmitObs(k)
    /\ UNCHANGED <<protoVars>>

\* Normal completion of Dispatched external effect
CompleteExternalResolve(w, k, res) ==
    /\ live
    /\ assigned = w
    /\ w \in connected
    /\ extStatus[k] = "Dispatched"
    /\ extWorker[k] = w
    /\ A!AResolve(k, res)
    /\ extStatus' = [extStatus EXCEPT ![k] = "Completed"]
    /\ extWorker' = [extWorker EXCEPT ![k] = NoWorker]
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

\* Recovery of Uncertain NonRepeatable interaction via reused AssignWorker (D1.6 §3, D2 §6.4)
RecoverResolveUncertain(w, k, res) ==
    /\ live
    /\ assigned = w
    /\ w \in connected
    /\ phase[k] = "Open"
    /\ extStatus[k] = "Uncertain"
    /\ A!AResolve(k, res)
    /\ extStatus' = [extStatus EXCEPT ![k] = "Completed"]
    /\ extWorker' = [extWorker EXCEPT ![k] = NoWorker]
    /\ UNCHANGED <<connected, assigned, epoch, crashes, allowed, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

\* External MsgEv arrival
ArriveMsg ==
    /\ A!AArriveMsg
    /\ UNCHANGED <<protoVars>>

\* S12 / AF1: Kill live execution & Collect_full (clears assigned + external workers)
KillExec ==
    /\ A!AKill
    /\ assigned' = NoWorker
    /\ extStatus' = [k \in IxIds |-> IF phase[k] = "Open" THEN "Completed" ELSE extStatus[k]]
    /\ extWorker' = [k \in IxIds |-> NoWorker]
    /\ UNCHANGED <<connected, epoch, crashes, allowed, extExecCount,
                   wSnapActive, wSnapRev, wSnapEpoch>>

Next ==
    \/ \E w \in Workers: AssignWorker(w)
    \/ \E w \in Workers: TakeSnapshot(w)
    \/ \E w \in Workers: ReleaseAssignment(w)
    \/ \E w \in Workers: CrashWorker(w)
    \/ \E w \in Workers: ReconnectWorker(w)
    \/ \E k \in IxIds: RestrictAction(k)
    \/ \E w \in Workers: StaleSubmitRefused(w)
    \/ \E w \in Workers: ConflictSubmitRefused(w)
    \/ \E w \in Workers, k \in IxIds: CommitInvoke(w, k)
    \/ \E w \in Workers, k \in IxIds: CommitWithdrawOpen(w, k)
    \/ \E w \in Workers, k \in IxIds: CommitWithdrawPending(w, k)
    \/ \E w \in Workers, k \in IxIds, c \in 0..MaxCtx: CommitProcessObs(w, k, c)
    \/ \E w \in Workers, k \in IxIds, c \in 0..MaxCtx: CommitReflect(w, k, c)
    \/ \E k \in IxIds: EngineProcessObs(k)
    \/ \E k \in IxIds: EngineReflect(k)
    \/ \E w \in Workers, k \in IxIds: CommitConsume(w, k)
    \/ \E w \in Workers, c \in 0..MaxCtx: CommitHandleMsg(w, c)
    \/ \E w \in Workers, k \in IxIds: BeginExternalDispatch(w, k)
    \/ \E w \in Workers, k \in IxIds: ExternalEmitObs(w, k)
    \/ \E w \in Workers, k \in IxIds, r \in {"Ok", "Failed"}: CompleteExternalResolve(w, k, r)
    \/ \E w \in Workers, k \in IxIds, r \in {"Ok", "Failed"}: RecoverResolveUncertain(w, k, r)
    \/ ArriveMsg
    \/ KillExec

Spec == Init /\ [][Next]_vars

\* Weak fairness for bounded liveness checks (G-disp-9, G-sched-5, AF5)
FairSpec ==
    /\ Spec
    /\ \A w \in Workers: WF_vars(ReconnectWorker(w))
    /\ \A w \in Workers: WF_vars(AssignWorker(w))
    /\ \A k \in IxIds: WF_vars(EngineProcessObs(k))
    /\ \A k \in IxIds: WF_vars(EngineReflect(k))
    /\ \A w \in Workers, k \in IxIds: WF_vars(RecoverResolveUncertain(w, k, "Failed"))

\* ---------------------------------------------------------------------------
\* Safety Invariants & Refinement (G-dur-9)
\* ---------------------------------------------------------------------------

NonRepeatableAtMostOnce ==
    \A k \in IxIds: EffClass(k) = "NonRepeatable" => extExecCount[k] <= 1

UncertainOnlyNonRepeatable ==
    \A k \in IxIds: extStatus[k] = "Uncertain" => EffClass(k) = "NonRepeatable"

AssignedImpliesLiveAndConnected ==
    assigned # NoWorker => (live /\ assigned \in connected)

DeadPermanentlyClosed ==
    ~live => (assigned = NoWorker /\ \A k \in IxIds: phase[k] \in {"None", "Finished"})

DispatchedImpliesOpen ==
    \A k \in IxIds: extStatus[k] = "Dispatched" => (live /\ phase[k] = "Open" /\ extWorker[k] \in connected)

RefinesAbstract002 == A!Spec

\* ---------------------------------------------------------------------------
\* Bounded Liveness Properties (G-disp-9, G-sched-5)
\* ---------------------------------------------------------------------------

\* G-disp-9 & G-sched-5: If live, unassigned, and epochs remain, execution is eventually assigned (or killed).
EventuallyAssigned ==
    []((live /\ assigned = NoWorker /\ epoch < MaxEpoch) => <>(assigned # NoWorker \/ ~live))

\* Stage 2 bounded liveness: Pending interactions are eventually reflected to Ready (or killed) once assigned/assignable.
EventuallyReflected ==
    \A k \in IxIds:
        []((live /\ phase[k] = "Pending" /\ (assigned # NoWorker \/ epoch < MaxEpoch)) =>
           <>(phase[k] = "Ready" \/ ~live))

\* NonRepeatable Uncertain recovery liveness: Uncertain interactions eventually resolve (or killed).
UncertainEventuallyRecovered ==
    \A k \in IxIds:
        []((live /\ phase[k] = "Open" /\ extStatus[k] = "Uncertain" /\
            (assigned # NoWorker \/ epoch < MaxEpoch)) =>
           <>(phase[k] # "Open" \/ ~live))

\* ---------------------------------------------------------------------------
\* Non-vacuity Reachability Negations (expect TLC counterexample for each!)
\* ---------------------------------------------------------------------------
Witness_NoStaleRefusal        == [][\A w \in Workers: ~StaleSubmitRefused(w)]_vars
Witness_NoConflictRefusal     == [][\A w \in Workers: ~ConflictSubmitRefused(w)]_vars
Witness_NoUncertainRecovery   == [][\A w \in Workers, k \in IxIds, r \in {"Ok", "Failed"}: ~RecoverResolveUncertain(w, k, r)]_vars
Witness_NoWithdrawPending     == [][\A w \in Workers, k \in IxIds: ~CommitWithdrawPending(w, k)]_vars
Witness_NoRestrictBlock       == \A w \in Workers, k \in IxIds: ~RestrictedDispatchBlocked(w, k)
Witness_NoHandlerCtxMutation  == ctx = 0
Witness_NoRepeatableRetry     == extExecCount[1] <= 1

=============================================================================
