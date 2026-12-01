//! Canonical types: one Rust type per Lean type of `formal/lean/Entelia/Model/Types.lean` (see `spec/types`).
//! Values (bodies, results, intents) are canonical JSON text, as the kernel oracle's `V = String`.

pub type Value = String;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExecId {
    pub user: u64,
    pub path: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Principal {
    User(u64),
    Exec(ExecId),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IxId {
    pub owner: Principal,
    pub n: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outcome {
    Ok,
    Failed,
    Cancelled,
    Rejected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Control {
    Stop,
    Cont,
    Term,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Life {
    Active,
    Stopped,
    Ending(Outcome),
    Ended(Outcome),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Message,
    Control(Control),
    Observation,
    Completion(Outcome),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Right {
    Msg,
    Ctl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum XKind {
    Agent,
    Native,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EvId {
    Msg(u64),
    Comp(IxId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub id: EvId,
    pub kind: Kind,
    pub sender: Principal,
    pub about: Option<IxId>,
    pub r#ref: Option<IxId>,
    pub body: Option<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EStat {
    Live(Option<Value>),
    Ready(Outcome, Option<Value>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XInfo {
    pub kind: XKind,
    pub life: Life,
    pub holds_own: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct BoxV {
    pub inbox: Vec<Event>,
    pub pin: Vec<IxId>,
    pub pout: Vec<(IxId, EStat)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub bx: BoxV,
    pub x: Option<XInfo>,
}

/// Requests (`Req` in `Agent.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Req {
    Ask(Principal, Option<Value>),
    Spawn(XKind, Option<Value>),
    Send(Principal, Kind, Option<Value>, Right),
    Grant(Principal, Principal, Right),
    Forward(IxId, Principal),
    Resolve(IxId, Outcome, Option<Value>),
    Emit(IxId, Option<Value>),
    Consume(IxId),
    Kill(ExecId),
    Withdraw(IxId),
    BeginEnd(Outcome),
}

impl Life {
    pub fn is_ended(&self) -> bool {
        matches!(self, Life::Ended(_))
    }
}

impl EStat {
    pub fn is_live(&self) -> bool {
        matches!(self, EStat::Live(_))
    }
}

impl Control {
    /// `Control.apply`
    pub fn apply(&self, l: Life) -> Option<Life> {
        match (self, l) {
            (Control::Stop, Life::Active) => Some(Life::Stopped),
            (Control::Cont, Life::Stopped) => Some(Life::Active),
            (Control::Term, Life::Active) | (Control::Term, Life::Stopped) => Some(Life::Ending(Outcome::Cancelled)),
            _ => None,
        }
    }
}

impl ExecId {
    /// `ExecId.parent`
    pub fn parent(&self) -> Principal {
        if self.path.len() <= 1 {
            Principal::User(self.user)
        } else {
            Principal::Exec(ExecId { user: self.user, path: self.path[..self.path.len() - 1].to_vec() })
        }
    }
    /// `ExecId.creation`
    pub fn creation(&self) -> IxId {
        IxId { owner: self.parent(), n: *self.path.last().unwrap_or(&0) }
    }
}

impl Principal {
    /// `Principal.child`
    pub fn child(&self, n: u64) -> ExecId {
        match self {
            Principal::User(m) => ExecId { user: *m, path: vec![n] },
            Principal::Exec(e) => {
                let mut path = e.path.clone();
                path.push(n);
                ExecId { user: e.user, path }
            }
        }
    }
}

/// `validKR`
pub fn valid_kr(k: Kind, r: Right) -> bool {
    matches!((k, r), (Kind::Message, Right::Msg) | (Kind::Control(_), Right::Ctl))
}
