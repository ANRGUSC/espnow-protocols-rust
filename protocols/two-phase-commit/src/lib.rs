#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

mod transition;

use transition::{Plan, State};

pub const COORDINATOR: NodeId = NodeId::letter(transition::COORDINATOR);
pub const PARTICIPANTS: [NodeId; 3] = [
    NodeId::letter(transition::P),
    NodeId::letter(transition::Q),
    NodeId::letter(transition::R),
];

pub struct TwoPhaseCommit {
    id: NodeId,
    willing: bool,
    state: State,
}

impl TwoPhaseCommit {
    pub fn new(id: NodeId, willing: bool) -> Self {
        Self {
            id,
            willing,
            state: State::fresh(),
        }
    }

    pub fn decision(&self) -> Option<bool> {
        self.state.decision
    }

    fn report(commit: bool, emit: &mut dyn FnMut(Action<'_>)) {
        let outcome = if commit { "COMMIT" } else { "ABORT" };
        emit(Action::Report(format_args!("outcome = {outcome}")));
    }
}

impl Protocol for TwoPhaseCommit {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let (state, plan) = match event {
            Event::Start if self.id == COORDINATOR => {
                emit(Action::SetTimer {
                    after_ms: 1500,
                    id: transition::START,
                });
                return;
            }
            Event::Timer(token) => transition::on_timer(self.id.byte(), self.state, token),
            Event::Receive { from, bytes } => {
                transition::on_frame(self.id.byte(), self.willing, self.state, from.byte(), bytes)
            }
            _ => return,
        };
        self.state = state;
        match plan {
            Plan::Idle => {}
            Plan::Prepare => {
                for to in PARTICIPANTS {
                    emit(Action::Unicast {
                        to,
                        bytes: &transition::prepare_frame(),
                    });
                }
            }
            Plan::Vote(yes) => emit(Action::Unicast {
                to: COORDINATOR,
                bytes: &transition::vote_frame(yes),
            }),
            Plan::Decide(commit) => {
                Self::report(commit, emit);
                for to in PARTICIPANTS {
                    emit(Action::Unicast {
                        to,
                        bytes: &transition::decision_frame(commit),
                    });
                }
            }
            Plan::Report(commit) => Self::report(commit, emit),
        }
    }
}

/// Single transaction with an explicit coordinator and up to 255 participants.
/// The fixed C/P/Q/R demonstration above retains its extracted transition.
pub struct GroupCommit {
    id: NodeId,
    coordinator: NodeId,
    participants: protocol_api::NodeSet,
    pending: protocol_api::NodeSet,
    willing: bool,
    started: bool,
    unanimous: bool,
    decision: Option<bool>,
}

impl GroupCommit {
    pub fn new(
        id: NodeId,
        coordinator: NodeId,
        participants: protocol_api::NodeSet,
        willing: bool,
    ) -> Option<Self> {
        if participants.is_empty()
            || participants.contains(coordinator)
            || (id != coordinator && !participants.contains(id))
        {
            return None;
        }
        Some(Self {
            id,
            coordinator,
            participants,
            pending: participants,
            willing,
            started: false,
            unanimous: true,
            decision: None,
        })
    }
    pub fn decision(&self) -> Option<bool> {
        self.decision
    }
}

impl Protocol for GroupCommit {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        if self.decision.is_some() {
            return;
        }
        if self.id == self.coordinator {
            match event {
                Event::Start if !self.started => {
                    self.started = true;
                    for to in self.participants.iter() {
                        emit(Action::Unicast {
                            to,
                            bytes: &transition::prepare_frame(),
                        });
                    }
                }
                Event::Receive { from, bytes } if self.started => {
                    if let Some(transition::Frame::Vote(yes)) = transition::decode(bytes) {
                        if !self.pending.remove(from) {
                            return;
                        }
                        self.unanimous &= yes;
                        if self.pending.is_empty() {
                            self.decision = Some(self.unanimous);
                            TwoPhaseCommit::report(self.unanimous, emit);
                            for to in self.participants.iter() {
                                emit(Action::Unicast {
                                    to,
                                    bytes: &transition::decision_frame(self.unanimous),
                                });
                            }
                        }
                    }
                }
                _ => {}
            }
        } else if let Event::Receive { from, bytes } = event {
            if from != self.coordinator {
                return;
            }
            match transition::decode(bytes) {
                Some(transition::Frame::Prepare) => {
                    self.started = true;
                    emit(Action::Unicast {
                        to: from,
                        bytes: &transition::vote_frame(self.willing),
                    });
                }
                Some(transition::Frame::Decision(commit))
                    if self.started && (!commit || self.willing) =>
                {
                    self.decision = Some(commit);
                    TwoPhaseCommit::report(commit, emit);
                }
                _ => {}
            }
        }
    }
}
