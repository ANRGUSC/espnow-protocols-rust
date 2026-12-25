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

mod group;
pub use group::GroupCommit;
