#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

pub const COORDINATOR: NodeId = NodeId::letter(b'C');
pub const PARTICIPANTS: [NodeId; 3] = [
    NodeId::letter(b'P'),
    NodeId::letter(b'Q'),
    NodeId::letter(b'R'),
];

const START: u8 = 0;
const PREPARE: u8 = 1;
const VOTE: u8 = 2;
const DECISION: u8 = 3;

pub struct TwoPhaseCommit {
    id: NodeId,
    willing: bool,
    started: bool,
    votes: [Option<bool>; PARTICIPANTS.len()],
    decision: Option<bool>,
}

impl TwoPhaseCommit {
    pub fn new(id: NodeId, willing: bool) -> Self {
        Self {
            id,
            willing,
            started: false,
            votes: [None; PARTICIPANTS.len()],
            decision: None,
        }
    }

    pub fn decision(&self) -> Option<bool> {
        self.decision
    }

    fn report(commit: bool, emit: &mut dyn FnMut(Action<'_>)) {
        let outcome = if commit { "COMMIT" } else { "ABORT" };
        emit(Action::Report(format_args!("outcome = {outcome}")));
    }

    fn receive_vote(&mut self, from: NodeId, yes: bool, emit: &mut dyn FnMut(Action<'_>)) {
        if !self.started || self.decision.is_some() {
            return;
        }
        let Some(index) = PARTICIPANTS
            .iter()
            .position(|&participant| participant == from)
        else {
            return;
        };
        if self.votes[index].is_some() {
            return;
        }
        self.votes[index] = Some(yes);
        if self.votes.iter().all(Option::is_some) {
            let commit = self.votes.iter().all(|vote| *vote == Some(true));
            self.decision = Some(commit);
            Self::report(commit, emit);
            for to in PARTICIPANTS {
                emit(Action::Unicast {
                    to,
                    bytes: &[DECISION, u8::from(commit)],
                });
            }
        }
    }
}

impl Protocol for TwoPhaseCommit {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start if self.id == COORDINATOR => {
                emit(Action::SetTimer {
                    after_ms: 1500,
                    id: START,
                });
            }
            Event::Timer(START) if self.id == COORDINATOR && !self.started => {
                self.started = true;
                for to in PARTICIPANTS {
                    emit(Action::Unicast {
                        to,
                        bytes: &[PREPARE, 0],
                    });
                }
            }
            Event::Receive {
                from,
                bytes: [VOTE, value @ 0..=1],
            } if self.id == COORDINATOR => {
                self.receive_vote(from, *value == 1, emit);
            }
            Event::Receive {
                from: COORDINATOR,
                bytes: [PREPARE, 0],
            } if PARTICIPANTS.contains(&self.id) && self.decision.is_none() => {
                self.started = true;
                emit(Action::Unicast {
                    to: COORDINATOR,
                    bytes: &[VOTE, u8::from(self.willing)],
                });
            }
            Event::Receive {
                from: COORDINATOR,
                bytes: [DECISION, value @ 0..=1],
            } if PARTICIPANTS.contains(&self.id)
                && self.started
                && self.decision.is_none()
                && (*value == 0 || self.willing) =>
            {
                let commit = *value == 1;
                self.decision = Some(commit);
                Self::report(commit, emit);
            }
            _ => {}
        }
    }
}
