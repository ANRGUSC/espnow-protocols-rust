use crate::{transition, TwoPhaseCommit};
use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

/// Single transaction with an explicit coordinator and up to 255 participants.
/// The fixed C/P/Q/R demonstration above retains its extracted transition.
pub struct GroupCommit {
    id: NodeId,
    coordinator: NodeId,
    participants: NodeSet,
    pending: NodeSet,
    willing: bool,
    started: bool,
    unanimous: bool,
    decision: Option<bool>,
}

impl GroupCommit {
    pub fn new(
        id: NodeId,
        coordinator: NodeId,
        participants: NodeSet,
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
