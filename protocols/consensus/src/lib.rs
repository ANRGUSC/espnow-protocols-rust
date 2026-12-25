#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

mod transition;

use transition::Ballot;
const PROPOSE: u8 = 0;
const DECIDE: u8 = 1;

pub struct Consensus {
    id: NodeId,
    vote: bool,
    votes: [Option<bool>; NodeId::COUNT],
    decision: Option<bool>,
}

impl Consensus {
    pub fn new(id: NodeId, vote: bool) -> Self {
        let mut votes = [None; NodeId::COUNT];
        votes[id.index()] = Some(vote);
        Self {
            id,
            vote,
            votes,
            decision: None,
        }
    }

    pub fn decision(&self) -> Option<bool> {
        self.decision
    }
}

impl Protocol for Consensus {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => {
                emit(Action::SetTimer {
                    after_ms: 1000 + (self.id.index() as u32 * 200) % 8000,
                    id: PROPOSE,
                });
                emit(Action::SetTimer {
                    after_ms: 15_000,
                    id: DECIDE,
                });
            }
            Event::Timer(PROPOSE) => {
                let own = Ballot {
                    origin: self.id.byte(),
                    yes: self.vote,
                };
                emit(Action::Broadcast(&transition::encode(own)));
            }
            Event::Timer(DECIDE) if transition::accepts(self.decision.is_some()) => {
                let total = self.votes.iter().flatten().count();
                let ones = self.votes.iter().flatten().filter(|&&value| value).count();
                let decision = transition::majority(ones, total);
                self.decision = Some(decision);
                emit(Action::Report(format_args!(
                    "decided={} (votes seen={total}, ones={ones})",
                    u8::from(decision)
                )));
            }
            Event::Receive { bytes, .. } => {
                let Some(ballot) = transition::decode(bytes) else {
                    return;
                };
                if let Some(origin) = NodeId::from_byte(ballot.origin) {
                    let recorded = &mut self.votes[origin.index()];
                    if transition::accepts(recorded.is_some()) {
                        *recorded = Some(ballot.yes);
                        emit(Action::Broadcast(&transition::encode(ballot)));
                    }
                }
            }
            _ => {}
        }
    }
}
