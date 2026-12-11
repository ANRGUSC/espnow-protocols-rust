#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

const VOTE: u8 = 1;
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
                    after_ms: 1000 + self.id.index() as u32 * 200,
                    id: PROPOSE,
                });
                emit(Action::SetTimer {
                    after_ms: 15_000,
                    id: DECIDE,
                });
            }
            Event::Timer(PROPOSE) => {
                emit(Action::Broadcast(&[
                    VOTE,
                    self.id.byte(),
                    u8::from(self.vote),
                ]));
            }
            Event::Timer(DECIDE) if self.decision.is_none() => {
                let total = self.votes.iter().flatten().count();
                let ones = self.votes.iter().flatten().filter(|&&value| value).count();
                let decision = ones * 2 > total;
                self.decision = Some(decision);
                emit(Action::Report(format_args!(
                    "decided={} (votes seen={total}, ones={ones})",
                    u8::from(decision)
                )));
            }
            Event::Receive {
                bytes: [VOTE, origin, value @ 0..=1],
                ..
            } => {
                if let Some(origin) = NodeId::from_byte(*origin) {
                    let recorded = &mut self.votes[origin.index()];
                    if recorded.is_none() {
                        *recorded = Some(*value == 1);
                        emit(Action::Broadcast(&[VOTE, origin.byte(), *value]));
                    }
                }
            }
            _ => {}
        }
    }
}
