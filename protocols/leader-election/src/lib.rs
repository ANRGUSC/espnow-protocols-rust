#![no_std]

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

mod transition;

use transition::Candidate;
const ANNOUNCE: u8 = 0;
const REPORT: u8 = 1;

pub struct Election {
    id: NodeId,
    priority: u8,
    seen: NodeSet,
    best: (u8, NodeId),
}

impl Election {
    pub fn new(id: NodeId, sample: u32) -> Self {
        let priority = (sample % 100 + 1) as u8;
        Self {
            id,
            priority,
            seen: core::iter::once(id).collect(),
            best: (priority, id),
        }
    }

    pub fn leader(&self) -> (NodeId, u8) {
        (self.best.1, self.best.0)
    }
}

impl Protocol for Election {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => {
                emit(Action::SetTimer {
                    after_ms: 1000 + (self.id.index() as u32 * 200) % 8000,
                    id: ANNOUNCE,
                });
                emit(Action::SetTimer {
                    after_ms: 10_000,
                    id: REPORT,
                });
            }
            Event::Timer(ANNOUNCE) => {
                let own = Candidate {
                    origin: self.id.byte(),
                    priority: self.priority,
                };
                emit(Action::Broadcast(&transition::encode(own)));
            }
            Event::Timer(REPORT) => {
                let (leader, priority) = self.leader();
                emit(Action::Report(format_args!(
                    "leader={leader} value={priority}"
                )));
            }
            Event::Receive { bytes, .. } => {
                let Some(incoming) = transition::decode(bytes) else {
                    return;
                };
                let Some(origin) = NodeId::from_byte(incoming.origin) else {
                    return;
                };
                let best = Candidate {
                    origin: self.best.1.byte(),
                    priority: self.best.0,
                };
                let seen = self.seen.contains(origin);
                let Some(promote) = transition::decide(seen, best, incoming) else {
                    return;
                };
                self.seen.insert(origin);
                if promote {
                    self.best = (incoming.priority, origin);
                }
                emit(Action::Broadcast(&transition::encode(incoming)));
            }
            _ => {}
        }
    }
}
