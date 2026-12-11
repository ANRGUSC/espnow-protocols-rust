#![no_std]

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

const START: u8 = 0;
const EXPLORE: u8 = 1;
const ECHO: u8 = 2;
const REJECT: u8 = 3;

pub struct Echo {
    id: NodeId,
    neighbors: NodeSet,
    joined: bool,
    parent: Option<NodeId>,
    awaiting: NodeSet,
    children: NodeSet,
    complete: bool,
}

impl Echo {
    pub fn new(id: NodeId, mut neighbors: NodeSet) -> Self {
        neighbors.remove(id);
        Self {
            id,
            neighbors,
            joined: false,
            parent: None,
            awaiting: NodeSet::default(),
            children: NodeSet::default(),
            complete: false,
        }
    }

    pub fn parent(&self) -> Option<NodeId> {
        self.parent
    }

    pub fn children(&self) -> NodeSet {
        self.children
    }

    pub fn is_complete(&self) -> bool {
        self.complete
    }

    fn join(&mut self, parent: Option<NodeId>, emit: &mut dyn FnMut(Action<'_>)) {
        self.joined = true;
        self.parent = parent;
        self.awaiting = self.neighbors;
        if let Some(parent) = parent {
            self.awaiting.remove(parent);
        }
        for to in self.awaiting.iter() {
            emit(Action::Unicast {
                to,
                bytes: &[EXPLORE, 0],
            });
        }
        self.finish_if_ready(emit);
    }

    fn finish_if_ready(&mut self, emit: &mut dyn FnMut(Action<'_>)) {
        if self.awaiting.is_empty() && !self.complete {
            self.complete = true;
            if let Some(to) = self.parent {
                emit(Action::Unicast {
                    to,
                    bytes: &[ECHO, self.id.byte()],
                });
            } else {
                emit(Action::Report(format_args!("echo complete")));
            }
        }
    }
}

impl Protocol for Echo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start if self.id == NodeId::A => {
                emit(Action::SetTimer {
                    after_ms: 1500,
                    id: START,
                });
            }
            Event::Timer(START) if self.id == NodeId::A && !self.joined => self.join(None, emit),
            Event::Receive { from, bytes } if self.neighbors.contains(from) => match bytes {
                [EXPLORE, 0] if !self.joined && self.id != NodeId::A => {
                    self.join(Some(from), emit);
                }
                [EXPLORE, 0] if self.parent != Some(from) => {
                    emit(Action::Unicast {
                        to: from,
                        bytes: &[REJECT, self.id.byte()],
                    });
                }
                [kind @ (ECHO | REJECT), sender]
                    if *sender == from.byte() && self.awaiting.remove(from) =>
                {
                    if *kind == ECHO {
                        self.children.insert(from);
                    }
                    self.finish_if_ready(emit);
                }
                _ => {}
            },
            _ => {}
        }
    }
}
