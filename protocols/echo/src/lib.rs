#![no_std]

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

mod core;

use self::core::{Reception, START};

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
                bytes: &core::explore_frame(),
            });
        }
        self.finish_if_ready(emit);
    }

    fn finish_if_ready(&mut self, emit: &mut dyn FnMut(Action<'_>)) {
        if core::finishes(self.awaiting.is_empty(), self.complete) {
            self.complete = true;
            if let Some(to) = self.parent {
                emit(Action::Unicast {
                    to,
                    bytes: &core::echo_frame(self.id.byte()),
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
            Event::Timer(timer) if core::starts(self.id.byte(), self.joined, timer) => {
                self.join(None, emit);
            }
            Event::Receive { from, bytes } => match core::receive(
                self.id.byte(),
                self.joined,
                self.parent == Some(from),
                self.neighbors.contains(from),
                self.awaiting.contains(from),
                from.byte(),
                bytes,
            ) {
                Reception::Join => {
                    self.join(Some(from), emit);
                }
                Reception::Reject => {
                    emit(Action::Unicast {
                        to: from,
                        bytes: &core::reject_frame(self.id.byte()),
                    });
                }
                Reception::AcceptEcho => {
                    self.awaiting.remove(from);
                    self.children.insert(from);
                    self.finish_if_ready(emit);
                }
                Reception::AcceptReject => {
                    self.awaiting.remove(from);
                    self.finish_if_ready(emit);
                }
                Reception::Ignore => {}
            },
            _ => {}
        }
    }
}
