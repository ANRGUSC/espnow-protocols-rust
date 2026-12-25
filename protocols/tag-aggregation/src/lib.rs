#![no_std]

//! Fixed-tree TAG-style aggregate collection. Madden et al., OSDI 2002,
//! section 4.1. The tree and authentic subtree sizes are configured.

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

mod transition;

pub use transition::admits_child;

const MAX_NODES: usize = NodeId::COUNT;
const FRAME_TAG: u8 = 0xd3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aggregate {
    pub epoch: u32,
    pub sum: i32,
    pub count: u16,
}

impl Aggregate {
    pub fn encode(self) -> [u8; 10] {
        // The zero wire code denotes a full 256-node tree.
        assert!((1..=256).contains(&self.count));
        let [e0, e1, e2, e3] = self.epoch.to_le_bytes();
        let [s0, s1, s2, s3] = self.sum.to_le_bytes();
        [FRAME_TAG, e0, e1, e2, e3, s0, s1, s2, s3, self.count as u8]
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let [FRAME_TAG, e0, e1, e2, e3, s0, s1, s2, s3, count] = bytes else {
            return None;
        };
        Some(Self {
            epoch: u32::from_le_bytes([*e0, *e1, *e2, *e3]),
            sum: i32::from_le_bytes([*s0, *s1, *s2, *s3]),
            count: if *count == 0 { 256 } else { u16::from(*count) },
        })
    }
}

pub const fn admissible(sample: i32, count: u16, required: u8) -> bool {
    required > 0
        && count == required as u16
        && sample >= (required as i32) * (i16::MIN as i32)
        && sample <= (required as i32) * (i16::MAX as i32)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Idle,
    Open,
    Complete,
    Incomplete,
}

#[derive(Clone, Copy, Debug)]
pub struct Incomplete {
    pub epoch: u32,
    pub missing: NodeSet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    Root(Aggregate),
    Send(NodeId, Aggregate),
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Plan {
    pub expired: Option<Incomplete>,
    pub complete: Option<Completion>,
}

pub struct Collector {
    parent: Option<NodeId>,
    children: [u8; MAX_NODES],
    awaiting: NodeSet,
    epoch: Option<u32>,
    status: Status,
    sum: i32,
    count: u16,
}

impl Collector {
    pub fn new(own: NodeId, parent: Option<NodeId>, children: &[(NodeId, u8)]) -> Option<Self> {
        if parent == Some(own) {
            return None;
        }
        let mut sizes = [0; MAX_NODES];
        let mut total = 1u16;
        for &(child, size) in children {
            if child == own || parent == Some(child) || size == 0 || sizes[child.index()] != 0 {
                return None;
            }
            total += u16::from(size);
            if total + u16::from(parent.is_some()) > MAX_NODES as u16 {
                return None;
            }
            sizes[child.index()] = size;
        }
        Some(Self {
            parent,
            children: sizes,
            awaiting: NodeSet::default(),
            epoch: None,
            status: Status::Idle,
            sum: 0,
            count: 0,
        })
    }

    pub fn epoch(&self) -> Option<u32> {
        self.epoch
    }
    pub fn status(&self) -> Status {
        self.status
    }
    pub fn missing(&self) -> NodeSet {
        self.awaiting
    }

    pub fn result(&self) -> Option<Aggregate> {
        let epoch = self.epoch?;
        (self.status == Status::Complete).then_some(Aggregate {
            epoch,
            sum: self.sum,
            count: self.count,
        })
    }

    fn finish(&mut self, epoch: u32) -> Option<Completion> {
        if !self.awaiting.is_empty() {
            return None;
        }
        self.status = Status::Complete;
        let result = Aggregate {
            epoch,
            sum: self.sum,
            count: self.count,
        };
        Some(match self.parent {
            Some(parent) => Completion::Send(parent, result),
            None => Completion::Root(result),
        })
    }

    pub fn open(&mut self, epoch: u32, sample: i16) -> Plan {
        if self.epoch.is_some_and(|current| current >= epoch) {
            return Plan::default();
        }
        let expired = self.epoch.and_then(|previous| self.close(previous));
        self.status = Status::Open;
        self.epoch = Some(epoch);
        self.sum = i32::from(sample);
        self.count = 1;
        self.awaiting = NodeId::all()
            .filter(|id| self.children[id.index()] > 0)
            .collect();
        Plan {
            expired,
            complete: self.finish(epoch),
        }
    }

    pub fn close(&mut self, epoch: u32) -> Option<Incomplete> {
        if self.status != Status::Open || self.epoch != Some(epoch) {
            return None;
        }
        self.status = Status::Incomplete;
        Some(Incomplete {
            epoch,
            missing: self.awaiting,
        })
    }

    pub fn receive(&mut self, from: NodeId, offer: Aggregate) -> Option<Completion> {
        if !admits_child(
            self.status == Status::Open,
            self.epoch == Some(offer.epoch),
            self.awaiting.contains(from),
            admissible(offer.sum, offer.count, self.children[from.index()]),
        ) {
            return None;
        }
        self.awaiting.remove(from);
        self.sum += offer.sum;
        self.count += offer.count;
        self.finish(offer.epoch)
    }
}

pub struct Demo {
    core: Collector,
    sample: i16,
}

fn emit_complete(complete: Option<Completion>, emit: &mut dyn FnMut(Action<'_>)) {
    match complete {
        Some(Completion::Root(result)) => emit(Action::Report(format_args!(
            "epoch {} sum={} count={}",
            result.epoch, result.sum, result.count
        ))),
        Some(Completion::Send(to, result)) => emit(Action::Unicast {
            to,
            bytes: &result.encode(),
        }),
        None => {}
    }
}

impl Demo {
    pub fn for_demo(id: NodeId) -> Self {
        let [a, b, c, d] = (*b"ABCD").map(NodeId::letter);
        let root_children = [(b, 2), (c, 1)];
        let branch_children = [(d, 1)];
        let (parent, children, sample) = match id.byte() {
            b'A' => (None, root_children.as_slice(), 3),
            b'B' => (Some(a), branch_children.as_slice(), -2),
            b'C' => (Some(a), [].as_slice(), 4),
            b'D' => (Some(b), [].as_slice(), 5),
            _ => (None, [].as_slice(), 0),
        };
        Self {
            core: Collector::new(id, parent, children).unwrap(),
            sample,
        }
    }

    fn open(&mut self, epoch: u32, sample: i16, emit: &mut dyn FnMut(Action<'_>)) {
        let plan = self.core.open(epoch, sample);
        if let Some(expired) = plan.expired {
            emit(Action::Report(format_args!(
                "incomplete epoch {}",
                expired.epoch
            )));
        }
        emit_complete(plan.complete, emit);
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => {
                self.open(7, self.sample, emit);
                emit(Action::SetTimer {
                    after_ms: 2_000,
                    id: 0,
                });
            }
            Event::Timer(0) => {
                if let Some(expired) = self.core.close(7) {
                    emit(Action::Report(format_args!(
                        "incomplete epoch {}",
                        expired.epoch
                    )));
                }
            }
            Event::Receive { from, bytes } => {
                if let Some(aggregate) = Aggregate::decode(bytes) {
                    emit_complete(self.core.receive(from, aggregate), emit);
                }
            }
            Event::Local([e0, e1, e2, e3, s0, s1]) => {
                self.open(
                    u32::from_le_bytes([*e0, *e1, *e2, *e3]),
                    i16::from_le_bytes([*s0, *s1]),
                    emit,
                );
            }
            _ => {}
        }
    }
}
