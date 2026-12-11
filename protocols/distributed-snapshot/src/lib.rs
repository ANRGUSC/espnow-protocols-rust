#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

pub mod transition;

const PEERS: usize = 8;
const WINDOW: usize = 8;

#[derive(Clone, Copy)]
pub enum Frame {
    Data { sequence: u16, value: u16 },
    Marker { sequence: u16, snapshot: u16 },
}

impl Frame {
    pub fn sequence(self) -> u16 {
        match self {
            Self::Data { sequence, .. } | Self::Marker { sequence, .. } => sequence,
        }
    }
    fn encode(self) -> [u8; 5] {
        let (tag, sequence, value) = match self {
            Self::Data { sequence, value } => (1, sequence, value),
            Self::Marker { sequence, snapshot } => (2, sequence, snapshot),
        };
        let [a, b] = sequence.to_le_bytes();
        let [c, d] = value.to_le_bytes();
        [tag, a, b, c, d]
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        let [tag, a, b, c, d] = bytes else {
            return None;
        };
        let sequence = u16::from_le_bytes([*a, *b]);
        if sequence == 0 {
            return None;
        }
        let value = u16::from_le_bytes([*c, *d]);
        match tag {
            1 => Some(Self::Data { sequence, value }),
            2 => Some(Self::Marker {
                sequence,
                snapshot: value,
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Output {
    Send(NodeId, Frame),
    Snapshot,
    Error(&'static str),
}
type Outputs = [Option<Output>; PEERS + 2];

fn add(out: &mut Outputs, action: Output) {
    if let Some(slot) = out.iter_mut().find(|slot| slot.is_none()) {
        *slot = Some(action);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Idle,
    Recording,
    Complete,
    Failed,
}

#[derive(Clone, Copy)]
struct Lane {
    peer: NodeId,
    expected: u32,
    pending: [Option<Frame>; WINDOW + 1],
    crossed: [u16; WINDOW],
    count: usize,
    closed: bool,
}

#[derive(Clone, Copy)]
struct SendLane {
    peer: NodeId,
    next: u32,
}

pub type Demo = SnapshotNode;

pub struct SnapshotNode {
    id: NodeId,
    incoming: [Option<Lane>; PEERS],
    outgoing: [Option<SendLane>; PEERS],
    pub snapshot: u16,
    fifo: bool,
    pub status: Status,
    pub sent: u32,
    pub received: u32,
    pub local: Option<(u32, u32)>,
}

impl SnapshotNode {
    pub fn new(
        id: NodeId,
        incoming: &[NodeId],
        outgoing: &[NodeId],
        snapshot: u16,
        fifo: bool,
    ) -> Option<Self> {
        for peers in [incoming, outgoing] {
            if peers.len() > PEERS
                || peers
                    .iter()
                    .enumerate()
                    .any(|(i, peer)| *peer == id || peers[..i].contains(peer))
            {
                return None;
            }
        }
        if snapshot == 0 {
            return None;
        }
        let mut node = Self {
            id,
            incoming: [None; PEERS],
            outgoing: [None; PEERS],
            snapshot,
            fifo,
            status: Status::Idle,
            sent: 0,
            received: 0,
            local: None,
        };
        for (index, &peer) in incoming.iter().enumerate() {
            node.incoming[index] = Some(Lane {
                peer,
                expected: 1,
                pending: [None; WINDOW + 1],
                crossed: [0; WINDOW],
                count: 0,
                closed: false,
            });
        }
        for (index, &peer) in outgoing.iter().enumerate() {
            node.outgoing[index] = Some(SendLane { peer, next: 1 });
        }
        Some(node)
    }

    pub fn for_demo(id: NodeId) -> Self {
        let peers = match id.byte() {
            b'A' => &[NodeId::letter(b'B')][..],
            b'B' => &[NodeId::A][..],
            _ => &[][..],
        };
        Self::new(id, peers, peers, 1, true).unwrap()
    }

    pub fn channels(&self) -> impl Iterator<Item = (NodeId, &[u16], bool)> + '_ {
        self.incoming
            .iter()
            .flatten()
            .filter(|_| self.local.is_some())
            .map(|lane| (lane.peer, &lane.crossed[..lane.count], lane.closed))
    }

    pub fn send_data(&mut self, to: NodeId, value: u16) -> Option<Output> {
        let lane = self
            .outgoing
            .iter_mut()
            .flatten()
            .find(|lane| lane.peer == to)?;
        let sequence = u16::try_from(lane.next).ok()?;
        lane.next += 1;
        self.sent = self.sent.saturating_add(1);
        Some(Output::Send(to, Frame::Data { sequence, value }))
    }

    fn capture(&mut self, out: &mut Outputs) {
        self.local = Some((self.sent, self.received));
        if self
            .outgoing
            .iter()
            .flatten()
            .any(|lane| lane.next > u16::MAX as u32)
        {
            self.status = Status::Failed;
            add(out, Output::Error("sequence-exhausted"));
            return;
        }
        self.status = Status::Recording;
        for lane in self.outgoing.iter_mut().flatten() {
            let sequence = lane.next as u16;
            lane.next += 1;
            add(
                out,
                Output::Send(
                    lane.peer,
                    Frame::Marker {
                        sequence,
                        snapshot: self.snapshot,
                    },
                ),
            );
        }
    }

    fn complete(&mut self, out: &mut Outputs) {
        if self.status == Status::Recording
            && self.incoming.iter().flatten().all(|lane| lane.closed)
        {
            self.status = Status::Complete;
            add(out, Output::Snapshot);
        }
    }

    pub fn start(&mut self) -> Outputs {
        let mut out = [None; PEERS + 2];
        if self.status == Status::Idle {
            self.capture(&mut out);
            self.complete(&mut out);
        }
        out
    }

    fn deliver(&mut self, index: usize, frame: Frame, out: &mut Outputs) {
        match frame {
            Frame::Data { value, .. } => {
                self.received = self.received.saturating_add(1);
                let lane = self.incoming[index].as_mut().unwrap();
                if transition::records_crossing(self.status == Status::Recording, lane.closed) {
                    if lane.count == WINDOW {
                        self.status = Status::Failed;
                        add(out, Output::Error("capture-full"));
                    } else {
                        lane.crossed[lane.count] = value;
                        lane.count += 1;
                    }
                }
            }
            Frame::Marker { snapshot, .. } if snapshot == self.snapshot => {
                if self.status == Status::Idle {
                    self.capture(out);
                }
                if self.status == Status::Recording {
                    self.incoming[index].as_mut().unwrap().closed = true;
                    self.complete(out);
                }
            }
            _ => {}
        }
    }

    pub fn receive(&mut self, from: NodeId, frame: Frame) -> Outputs {
        let mut out = [None; PEERS + 2];
        let Some(index) = self
            .incoming
            .iter()
            .position(|lane| lane.is_some_and(|lane| lane.peer == from))
        else {
            return out;
        };
        let sequence = frame.sequence();
        if sequence == 0 {
            return out;
        }
        if !self.fifo {
            self.deliver(index, frame, &mut out);
            return out;
        }
        let lane = self.incoming[index].as_mut().unwrap();
        if !transition::in_window(lane.expected, sequence)
            || lane
                .pending
                .iter()
                .flatten()
                .any(|pending| pending.sequence() == sequence)
        {
            return out;
        }
        if let Some(slot) = lane.pending.iter_mut().find(|slot| slot.is_none()) {
            *slot = Some(frame);
        }
        loop {
            let next = {
                let lane = self.incoming[index].as_mut().unwrap();
                let expected = lane.expected;
                lane.pending
                    .iter_mut()
                    .find(|slot| slot.is_some_and(|frame| frame.sequence() as u32 == expected))
                    .and_then(|slot| {
                        lane.expected += 1;
                        slot.take()
                    })
            };
            match next {
                Some(next) => self.deliver(index, next, &mut out),
                None => break,
            }
        }
        out
    }

    fn emit_output(&self, output: Output, emit: &mut dyn FnMut(Action<'_>)) {
        match output {
            Output::Send(to, frame) => emit(Action::Unicast {
                to,
                bytes: &frame.encode(),
            }),
            Output::Snapshot => emit(Action::Report(format_args!(
                "snapshot {} complete",
                self.snapshot
            ))),
            Output::Error(reason) => emit(Action::Report(format_args!(
                "snapshot {} failed: {reason}",
                self.snapshot
            ))),
        }
    }
}

impl Protocol for SnapshotNode {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => {
                emit(Action::SetTimer {
                    after_ms: 900,
                    id: 0,
                });
                if self.id == NodeId::A {
                    emit(Action::SetTimer {
                        after_ms: 1000,
                        id: 1,
                    });
                }
            }
            Event::Timer(0) => {
                if let Some(to) = self.outgoing.iter().flatten().next().map(|lane| lane.peer) {
                    if let Some(out) = self.send_data(to, self.id.byte() as u16) {
                        self.emit_output(out, emit);
                    }
                }
            }
            Event::Timer(1) => self
                .start()
                .into_iter()
                .flatten()
                .for_each(|out| self.emit_output(out, emit)),
            Event::Receive { from, bytes } => {
                if let Some(frame) = Frame::decode(bytes) {
                    for out in self.receive(from, frame).into_iter().flatten() {
                        self.emit_output(out, emit);
                    }
                }
            }
            _ => {}
        }
    }
}
