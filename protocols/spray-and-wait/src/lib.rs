#![no_std]

//! Binary Spray and Wait (Spyropoulos et al., 2005, definition 3.2).
//! A pending acknowledgement tracks one transferable grant identity.
//! Only the first receipt admits permissions; no timeout refunds them.

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

mod transition;

pub use transition::grant_half;

const TAG: u8 = 0xd5;

pub const fn split(held: u8) -> Option<(u8, u8)> {
    if held < 2 {
        return None;
    }
    let grant = grant_half(held);
    Some((held - grant, grant))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Data {
    Grant { count: u8, value: u16 },
    Deliver { value: u16 },
    Ack { direct: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub message: u16,
    pub data: Data,
}

impl Frame {
    pub fn count(self) -> Option<u8> {
        match self.data {
            Data::Grant { count, .. } => Some(count),
            Data::Deliver { .. } => Some(1),
            Data::Ack { .. } => None,
        }
    }

    pub fn encode(self) -> [u8; 7] {
        let [m0, m1] = self.message.to_le_bytes();
        let (kind, count, value) = match self.data {
            Data::Grant { count, value } => (1, count, value),
            Data::Deliver { value } => (2, 1, value),
            Data::Ack { direct } => (3, u8::from(direct), 0),
        };
        let [v0, v1] = value.to_le_bytes();
        [TAG, kind, m0, m1, count, v0, v1]
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let [TAG, kind, m0, m1, count, v0, v1] = bytes else {
            return None;
        };
        let message = u16::from_le_bytes([*m0, *m1]);
        let value = u16::from_le_bytes([*v0, *v1]);
        let data = match (*kind, *count, value) {
            (1, count @ 1..=u8::MAX, value) => Data::Grant { count, value },
            (2, 1, value) => Data::Deliver { value },
            (3, direct @ 0..=1, 0) => Data::Ack {
                direct: direct == 1,
            },
            _ => return None,
        };
        Some(Self { message, data })
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Receipt {
    pub value: Option<u16>,
    pub ack: Option<Frame>,
}

pub struct Carrier {
    own: NodeId,
    source: NodeId,
    destination: NodeId,
    budget: u8,
    message: u16,
    value: Option<u16>,
    held: u8,
    pending: [Option<Frame>; NodeId::COUNT],
    accepted: [Option<Frame>; NodeId::COUNT],
    spent: NodeSet,
    delivered: bool,
}

impl Carrier {
    pub fn new(
        own: NodeId,
        source: NodeId,
        destination: NodeId,
        budget: u8,
        message: u16,
        value: Option<u16>,
    ) -> Option<Self> {
        if source == destination || budget == 0 || (own == source && value.is_none()) {
            return None;
        }
        Some(Self {
            own,
            source,
            destination,
            budget,
            message,
            value: if own == source { value } else { None },
            held: if own == source { budget } else { 0 },
            pending: [None; NodeId::COUNT],
            accepted: [None; NodeId::COUNT],
            spent: NodeSet::default(),
            delivered: false,
        })
    }

    pub fn held(&self) -> u8 {
        self.held
    }
    pub fn delivered(&self) -> bool {
        self.delivered
    }
    pub fn pending(&self, peer: NodeId) -> Option<u8> {
        self.pending[peer.index()].and_then(Frame::count)
    }
    pub fn accepted(&self, peer: NodeId) -> Option<u8> {
        self.accepted[peer.index()].and_then(Frame::count)
    }

    pub fn contact(&mut self, peer: NodeId, peer_has_copy: bool) -> Option<Frame> {
        if peer == self.own {
            return None;
        }
        let index = peer.index();
        if self.pending[index].is_some() {
            return self.pending[index];
        }
        if self.spent.contains(peer) || self.held == 0 {
            return None;
        }
        let value = self.value?;
        let (remaining, data) = if peer == self.destination {
            (self.held - 1, Data::Deliver { value })
        } else {
            if peer == self.source || peer_has_copy {
                return None;
            }
            let (remaining, count) = split(self.held)?;
            (remaining, Data::Grant { count, value })
        };
        let frame = Frame {
            message: self.message,
            data,
        };
        self.held = remaining;
        self.pending[index] = Some(frame);
        self.spent.insert(peer);
        Some(frame)
    }

    pub fn receive(&mut self, peer: NodeId, frame: Frame) -> Receipt {
        if peer == self.own || frame.message != self.message {
            return Receipt::default();
        }
        let index = peer.index();
        let (direct, count, value) = match frame.data {
            Data::Ack { direct } => {
                let expected =
                    self.pending[index].map(|pending| matches!(pending.data, Data::Deliver { .. }));
                if expected == Some(direct) {
                    self.pending[index] = None;
                }
                return Receipt::default();
            }
            Data::Grant { count, value } if count > 0 && count <= self.budget / 2 => {
                (false, count, value)
            }
            Data::Deliver { value } => (true, 1, value),
            _ => return Receipt::default(),
        };
        if peer == self.destination || direct != (self.own == self.destination) {
            return Receipt::default();
        }
        let ack = Frame {
            message: self.message,
            data: Data::Ack { direct },
        };
        if let Some(saved) = self.accepted[index] {
            return Receipt {
                value: None,
                ack: (saved == frame).then_some(ack),
            };
        }
        if (!direct && (self.own == self.source || self.accepted.iter().any(Option::is_some)))
            || self.value.is_some_and(|known| known != value)
        {
            return Receipt::default();
        }
        self.accepted[index] = Some(frame);
        self.value = Some(value);
        if direct {
            let first = !self.delivered;
            self.delivered = true;
            Receipt {
                value: first.then_some(value),
                ack: Some(ack),
            }
        } else {
            self.held += count;
            Receipt {
                value: None,
                ack: Some(ack),
            }
        }
    }
}

pub struct Demo(Carrier);

impl Demo {
    pub fn for_demo(id: NodeId) -> Self {
        Self(Carrier::new(id, NodeId::A, NodeId::letter(b'E'), 7, 77, Some(125)).unwrap())
    }

    fn contact(&mut self, peer: NodeId, has_copy: bool, emit: &mut dyn FnMut(Action<'_>)) {
        if let Some(frame) = self.0.contact(peer, has_copy) {
            emit(Action::Unicast {
                to: peer,
                bytes: &frame.encode(),
            });
        }
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => {
                let schedule: &[(u32, u8)] = match self.0.own.byte() {
                    b'A' => &[(100, b'B'), (600, b'C')],
                    b'B' => &[(400, b'D')],
                    b'D' => &[(900, b'E')],
                    _ => &[],
                };
                for &(after_ms, id) in schedule {
                    emit(Action::SetTimer { after_ms, id });
                }
            }
            Event::Timer(peer) => {
                if let Some(id) = NodeId::from_byte(peer) {
                    self.contact(id, false, emit);
                }
            }
            Event::Local([peer, known]) => {
                if let Some(id) = NodeId::from_byte(*peer) {
                    self.contact(id, *known == 1, emit);
                }
            }
            Event::Receive { from, bytes } => {
                if let Some(frame) = Frame::decode(bytes) {
                    let receipt = self.0.receive(from, frame);
                    if let Some(value) = receipt.value {
                        emit(Action::Report(format_args!("delivered value={value}")));
                    }
                    if let Some(ack) = receipt.ack {
                        emit(Action::Unicast {
                            to: from,
                            bytes: &ack.encode(),
                        });
                    }
                }
            }
            _ => {}
        }
    }
}
