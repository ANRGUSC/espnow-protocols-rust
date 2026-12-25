#![no_std]

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

pub mod transition;

#[derive(Clone, Copy)]
pub struct Share {
    pub transfer: u8,
    pub sum: u32,
    pub weight: u32,
}

impl Share {
    fn packet(self) -> [u8; 9] {
        let [a, b, c, d] = self.sum.to_le_bytes();
        let [e, f, g, h] = self.weight.to_le_bytes();
        [self.transfer, a, b, c, d, e, f, g, h]
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        let [transfer, a, b, c, d, e, f, g, h] = bytes else {
            return None;
        };
        Some(Self {
            transfer: *transfer,
            sum: u32::from_le_bytes([*a, *b, *c, *d]),
            weight: u32::from_le_bytes([*e, *f, *g, *h]),
        })
    }
}

pub type Demo = PushSum;

pub struct PushSum {
    peers: NodeSet,
    pub sum: u32,
    pub weight: u32,
    pub sent: u8,
    receipts: [u32; NodeId::COUNT],
}

impl PushSum {
    pub fn new(id: NodeId, peers: &[NodeId], sum: u32, weight: u32) -> Option<Self> {
        (peers.len() < NodeId::COUNT
            && !peers.contains(&id)
            && sum <= transition::MAX_MASS
            && (1..=transition::MAX_MASS).contains(&weight))
        .then(|| Self {
            peers: peers.iter().copied().collect(),
            sum,
            weight,
            sent: 0,
            receipts: [0; NodeId::COUNT],
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        let peer = if id == NodeId::A {
            NodeId::letter(b'B')
        } else {
            NodeId::A
        };
        Self::new(id, &[peer], (id.index() as u32 + 1) * 512, 256).unwrap()
    }

    pub fn push(&mut self, target: NodeId) -> Option<Share> {
        if !self.peers.contains(target) || self.sent == 32 || self.weight < 2 {
            return None;
        }
        let (kept_sum, sum) = transition::split(self.sum);
        let (kept_weight, weight) = transition::split(self.weight);
        self.sum = kept_sum;
        self.weight = kept_weight;
        self.sent += 1;
        Some(Share {
            transfer: self.sent,
            sum,
            weight,
        })
    }

    pub fn receive(&mut self, origin: NodeId, share: Share) -> bool {
        if !self.peers.contains(origin)
            || !(1..=32).contains(&share.transfer)
            || !transition::accepts(self.sum, self.weight, share.sum, share.weight)
        {
            return false;
        }
        let mask = 1_u32 << (share.transfer - 1);
        let seen = &mut self.receipts[origin.index()];
        if *seen & mask != 0 {
            return false;
        }
        *seen |= mask;
        self.sum += share.sum;
        self.weight += share.weight;
        true
    }
}

impl Protocol for PushSum {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => emit(Action::SetTimer {
                after_ms: 200,
                id: 0,
            }),
            Event::Timer(0) => {
                if let Some(to) = self.peers.iter().next() {
                    if let Some(share) = self.push(to) {
                        emit(Action::Unicast {
                            to,
                            bytes: &share.packet(),
                        });
                        emit(Action::SetTimer {
                            after_ms: 1_000,
                            id: 0,
                        });
                    }
                }
            }
            Event::Receive { from, bytes } => {
                if let Some(share) = Share::decode(bytes) {
                    if self.receive(from, share) {
                        emit(Action::Report(format_args!(
                            "sum {}, weight {}",
                            self.sum, self.weight
                        )));
                    }
                }
            }
            _ => {}
        }
    }
}
