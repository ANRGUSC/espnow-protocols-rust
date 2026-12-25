//! Shared collection wire and accounting used by the CTP and BCP variants.

use protocol_api::{Action, NodeId};

use crate::Mark;
use crate::{advance, read_u16, write_u16, Estimator, Frame, DEFAULT_TTL_MS, MAX_PEERS};

pub const MAX_HOPS: u8 = 15;
pub const SINK: NodeId = NodeId::letter(b'D');

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Item {
    pub origin: NodeId,
    pub epoch: u16,
    pub sequence: u16,
    pub value: u16,
    pub hops: u8,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Advertisement {
    pub mark: Mark,
    pub value: u16,
    at: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct Envelope {
    pub mark: Mark,
    pub item: Item,
    pub rank: Option<u16>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    QueueFull,
    NoRoute,
    InconsistentGradient,
    HopLimit,
    SequenceExhausted,
}

impl DropReason {
    pub const fn name(self) -> &'static str {
        match self {
            Self::QueueFull => "queue-full",
            Self::NoRoute => "no-route",
            Self::InconsistentGradient => "inconsistent-gradient",
            Self::HopLimit => "hop-limit",
            Self::SequenceExhausted => "sequence-exhausted",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Score {
    pub peer: NodeId,
    pub backlog: u8,
    pub etx: u16,
    pub value: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Choice {
    pub peer: Option<NodeId>,
    pub backlog: u8,
    pub scores: [Option<Score>; NodeId::COUNT],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Output<'a> {
    Broadcast(Frame),
    Send {
        to: NodeId,
        frame: Frame,
    },
    Route {
        parent: Option<NodeId>,
        cost: Option<u16>,
    },
    Drop {
        item: Item,
        reason: DropReason,
    },
    Deliver(Item),
    Decide(&'a Choice),
}

pub fn emit_protocol(output: Output<'_>, emit: &mut dyn FnMut(Action<'_>)) {
    match output {
        Output::Broadcast(frame) => emit(Action::Broadcast(frame.as_slice())),
        Output::Send { to, frame } => emit(Action::Unicast {
            to,
            bytes: frame.as_slice(),
        }),
        Output::Route { parent, cost } => emit(Action::Report(format_args!(
            "parent={parent:?}, rank={cost:?}"
        ))),
        Output::Drop { item, reason } => emit(Action::Report(format_args!(
            "drop {}:{} ({})",
            item.origin,
            item.sequence,
            reason.name()
        ))),
        Output::Deliver(item) => emit(Action::Report(format_args!(
            "deliver {}:{} value={}",
            item.origin, item.sequence, item.value
        ))),
        Output::Decide(choice) => emit(Action::Report(format_args!(
            "backlog={} chosen={:?}",
            choice.backlog, choice.peer
        ))),
    }
}

impl Default for Ledger {
    fn default() -> Self {
        Self {
            injected: 0,
            sent: 0,
            delivered: 0,
            dropped: 0,
            duplicates: 0,
            incoming: [Mark::default(); NodeId::COUNT],
        }
    }
}
pub struct Ledger {
    pub injected: u32,
    pub sent: u32,
    pub delivered: u32,
    pub dropped: u32,
    pub duplicates: u32,
    incoming: [Mark; NodeId::COUNT],
}

pub struct Base {
    pub estimator: Estimator,
    pub sink: NodeId,
    pub ledger: Ledger,
    pub ads: [Advertisement; NodeId::COUNT],
    ad_ttl: u32,
    tx: Option<u16>,
    origin: Option<u16>,
    advertised: Option<u16>,
}

impl Base {
    pub fn new(
        id: NodeId,
        epoch: u16,
        ttl: u32,
        capacity: u8,
        sink: NodeId,
        ad_ttl: u32,
    ) -> Option<Self> {
        if ad_ttl == 0 || ad_ttl > i32::MAX as u32 {
            return None;
        }
        Some(Self {
            estimator: Estimator::new(id, epoch, ttl, capacity)?,
            sink,
            ad_ttl,
            ledger: Ledger::default(),
            ads: [Advertisement::default(); NodeId::COUNT],
            tx: None,
            origin: None,
            advertised: None,
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        Self::new(id, 1, DEFAULT_TTL_MS, MAX_PEERS, SINK, DEFAULT_TTL_MS)
            .expect("valid demo collection limits")
    }

    pub fn parse_ad(&self, tag: u8, sender: NodeId, raw: &[u8]) -> Option<Advertisement> {
        if sender == self.estimator.id || raw.len() != 8 || raw[0] != tag || raw[1] != sender.byte()
        {
            return None;
        }
        let epoch = read_u16(raw, 2);
        if epoch == 0 {
            return None;
        }
        Some(Advertisement {
            mark: Mark {
                epoch,
                sequence: read_u16(raw, 4),
            },
            value: read_u16(raw, 6),
            at: self.estimator.now,
        })
    }

    pub fn update_ad(&mut self, sender: NodeId, ad: Advertisement) {
        let current = &mut self.ads[sender.index()];
        if ad.mark > current.mark {
            *current = ad;
        }
    }

    pub fn fresh_cost(&self, id: NodeId) -> Option<u16> {
        let sample = self.estimator.sample(id)?;
        let ad = self.ads[id.index()];
        if ad.mark.epoch != sample.epoch || self.estimator.now - ad.at >= u64::from(self.ad_ttl) {
            return None;
        }
        sample.link_cost()
    }

    pub fn parse_data(
        &self,
        tag: u8,
        sender: NodeId,
        raw: &[u8],
        has_cost: bool,
    ) -> Option<Envelope> {
        if sender == self.estimator.id
            || raw.len() != if has_cost { 17 } else { 15 }
            || raw[0] != tag
            || raw[1] != sender.byte()
            || raw[6] != self.estimator.id.byte()
            || raw[14] == 0
            || raw[14] > MAX_HOPS
        {
            return None;
        }
        let epoch = read_u16(raw, 2);
        let origin_epoch = read_u16(raw, 8);
        if epoch == 0 || origin_epoch == 0 {
            return None;
        }
        Some(Envelope {
            mark: Mark {
                epoch,
                sequence: read_u16(raw, 4),
            },
            item: Item {
                origin: NodeId::from_byte(raw[7])?,
                epoch: origin_epoch,
                sequence: read_u16(raw, 10),
                value: read_u16(raw, 12),
                hops: raw[14],
            },
            rank: has_cost.then(|| read_u16(raw, 15)),
        })
    }

    pub fn record(&mut self, sender: NodeId, envelope: Envelope) -> bool {
        let known = &mut self.ledger.incoming[sender.index()];
        if envelope.mark <= *known {
            self.ledger.duplicates = self.ledger.duplicates.saturating_add(1);
            return false;
        }
        *known = envelope.mark;
        true
    }

    pub fn inject(&mut self, value: u16) -> Option<Item> {
        let sequence = advance(&mut self.origin)?;
        self.ledger.injected += 1;
        Some(Item {
            origin: self.estimator.id,
            epoch: self.estimator.epoch,
            sequence,
            value,
            hops: 0,
        })
    }

    pub fn drop_item(&mut self, item: Item, reason: DropReason) -> Output<'static> {
        self.ledger.dropped = self.ledger.dropped.saturating_add(1);
        Output::Drop { item, reason }
    }

    pub fn deliver(&mut self, item: Item) -> Output<'static> {
        self.ledger.delivered = self.ledger.delivered.saturating_add(1);
        Output::Deliver(item)
    }

    pub fn send(&mut self, tag: u8, to: NodeId, item: Item, rank: Option<u16>) -> Output<'static> {
        if item.hops >= MAX_HOPS {
            return self.drop_item(item, DropReason::HopLimit);
        }
        let Some(sequence) = advance(&mut self.tx) else {
            return self.drop_item(item, DropReason::SequenceExhausted);
        };
        let mut raw = [0; 19];
        raw[0] = tag;
        raw[1] = self.estimator.id.byte();
        write_u16(&mut raw, 2, self.estimator.epoch);
        write_u16(&mut raw, 4, sequence);
        raw[6] = to.byte();
        raw[7] = item.origin.byte();
        write_u16(&mut raw, 8, item.epoch);
        write_u16(&mut raw, 10, item.sequence);
        write_u16(&mut raw, 12, item.value);
        raw[14] = item.hops + 1;
        let len = if let Some(cost) = rank {
            write_u16(&mut raw, 15, cost);
            17
        } else {
            15
        };
        self.ledger.sent += 1;
        Output::Send {
            to,
            frame: Frame::new(raw, len),
        }
    }

    pub fn announce(&mut self, tag: u8, value: u16) -> Option<Output<'static>> {
        let sequence = advance(&mut self.advertised)?;
        let mut raw = [0; 19];
        raw[0] = tag;
        raw[1] = self.estimator.id.byte();
        write_u16(&mut raw, 2, self.estimator.epoch);
        write_u16(&mut raw, 4, sequence);
        write_u16(&mut raw, 6, value);
        Some(Output::Broadcast(Frame::new(raw, 8)))
    }
}
