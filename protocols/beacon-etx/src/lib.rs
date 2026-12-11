#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

pub mod collection;
pub mod window;

use window::{expected, window_after, WINDOW};

const TAG: u8 = 0xe1;
pub const MAX_PEERS: u8 = 8;
pub const DEFAULT_TTL_MS: u32 = 25_000;
pub const PULSE: u8 = 0;
pub const PULSE_MS: u32 = 1_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    bytes: [u8; 19],
    len: u8,
}

impl Frame {
    const fn new(bytes: [u8; 19], len: u8) -> Self {
        Self { bytes, len }
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mark {
    pub epoch: u16,
    pub sequence: u16,
}

pub fn read_u16(bytes: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes([bytes[offset], bytes[offset + 1]])
}

pub fn write_u16(bytes: &mut [u8], offset: usize, value: u16) {
    bytes[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

pub fn advance(sequence: &mut Option<u16>) -> Option<u16> {
    let next = match *sequence {
        Some(previous) => previous.checked_add(1)?,
        None => 0,
    };
    *sequence = Some(next);
    Some(next)
}

pub fn node_at(index: usize) -> NodeId {
    NodeId::letter(b'A' + index as u8)
}

#[derive(Clone, Copy, Debug, Default)]
struct Peer {
    mark: Mark,
    bits: u32,
    at: u64,
    present: bool,
    feedback: Option<Feedback>,
}

#[derive(Clone, Copy, Debug)]
struct Feedback {
    end: u16,
    count: u8,
    at: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input<'a> {
    Probe,
    Receive { from: NodeId, bytes: &'a [u8] },
    Tick,
    Advertise,
    Service,
    Inject(u16),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sample {
    pub epoch: u16,
    pub end: u16,
    pub incoming: (u8, u8),
    pub outgoing: Option<(u8, u8)>,
}

impl Sample {
    pub fn link_cost(self) -> Option<u16> {
        let (outgoing, expected) = self.outgoing?;
        window::acknowledged_cost(self.incoming.0, self.incoming.1, outgoing, expected)
    }
}

pub struct Estimator {
    pub id: NodeId,
    pub epoch: u16,
    pub now: u64,
    pub sequence: Option<u16>,
    ttl: u32,
    capacity: u8,
    cursor: usize,
    peers: [Peer; NodeId::COUNT],
}

impl Estimator {
    pub fn new(id: NodeId, epoch: u16, ttl: u32, capacity: u8) -> Option<Self> {
        if epoch == 0 || ttl == 0 || ttl > i32::MAX as u32 || capacity == 0 || capacity > MAX_PEERS
        {
            return None;
        }
        Some(Self {
            id,
            epoch,
            now: 0,
            sequence: None,
            ttl,
            capacity,
            cursor: NodeId::COUNT - 1,
            peers: [Peer::default(); NodeId::COUNT],
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        Self::new(id, 1, DEFAULT_TTL_MS, MAX_PEERS).expect("valid demo estimator limits")
    }

    pub fn step(&mut self, now: u64, event: Input<'_>) -> Option<Frame> {
        if now < self.now {
            return None;
        }
        self.now = now;
        for peer in &mut self.peers {
            if peer.present && self.now - peer.at >= u64::from(self.ttl) {
                peer.present = false;
            }
        }
        match event {
            Input::Probe => self.probe(),
            Input::Receive { from, bytes } => {
                self.receive(from, bytes);
                None
            }
            _ => None,
        }
    }

    fn probe(&mut self) -> Option<Frame> {
        let seq = advance(&mut self.sequence)?;
        let mut raw = [0; 19];
        raw[0] = TAG;
        raw[1] = self.id.byte();
        write_u16(&mut raw, 2, self.epoch);
        write_u16(&mut raw, 4, seq);
        let start = self.cursor;
        for offset in 1..=NodeId::COUNT {
            let index = (start + offset) % NodeId::COUNT;
            let peer = self.peers[index];
            if !peer.present {
                continue;
            }
            let report = 7 + usize::from(raw[6]) * 6;
            raw[report] = node_at(index).byte();
            write_u16(&mut raw, report + 1, peer.mark.epoch);
            write_u16(&mut raw, report + 3, peer.mark.sequence);
            raw[report + 5] = peer.bits.count_ones() as u8;
            self.cursor = index;
            raw[6] += 1;
            if raw[6] == 2 {
                break;
            }
        }
        Some(Frame::new(raw, 7 + raw[6] * 6))
    }

    fn receive(&mut self, from: NodeId, raw: &[u8]) {
        let Some(mark) = beacon_mark(self.id, from, raw) else {
            return;
        };
        let index = from.index();
        let previous = self.peers[index];
        if mark.epoch < previous.mark.epoch || (!previous.present && mark <= previous.mark) {
            return;
        }
        if !previous.present
            && self.peers.iter().filter(|peer| peer.present).count() >= usize::from(self.capacity)
        {
            if let Some(victim) = self
                .peers
                .iter_mut()
                .filter(|peer| peer.present)
                .min_by_key(|peer| peer.at)
            {
                victim.present = false;
            }
        }
        let peer = &mut self.peers[index];
        if !previous.present || mark.epoch > previous.mark.epoch {
            *peer = Peer {
                mark,
                bits: 1,
                at: self.now,
                present: true,
                feedback: None,
            };
        } else {
            let (high, bits) = window_after(peer.mark.sequence, peer.bits, mark.sequence);
            peer.bits = bits;
            if mark.sequence <= peer.mark.sequence {
                return;
            }
            peer.mark.sequence = high;
            peer.at = self.now;
        }
        let Some(last) = self.sequence else {
            return;
        };
        for report in raw[7..].chunks_exact(6) {
            let end = read_u16(report, 3);
            let count = report[5];
            if report[0] == self.id.byte()
                && read_u16(report, 1) == self.epoch
                && end <= last
                && last - end < WINDOW
                && peer
                    .feedback
                    .is_none_or(|known| (end, count) > (known.end, known.count))
            {
                peer.feedback = Some(Feedback {
                    end,
                    count,
                    at: self.now,
                });
            }
        }
    }

    pub fn sample(&self, id: NodeId) -> Option<Sample> {
        let peer = self.peers[id.index()];
        if !peer.present {
            return None;
        }
        let outgoing = peer.feedback.filter(|feedback| {
            self.now - feedback.at < u64::from(self.ttl)
                && self
                    .sequence
                    .and_then(|sequence| sequence.checked_sub(feedback.end))
                    .is_some_and(|age| age < WINDOW)
        });
        Some(Sample {
            epoch: peer.mark.epoch,
            end: peer.mark.sequence,
            incoming: (peer.bits.count_ones() as u8, expected(peer.mark.sequence)),
            outgoing: outgoing.map(|feedback| (feedback.count, expected(feedback.end))),
        })
    }
}

fn beacon_mark(own: NodeId, sender: NodeId, raw: &[u8]) -> Option<Mark> {
    if own == sender
        || raw.len() < 7
        || raw[0] != TAG
        || raw[1] != sender.byte()
        || raw[6] > 2
        || raw.len() != 7 + usize::from(raw[6]) * 6
        || (raw[6] == 2 && raw[7] == raw[13])
    {
        return None;
    }
    let epoch = read_u16(raw, 2);
    if epoch == 0 {
        return None;
    }
    for report in raw[7..].chunks_exact(6) {
        if NodeId::from_byte(report[0]).is_none()
            || report[0] == sender.byte()
            || read_u16(report, 1) == 0
            || report[5] > expected(read_u16(report, 3))
        {
            return None;
        }
    }
    Some(Mark {
        epoch,
        sequence: read_u16(raw, 4),
    })
}

pub fn schedule_first(id: NodeId, emit: &mut dyn FnMut(Action<'_>)) {
    emit(Action::SetTimer {
        after_ms: 100 + id.index() as u32 * 30,
        id: PULSE,
    });
}

pub fn schedule_next(emit: &mut dyn FnMut(Action<'_>)) {
    emit(Action::SetTimer {
        after_ms: PULSE_MS,
        id: PULSE,
    });
}

pub struct Demo(pub Estimator);

impl Demo {
    pub fn for_demo(id: NodeId) -> Self {
        Self(Estimator::for_demo(id))
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let now = self
            .0
            .now
            .saturating_add(if matches!(event, Event::Timer(PULSE)) {
                u64::from(PULSE_MS)
            } else {
                0
            });
        self.on_timed_event(now, event, emit);
    }

    fn on_timed_event(&mut self, now: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => schedule_first(self.0.id, emit),
            Event::Timer(PULSE) => {
                if let Some(frame) = self.0.step(now, Input::Probe) {
                    emit(Action::Broadcast(frame.as_slice()));
                }
                schedule_next(emit);
            }
            Event::Receive { from, bytes } => {
                self.0.step(now, Input::Receive { from, bytes });
            }
            _ => {
                self.0.step(now, Input::Tick);
            }
        }
    }
}
