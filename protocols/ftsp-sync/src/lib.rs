#![no_std]

use protocol_api::{Action, Event, NodeId, NodeSet, Protocol};

pub mod transition;
use transition::MAX_TICK;

const SAMPLES: usize = 4;

#[derive(Clone, Copy)]
pub struct Beacon {
    pub root: NodeId,
    pub sequence: u16,
    pub root_tick: i64,
}

impl Beacon {
    fn encode(self) -> [u8; 7] {
        let [a, b] = self.sequence.to_le_bytes();
        let [c, d, e, f] = (self.root_tick as u32).to_le_bytes();
        [self.root.byte(), a, b, c, d, e, f]
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        let [root, a, b, c, d, e, f] = bytes else {
            return None;
        };
        Some(Self {
            root: NodeId::from_byte(*root)?,
            sequence: u16::from_le_bytes([*a, *b]),
            root_tick: u32::from_le_bytes([*c, *d, *e, *f]) as i64,
        })
    }
}

struct Fit {
    slope: i64,
    denominator: i64,
    sum_x: i64,
    sum_y: i64,
}

fn fit(samples: &[(i64, i64)]) -> Option<Fit> {
    let &(origin_x, origin_y) = samples.first()?;
    let (mut sum_x, mut sum_y, mut sum_xx, mut sum_xy) = (0, 0, 0, 0);
    for &(local, reference) in samples {
        let (x, y) = (local - origin_x, reference - origin_y);
        sum_x += x;
        sum_y += y;
        sum_xx += x * x;
        sum_xy += x * y;
    }
    let count = samples.len() as i64;
    let slope = count * sum_xy - sum_x * sum_y;
    let denominator = count * sum_xx - sum_x * sum_x;
    transition::slope_supported(slope, denominator).then_some(Fit {
        slope,
        denominator,
        sum_x,
        sum_y,
    })
}

pub type Demo = SyncNode;

pub struct SyncNode {
    id: NodeId,
    root: NodeId,
    peers: NodeSet,
    offset: i64,
    ppm: i64,
    holdover: i64,
    pub sequence: u16,
    pub relayed: u16,
    samples: [(i64, i64); SAMPLES],
    count: usize,
    last_ms: u64,
}

impl SyncNode {
    pub fn new(
        id: NodeId,
        root: NodeId,
        peers: &[NodeId],
        offset: i64,
        ppm: i64,
        holdover: i64,
    ) -> Option<Self> {
        if peers.len() >= NodeId::COUNT
            || peers.contains(&id)
            || !(0..=MAX_TICK).contains(&offset)
            || !(-100_000..=100_000).contains(&ppm)
            || !(0..=MAX_TICK).contains(&holdover)
        {
            return None;
        }
        Some(Self {
            id,
            root,
            peers: peers.iter().copied().collect(),
            offset,
            ppm,
            holdover,
            sequence: 0,
            relayed: 0,
            samples: [(0, 0); SAMPLES],
            count: 0,
            last_ms: 0,
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        let candidates = [NodeId::A, NodeId::letter(b'B'), NodeId::letter(b'C')];
        let mut peers = [NodeId::A; 3];
        let mut count = 0;
        for peer in candidates {
            if peer != id {
                peers[count] = peer;
                count += 1;
            }
        }
        let (offset, ppm) = if id == NodeId::A { (0, 0) } else { (5, 10_000) };
        Self::new(id, NodeId::A, &peers[..count], offset, ppm, 2000).unwrap()
    }

    pub fn samples(&self) -> &[(i64, i64)] {
        &self.samples[..self.count]
    }

    pub fn local_at(&self, at: u64) -> i64 {
        let at = i64::try_from(at).unwrap_or(i64::MAX);
        self.offset
            .saturating_add(at.saturating_mul(1_000_000 + self.ppm) / 1_000_000)
    }

    pub fn receive(
        &mut self,
        from: NodeId,
        beacon: Beacon,
        local: i64,
        delay: i64,
    ) -> Option<(i64, i64)> {
        if self.id == self.root
            || !self.peers.contains(from)
            || self.root != beacon.root
            || beacon.sequence <= self.sequence
            || !(0..=100).contains(&delay)
            || !(0..=MAX_TICK - delay).contains(&beacon.root_tick)
            || !(0..=MAX_TICK).contains(&local)
        {
            return None;
        }
        let reference = beacon.root_tick + delay;
        if let Some(&(last_local, last_root)) = self.samples().last() {
            if !transition::accepts_spacing(last_local, last_root, local, reference) {
                return None;
            }
        }
        let mut samples = self.samples;
        let count = if self.count == SAMPLES {
            samples.rotate_left(1);
            SAMPLES
        } else {
            self.count + 1
        };
        samples[count - 1] = (local, reference);
        if count > 1 {
            fit(&samples[..count])?;
        }
        self.samples = samples;
        self.count = count;
        self.sequence = beacon.sequence;
        Some((local, reference))
    }

    pub fn estimate(&self, local: i64) -> Option<i64> {
        if !(0..=MAX_TICK).contains(&local) {
            return None;
        }
        if self.id == self.root {
            return Some(local);
        }
        let samples = self.samples();
        let age = u32::try_from(local - samples.last()?.0).ok()?;
        if samples.len() < 2 || !transition::holdover_fresh(age, self.holdover as u32) {
            return None;
        }
        let Fit {
            slope,
            denominator,
            sum_x,
            sum_y,
        } = fit(samples)?;
        let (origin_x, origin_y) = samples[0];
        let count = samples.len() as i64;
        let numerator = sum_y * denominator + slope * (count * (local - origin_x) - sum_x);
        Some(origin_y + numerator.div_euclid(count * denominator))
    }

    pub fn beacon(&mut self, local: i64) -> Option<Beacon> {
        let root_tick = self.estimate(local)?;
        if !(0..=MAX_TICK).contains(&root_tick) {
            return None;
        }
        if self.id == self.root {
            self.sequence = self.sequence.checked_add(1)?;
        } else if self.sequence == self.relayed {
            return None;
        }
        self.relayed = self.sequence;
        Some(Beacon {
            root: self.root,
            sequence: self.sequence,
            root_tick,
        })
    }
}

impl Protocol for SyncNode {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let now = if matches!(event, Event::Timer(0)) {
            self.last_ms.saturating_add(1000)
        } else {
            self.last_ms
        };
        self.on_timed_event(now, event, emit);
    }

    fn on_timed_event(&mut self, now_ms: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        self.last_ms = now_ms;
        let local = self.local_at(now_ms);
        match event {
            Event::Start => emit(Action::SetTimer {
                after_ms: 1000,
                id: 0,
            }),
            Event::Timer(0) => {
                if let Some(beacon) = self.beacon(local) {
                    emit(Action::Broadcast(&beacon.encode()));
                }
                if local <= MAX_TICK {
                    emit(Action::SetTimer {
                        after_ms: 1000,
                        id: 0,
                    });
                }
            }
            Event::Receive { from, bytes } => {
                if let Some(beacon) = Beacon::decode(bytes) {
                    if let Some((local, root)) = self.receive(from, beacon, local, 0) {
                        emit(Action::Report(format_args!(
                            "sample local {local}, root {root}"
                        )));
                    }
                }
            }
            Event::Local(_) => {
                if let Some(tick) = self.estimate(local) {
                    emit(Action::Report(format_args!("root clock {tick}")));
                }
            }
            _ => {}
        }
    }
}
