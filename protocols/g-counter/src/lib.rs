#![no_std]

//! State-based G-counter. See Shapiro et al., RR-7506, section 3.1.2.
//! Replica identities, roster and group are stable for a run. Reboot
//! recovery requires restoring the replica's own component.

use protocol_api::{Action, Event, NodeId, Protocol, MAX_PACKET_LEN};

pub const CAPACITY: usize = NodeId::COUNT;
pub const WIRE_CAPACITY: usize = 4 + 4 * CAPACITY;
const PAGE_TAG: u8 = 0xfc;
const PAGE_WORDS: usize = (MAX_PACKET_LEN - 5) / 4;
const WIRE_TAG: u8 = 0xfd;

mod transition;

pub use transition::merge_word;

pub const fn add_word(current: u32, amount: u32) -> Option<u32> {
    if amount == 0 {
        None
    } else {
        current.checked_add(amount)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Summary {
    pub group: u16,
    count: usize,
    words: [u32; CAPACITY],
}

impl Summary {
    pub fn new(group: u16, values: &[u32]) -> Option<Self> {
        if values.is_empty() || values.len() > CAPACITY {
            return None;
        }
        let mut words = [0; CAPACITY];
        words[..values.len()].copy_from_slice(values);
        Some(Self {
            group,
            count: values.len(),
            words,
        })
    }

    pub fn components(&self) -> &[u32] {
        &self.words[..self.count]
    }

    /// Emit transport-sized frames. Each page merges independently by max.
    pub fn frames(&self, mut emit: impl FnMut(&[u8])) {
        if 4 + self.count * 4 <= MAX_PACKET_LEN {
            emit(self.encode(&mut [0; WIRE_CAPACITY]));
            return;
        }
        let [lo, hi] = self.group.to_le_bytes();
        let mut frame = [0; MAX_PACKET_LEN];
        for (page, words) in self.components().chunks(PAGE_WORDS).enumerate() {
            frame[..5].copy_from_slice(&[
                PAGE_TAG,
                lo,
                hi,
                self.count as u8,
                (page * PAGE_WORDS) as u8,
            ]);
            for (slot, word) in frame[5..].chunks_exact_mut(4).zip(words) {
                slot.copy_from_slice(&word.to_le_bytes());
            }
            emit(&frame[..5 + 4 * words.len()]);
        }
    }

    /// Contiguous storage format. Count byte zero denotes 256 components.
    /// For radio packets use frames() instead.
    pub fn encode<'a>(&self, buffer: &'a mut [u8; WIRE_CAPACITY]) -> &'a [u8] {
        let group = self.group.to_le_bytes();
        buffer[..4].copy_from_slice(&[WIRE_TAG, group[0], group[1], self.count as u8]);
        for (slot, word) in buffer[4..].chunks_exact_mut(4).zip(self.components()) {
            slot.copy_from_slice(&word.to_le_bytes());
        }
        &buffer[..4 + 4 * self.count]
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let count = match *bytes.get(3)? {
            0 => CAPACITY,
            n => usize::from(n),
        };
        let (start, data) = match bytes[0] {
            WIRE_TAG if bytes.len() == 4 + 4 * count => (0, &bytes[4..]),
            PAGE_TAG if 4 + 4 * count > MAX_PACKET_LEN => {
                let start = usize::from(*bytes.get(4)?);
                if start >= count
                    || start % PAGE_WORDS != 0
                    || bytes.len() != 5 + 4 * PAGE_WORDS.min(count - start)
                {
                    return None;
                }
                (start, &bytes[5..])
            }
            _ => return None,
        };
        // Zero is the identity for max, including for the local component.
        let mut words = [0; CAPACITY];
        for (word, slot) in words[start..].iter_mut().zip(data.chunks_exact(4)) {
            *word = u32::from_le_bytes([slot[0], slot[1], slot[2], slot[3]]);
        }
        Some(Self {
            group: u16::from_le_bytes([bytes[1], bytes[2]]),
            count,
            words,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wake {
    pub token: u32,
    pub at: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimerPlan {
    Wake(Wake),
    Exhausted,
}

pub struct Counter {
    roster: [NodeId; CAPACITY],
    index: usize,
    data: Summary,
    period_ms: u32,
    token: u32,
    due: Option<u64>,
}

impl Counter {
    pub fn new(
        id: NodeId,
        roster: &[NodeId],
        group: u16,
        period_ms: u32,
        initial: &[u32],
    ) -> Option<Self> {
        if roster.len() != initial.len()
            || period_ms == 0
            || roster.windows(2).any(|pair| pair[0] >= pair[1])
        {
            return None;
        }
        let data = Summary::new(group, initial)?;
        let index = roster.iter().position(|entry| *entry == id)?;
        let mut table = [NodeId::A; CAPACITY];
        table[..roster.len()].copy_from_slice(roster);
        Some(Self {
            roster: table,
            index,
            data,
            period_ms,
            token: 0,
            due: None,
        })
    }

    pub fn summary(&self) -> Summary {
        self.data
    }

    pub fn value(&self) -> u64 {
        self.data
            .components()
            .iter()
            .map(|word| u64::from(*word))
            .sum()
    }

    pub fn increment(&mut self, amount: u32) -> bool {
        let slot = &mut self.data.words[self.index];
        if let Some(next) = add_word(*slot, amount) {
            *slot = next;
            true
        } else {
            false
        }
    }

    pub fn receive(&mut self, from: NodeId, incoming: Summary) -> bool {
        let peers = &self.roster[..self.data.count];
        if from == peers[self.index]
            || !peers.contains(&from)
            || self.data.group != incoming.group
            || self.data.count != incoming.count
            || incoming.words[self.index] > self.data.words[self.index]
        {
            return false;
        }
        for (word, offered) in self.data.words.iter_mut().zip(incoming.words) {
            *word = merge_word(*word, offered);
        }
        true
    }

    fn schedule(&mut self, now: u64) -> TimerPlan {
        match (
            self.token.checked_add(1),
            now.checked_add(u64::from(self.period_ms)),
        ) {
            (Some(token), Some(at)) => {
                self.token = token;
                self.due = Some(at);
                TimerPlan::Wake(Wake { token, at })
            }
            _ => {
                self.due = None;
                TimerPlan::Exhausted
            }
        }
    }

    pub fn start(&mut self, now: u64) -> Option<TimerPlan> {
        (self.token == 0).then(|| self.schedule(now))
    }

    pub fn timer(&mut self, now: u64, token: u32) -> Option<(Summary, TimerPlan)> {
        if token != self.token || !self.due.is_some_and(|due| now >= due) {
            return None;
        }
        Some((self.data, self.schedule(now)))
    }
}

pub struct Demo {
    core: Counter,
    wake: Option<Wake>,
    now: u64,
}

impl Demo {
    pub fn from_counter(core: Counter) -> Self {
        Self {
            core,
            wake: None,
            now: 0,
        }
    }

    pub fn for_demo(id: NodeId) -> Self {
        let nodes = [NodeId::A, NodeId::letter(b'B')];
        let solo = [id];
        let roster = if nodes.contains(&id) {
            &nodes[..]
        } else {
            &solo[..]
        };
        let core = Counter::new(id, roster, 42, 1_000, &[0, 0][..roster.len()]).unwrap();
        Self::from_counter(core)
    }

    fn schedule(&mut self, plan: TimerPlan, emit: &mut dyn FnMut(Action<'_>)) {
        match plan {
            TimerPlan::Wake(wake) => {
                self.wake = Some(wake);
                emit(Action::SetTimer {
                    after_ms: wake.at.saturating_sub(self.now) as u32,
                    id: 0,
                });
            }
            TimerPlan::Exhausted => {
                emit(Action::Report(format_args!("timer generation exhausted")))
            }
        }
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let now = match (event, self.wake) {
            (Event::Timer(0), Some(wake)) => wake.at,
            _ => self.now,
        };
        self.on_timed_event(now, event, emit);
    }

    fn on_timed_event(&mut self, now: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        self.now = now;
        match event {
            Event::Start => {
                if let Some(plan) = self.core.start(now) {
                    self.schedule(plan, emit);
                }
                let amount = self.core.roster[self.core.index].index() as u32 + 1;
                self.core.increment(amount);
            }
            Event::Receive { from, bytes } => {
                if let Some(summary) = Summary::decode(bytes) {
                    if self.core.receive(from, summary) {
                        emit(Action::Report(format_args!(
                            "counter value={}",
                            self.core.value()
                        )));
                    }
                }
            }
            Event::Timer(0) => {
                if let Some(wake) = self.wake.take() {
                    if let Some((summary, plan)) = self.core.timer(now, wake.token) {
                        summary.frames(|bytes| emit(Action::Broadcast(bytes)));
                        self.schedule(plan, emit);
                    }
                }
            }
            Event::Local([a, b, c, d]) => {
                let accepted = self.core.increment(u32::from_le_bytes([*a, *b, *c, *d]));
                if !accepted {
                    emit(Action::Report(format_args!("counter increment rejected")));
                }
            }
            _ => {}
        }
    }
}
