#![no_std]

//! The discrete Trickle timer from RFC 6206 sections 4.2 and 6.5.
//! A frame is consistent when its version agrees with the local version.

use protocol_api::{Action, Event, NodeId, Protocol};

const TAG: u8 = 0xd2;
const LIVE_TIMERS: usize = 32;

pub const fn permits(c: u16, k: u16) -> bool {
    k == 0 || c < k
}

pub const fn next_interval(current: u32, maximum: u32) -> u32 {
    let doubled = current.saturating_mul(2);
    if doubled < maximum {
        doubled
    } else {
        maximum
    }
}

pub const fn tx_offset(length: u32, draw: u32) -> Option<u32> {
    let half = length / 2 + length % 2;
    if draw < length - half {
        Some(half + draw)
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timer {
    Transmit,
    Interval,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wake {
    pub timer: Timer,
    pub generation: u32,
    pub at: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plan {
    Quiet,
    Schedule(Wake, Wake),
    Broadcast(u16),
    Exhausted,
}

pub struct State {
    min: u32,
    max: u32,
    k: u16,
    pub version: u16,
    pub generation: u32,
    pub interval: u32,
    pub consistency: u16,
    pub decided: bool,
    pub announcements: u32,
    tx: u64,
    end: u64,
}

impl State {
    pub fn new(min: u32, max: u32, k: u16) -> Option<Self> {
        if min < 2 || max < min {
            return None;
        }
        Some(Self {
            min,
            max,
            k,
            version: 0,
            generation: 0,
            interval: 0,
            consistency: 0,
            decided: false,
            announcements: 0,
            tx: 0,
            end: 0,
        })
    }

    fn begin(&mut self, now: u64, length: u32, draw: Option<u32>) -> Plan {
        let Some(offset) = draw.and_then(|value| tx_offset(length, value)) else {
            return Plan::Quiet;
        };
        let Some(end) = now.checked_add(u64::from(length)) else {
            return Plan::Quiet;
        };
        let Some(generation) = self.generation.checked_add(1) else {
            self.interval = 0;
            return Plan::Exhausted;
        };
        self.generation = generation;
        self.interval = length;
        self.consistency = 0;
        self.decided = false;
        self.tx = now + u64::from(offset);
        self.end = end;
        Plan::Schedule(
            Wake {
                timer: Timer::Transmit,
                generation,
                at: self.tx,
            },
            Wake {
                timer: Timer::Interval,
                generation,
                at: self.end,
            },
        )
    }

    pub fn start(&mut self, now: u64, interval: Option<u32>, draw: Option<u32>) -> Plan {
        let length = interval.unwrap_or(self.min);
        if self.generation == 0 && (self.min..=self.max).contains(&length) {
            self.begin(now, length, draw)
        } else {
            Plan::Quiet
        }
    }

    pub fn receive(&mut self, now: u64, version: u16, draw: Option<u32>) -> Plan {
        if self.interval == 0 {
            return Plan::Quiet;
        }
        if self.version == version {
            self.consistency = self.consistency.saturating_add(1);
            return Plan::Quiet;
        }
        self.version = self.version.max(version);
        self.reset(now, draw)
    }

    pub fn reset(&mut self, now: u64, draw: Option<u32>) -> Plan {
        if self.interval > self.min {
            self.begin(now, self.min, draw)
        } else {
            Plan::Quiet
        }
    }

    pub fn update(&mut self, now: u64, version: u16, draw: Option<u32>) -> Plan {
        if self.interval == 0 || version <= self.version {
            return Plan::Quiet;
        }
        self.version = version;
        self.begin(now, self.min, draw)
    }

    pub fn timer(&mut self, now: u64, timer: Timer, generation: u32, draw: Option<u32>) -> Plan {
        if self.interval == 0 || generation != self.generation {
            return Plan::Quiet;
        }
        match timer {
            Timer::Interval if now >= self.end => {
                self.begin(now, next_interval(self.interval, self.max), draw)
            }
            Timer::Transmit if !self.decided && self.tx <= now && now < self.end => {
                self.decided = true;
                if !permits(self.consistency, self.k) {
                    return Plan::Quiet;
                }
                self.announcements = self.announcements.saturating_add(1);
                Plan::Broadcast(self.version)
            }
            _ => Plan::Quiet,
        }
    }
}

pub struct Demo {
    state: State,
    slots: [Option<Wake>; LIVE_TIMERS],
    seed: u32,
    now: u64,
}

impl Demo {
    pub fn for_demo(id: NodeId) -> Self {
        Self::with_seed(id, u32::from(id.byte()).wrapping_mul(0x9e37_79b9))
    }

    pub fn with_seed(_id: NodeId, seed: u32) -> Self {
        Self {
            state: State::new(100, 800, 2).unwrap(),
            slots: [None; LIVE_TIMERS],
            seed: if seed == 0 { 1 } else { seed },
            now: 0,
        }
    }

    fn draw(&mut self, length: u32) -> Option<u32> {
        let span = length / 2;
        if span == 0 {
            return None;
        }
        let upper = u32::MAX - u32::MAX % span;
        loop {
            self.seed ^= self.seed << 13;
            self.seed ^= self.seed >> 17;
            self.seed ^= self.seed << 5;
            let sample = self.seed - 1;
            if sample < upper {
                return Some(sample % span);
            }
        }
    }

    fn schedule(&mut self, wake: Wake, emit: &mut dyn FnMut(Action<'_>)) {
        if let Some(id) = self.slots.iter().position(Option::is_none) {
            self.slots[id] = Some(wake);
            emit(Action::SetTimer {
                after_ms: wake.at.saturating_sub(self.now) as u32,
                id: id as u8,
            });
        } else {
            emit(Action::Report(format_args!(
                "Trickle timer capacity reached"
            )));
        }
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let now = if let Event::Timer(id) = event {
            self.slots
                .get(usize::from(id))
                .and_then(|wake| *wake)
                .map_or(self.now, |wake| wake.at)
        } else {
            self.now
        };
        self.on_timed_event(now, event, emit);
    }

    fn on_timed_event(&mut self, now: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        self.now = now;
        let plan = match event {
            Event::Start => {
                let draw = self.draw(self.state.min);
                self.state.start(now, None, draw)
            }
            Event::Receive {
                bytes: [TAG, lo, hi],
                ..
            } => {
                let version = u16::from_le_bytes([*lo, *hi]);
                let draw = (version != self.state.version && self.state.interval > self.state.min)
                    .then(|| self.draw(self.state.min))
                    .flatten();
                self.state.receive(now, version, draw)
            }
            Event::Local([lo, hi]) => {
                let draw = self.draw(self.state.min);
                self.state.update(now, u16::from_le_bytes([*lo, *hi]), draw)
            }
            Event::Timer(id) => {
                let Some(wake) = self.slots.get_mut(usize::from(id)).and_then(Option::take) else {
                    return;
                };
                let draw =
                    if wake.timer == Timer::Interval && wake.generation == self.state.generation {
                        self.draw(next_interval(self.state.interval, self.state.max))
                    } else {
                        None
                    };
                self.state.timer(now, wake.timer, wake.generation, draw)
            }
            _ => Plan::Quiet,
        };
        match plan {
            Plan::Schedule(tx, end) => {
                self.schedule(tx, emit);
                self.schedule(end, emit);
            }
            Plan::Broadcast(version) => {
                let [lo, hi] = version.to_le_bytes();
                emit(Action::Broadcast(&[TAG, lo, hi]));
            }
            Plan::Exhausted => emit(Action::Report(format_args!(
                "Trickle timer generation exhausted"
            ))),
            Plan::Quiet => {}
        }
    }
}
