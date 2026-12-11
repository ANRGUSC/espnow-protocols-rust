#![no_std]

//! CoAP-style confirmable messages from RFC 7252 sections 4.2, 4.4–4.5
//! and 4.8.2. This scoped exchange has a bounded duplicate cache and
//! one outbound slot. It uses its own frame format.

use protocol_api::{Action, Event, NodeId, Protocol};

mod transition;

pub use transition::first_effect;

const MAX_ENTRIES: usize = 32;
const LIVE_TIMERS: usize = 16;
const TAG: u8 = 0xd1;

pub const fn live(expires: u64, now: u64) -> bool {
    now < expires
}

pub const fn ack_matches(expected: NodeId, mid: u16, from: NodeId, received: u16) -> bool {
    expected.byte() == from.byte() && mid == received
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame {
    Con { mid: u16, value: u16 },
    Ack { mid: u16 },
}

impl Frame {
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        match bytes {
            [TAG, 1, lo, hi, v0, v1] => Some(Self::Con {
                mid: u16::from_le_bytes([*lo, *hi]),
                value: u16::from_le_bytes([*v0, *v1]),
            }),
            [TAG, 2, lo, hi] => Some(Self::Ack {
                mid: u16::from_le_bytes([*lo, *hi]),
            }),
            _ => None,
        }
    }

    fn emit(self, to: NodeId, emit: &mut dyn FnMut(Action<'_>)) {
        match self {
            Frame::Con { mid, value } => {
                let [lo, hi] = mid.to_le_bytes();
                let [v0, v1] = value.to_le_bytes();
                emit(Action::Unicast {
                    to,
                    bytes: &[TAG, 1, lo, hi, v0, v1],
                });
            }
            Frame::Ack { mid } => {
                let [lo, hi] = mid.to_le_bytes();
                emit(Action::Unicast {
                    to,
                    bytes: &[TAG, 2, lo, hi],
                });
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wake {
    pub at: u64,
    pub token: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    Request { peer: NodeId, mid: u16, value: u16 },
    Receive { from: NodeId, frame: Frame },
    Timer(u32),
    Ignore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Output {
    Quiet,
    Busy(u16),
    Completed {
        mid: u16,
        attempts: u8,
    },
    Failed(u16),
    Sending {
        peer: NodeId,
        frame: Frame,
        wake: Wake,
    },
    Acknowledge {
        peer: NodeId,
        mid: u16,
        effect: Option<u16>,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct Plan {
    pub expired: Option<u16>,
    pub output: Output,
}

#[derive(Clone, Copy)]
struct Entry {
    peer: NodeId,
    mid: u16,
    expires: u64,
}

#[derive(Clone, Copy)]
struct Outbound {
    peer: NodeId,
    mid: u16,
    value: u16,
    attempts: u8,
    expires: u64,
    deadline: u64,
}

pub struct Exchange {
    id: NodeId,
    lifetime: u32,
    base_delay: u32,
    retries: u8,
    capacity: usize,
    token: u32,
    outbound: Option<Outbound>,
    recent: [Option<Entry>; MAX_ENTRIES],
    received: [Option<Entry>; MAX_ENTRIES],
    pub effects: u32,
    pub completed: u32,
    pub failed: u32,
}

fn remove_expired(table: &mut [Option<Entry>], now: u64) {
    for slot in table {
        if slot.is_some_and(|entry| !live(entry.expires, now)) {
            *slot = None;
        }
    }
}

fn contains(table: &[Option<Entry>], peer: NodeId, mid: u16) -> bool {
    table
        .iter()
        .flatten()
        .any(|entry| entry.peer == peer && entry.mid == mid)
}

fn insert(table: &mut [Option<Entry>], entry: Entry) -> bool {
    if let Some(slot) = table.iter_mut().find(|slot| slot.is_none()) {
        *slot = Some(entry);
        true
    } else {
        false
    }
}

impl Exchange {
    pub fn new(
        id: NodeId,
        lifetime: u32,
        base_delay: u32,
        retries: u8,
        capacity: usize,
    ) -> Option<Self> {
        if !(1..=60_000).contains(&base_delay)
            || retries > 4
            || !(1..=MAX_ENTRIES).contains(&capacity)
            || ((1u64 << (retries + 1)) - 1) * u64::from(base_delay) >= u64::from(lifetime)
        {
            return None;
        }
        Some(Self {
            id,
            lifetime,
            base_delay,
            retries,
            capacity,
            token: 0,
            outbound: None,
            recent: [None; MAX_ENTRIES],
            received: [None; MAX_ENTRIES],
            effects: 0,
            completed: 0,
            failed: 0,
        })
    }

    pub fn pending(&self) -> Option<u16> {
        self.outbound.map(|out| out.mid)
    }
    pub fn cached(&self) -> usize {
        self.received.iter().flatten().count()
    }

    fn send(&mut self, now: u64, mut exchange: Outbound) -> Output {
        let Some(token) = self.token.checked_add(1) else {
            return self.fail(exchange.mid);
        };
        let delay = u64::from(self.base_delay) << exchange.attempts;
        exchange.attempts += 1;
        exchange.deadline = now.saturating_add(delay).min(exchange.expires);
        self.token = token;
        self.outbound = Some(exchange);
        Output::Sending {
            peer: exchange.peer,
            frame: Frame::Con {
                mid: exchange.mid,
                value: exchange.value,
            },
            wake: Wake {
                at: exchange.deadline,
                token,
            },
        }
    }

    fn fail(&mut self, mid: u16) -> Output {
        self.outbound = None;
        self.failed = self.failed.saturating_add(1);
        Output::Failed(mid)
    }

    fn request(&mut self, now: u64, peer: NodeId, mid: u16, value: u16) -> Output {
        if peer == self.id {
            return Output::Quiet;
        }
        let Some(expires) = now.checked_add(u64::from(self.lifetime)) else {
            return Output::Quiet;
        };
        let table = &mut self.recent[..self.capacity];
        if self.outbound.is_some()
            || contains(table, peer, mid)
            || !insert(table, Entry { peer, mid, expires })
        {
            return Output::Busy(mid);
        }
        self.send(
            now,
            Outbound {
                peer,
                mid,
                value,
                attempts: 0,
                expires,
                deadline: now,
            },
        )
    }

    fn receive(&mut self, now: u64, peer: NodeId, frame: Frame) -> Output {
        if peer == self.id {
            return Output::Quiet;
        }
        match frame {
            Frame::Ack { mid } => {
                let Some(exchange) = self.outbound else {
                    return Output::Quiet;
                };
                if !ack_matches(exchange.peer, exchange.mid, peer, mid) {
                    return Output::Quiet;
                }
                self.outbound = None;
                self.completed = self.completed.saturating_add(1);
                Output::Completed {
                    mid,
                    attempts: exchange.attempts,
                }
            }
            Frame::Con { mid, value } => {
                let table = &mut self.received[..self.capacity];
                let seen = contains(table, peer, mid);
                if !first_effect(seen, table.iter().any(Option::is_none)) {
                    return if seen {
                        Output::Acknowledge {
                            peer,
                            mid,
                            effect: None,
                        }
                    } else {
                        Output::Quiet
                    };
                }
                let Some(expires) = now.checked_add(u64::from(self.lifetime)) else {
                    return Output::Quiet;
                };
                if !insert(table, Entry { peer, mid, expires }) {
                    return Output::Quiet;
                }
                self.effects = self.effects.saturating_add(1);
                Output::Acknowledge {
                    peer,
                    mid,
                    effect: Some(value),
                }
            }
        }
    }

    pub fn step(&mut self, now: u64, input: Input) -> Plan {
        remove_expired(&mut self.recent[..self.capacity], now);
        remove_expired(&mut self.received[..self.capacity], now);
        let expired = self
            .outbound
            .filter(|exchange| !live(exchange.expires, now))
            .map(|item| item.mid);
        if let Some(mid) = expired {
            self.fail(mid);
        }

        let output = match input {
            Input::Request { peer, mid, value } => self.request(now, peer, mid, value),
            Input::Receive { from, frame } => self.receive(now, from, frame),
            Input::Timer(token) if token == self.token => match self.outbound {
                Some(item) if now >= item.deadline && item.attempts <= self.retries => {
                    self.send(now, item)
                }
                Some(item) if now >= item.deadline => self.fail(item.mid),
                _ => Output::Quiet,
            },
            _ => Output::Quiet,
        };
        Plan { expired, output }
    }
}

pub struct Demo {
    core: Exchange,
    slots: [Option<Wake>; LIVE_TIMERS],
    now: u64,
}

impl Demo {
    pub fn for_demo(id: NodeId) -> Self {
        Self {
            core: Exchange::new(id, 247_000, 2_000, 4, 8).unwrap(),
            slots: [None; LIVE_TIMERS],
            now: 0,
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
            emit(Action::Report(format_args!("CoAP timer capacity reached")));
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
        let input = match event {
            Event::Start if self.core.id == NodeId::A => Input::Request {
                peer: NodeId::letter(b'B'),
                mid: 7,
                value: 23,
            },
            Event::Local([peer, m0, m1, v0, v1]) => {
                NodeId::from_byte(*peer).map_or(Input::Ignore, |peer| Input::Request {
                    peer,
                    mid: u16::from_le_bytes([*m0, *m1]),
                    value: u16::from_le_bytes([*v0, *v1]),
                })
            }
            Event::Receive { from, bytes } => {
                Frame::decode(bytes).map_or(Input::Ignore, |frame| Input::Receive { from, frame })
            }
            Event::Timer(id) => self
                .slots
                .get_mut(usize::from(id))
                .and_then(Option::take)
                .map_or(Input::Ignore, |wake| Input::Timer(wake.token)),
            _ => Input::Ignore,
        };
        let plan = self.core.step(now, input);
        if let Some(mid) = plan.expired {
            emit(Action::Report(format_args!("exchange {mid} failed")));
        }
        match plan.output {
            Output::Busy(mid) => emit(Action::Report(format_args!("exchange {mid} busy"))),
            Output::Completed { mid, attempts } => emit(Action::Report(format_args!(
                "exchange {mid} complete, attempts={attempts}"
            ))),
            Output::Failed(mid) => emit(Action::Report(format_args!("exchange {mid} failed"))),
            Output::Sending { peer, frame, wake } => {
                frame.emit(peer, emit);
                self.schedule(wake, emit);
            }
            Output::Acknowledge { peer, mid, effect } => {
                if let Some(value) = effect {
                    emit(Action::Report(format_args!(
                        "exchange {mid} effect={value}"
                    )));
                }
                Frame::Ack { mid }.emit(peer, emit);
            }
            Output::Quiet => {}
        }
    }
}
