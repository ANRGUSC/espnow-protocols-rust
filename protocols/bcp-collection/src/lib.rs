#![no_std]

use beacon_etx::collection::{emit_protocol, Base, Choice, DropReason, Item, Output, Score};
use beacon_etx::{node_at, schedule_first, schedule_next, Input, PULSE, PULSE_MS};
use protocol_api::{Action, Event, NodeId, Protocol};

mod score_guard;
pub mod selection;

use selection::{link_score, maximum_positive};

const ADVERTISEMENT: u8 = 0xe4;
const DATA: u8 = 0xe5;
pub const MAX_QUEUE: u8 = 16;

pub struct Demo {
    pub base: Base,
    capacity: u8,
    penalty: u8,
    rate: u8,
    head: u8,
    length: u8,
    queue: [Option<Item>; MAX_QUEUE as usize],
}

impl Demo {
    pub fn new(base: Base, capacity: u8, penalty: u8, rate: u8) -> Option<Self> {
        if capacity == 0 || capacity > MAX_QUEUE || rate == 0 {
            return None;
        }
        Some(Self {
            base,
            capacity,
            penalty,
            rate,
            head: 0,
            length: 0,
            queue: [None; MAX_QUEUE as usize],
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        Self::new(Base::for_demo(id), MAX_QUEUE, 1, 1).expect("valid demo collection limits")
    }

    pub fn queued(&self) -> impl Iterator<Item = Item> + '_ {
        (0..self.length).filter_map(|i| self.queue[((self.head + i) % MAX_QUEUE) as usize])
    }

    fn accept(&mut self, item: Item, emit: &mut dyn FnMut(Output<'_>)) {
        if self.base.estimator.id == self.base.sink {
            emit(self.base.deliver(item));
        } else if self.length == self.capacity {
            emit(self.base.drop_item(item, DropReason::QueueFull));
        } else {
            self.queue[((self.head + self.length) % MAX_QUEUE) as usize] = Some(item);
            self.length += 1;
        }
    }

    fn service(&mut self, emit: &mut dyn FnMut(Output<'_>)) {
        if self.length == 0 {
            return;
        }
        let scores: [Option<Score>; NodeId::COUNT] = core::array::from_fn(|index| {
            let peer = node_at(index);
            let etx = self.base.fresh_cost(peer)?;
            let backlog = self.base.ads[index].value as u8;
            Some(Score {
                peer,
                backlog,
                etx,
                value: link_score(self.length, backlog, self.penalty, etx, self.rate),
            })
        });
        let values = scores.map(|score| score.map(|score| score.value));
        let peer = maximum_positive(&values).map(|index| node_at(index as usize));
        emit(Output::Decide(&Choice {
            peer,
            backlog: self.length,
            scores,
        }));
        if let Some(target) = peer {
            if let Some(item) = self.queue[self.head as usize].take() {
                self.head = (self.head + 1) % MAX_QUEUE;
                self.length -= 1;
                emit(self.base.send(DATA, target, item, None));
            }
        }
    }

    pub fn step(&mut self, now: u64, input: Input<'_>, emit: &mut dyn FnMut(Output<'_>)) {
        if now < self.base.estimator.now {
            return;
        }
        if let Some(frame) = self.base.estimator.step(now, input) {
            emit(Output::Broadcast(frame));
        }
        match input {
            Input::Receive { from, bytes } => {
                if let Some(ad) = self.base.parse_ad(ADVERTISEMENT, from, bytes).filter(|ad| {
                    ad.value <= u16::from(MAX_QUEUE) && (from != self.base.sink || ad.value == 0)
                }) {
                    self.base.update_ad(from, ad);
                }
                if let Some(data) = self.base.parse_data(DATA, from, bytes, false) {
                    if self.base.record(from, data) {
                        self.accept(data.item, emit);
                    }
                }
            }
            Input::Inject(value) => {
                if let Some(item) = self.base.inject(value) {
                    self.accept(item, emit);
                }
            }
            Input::Advertise => {
                if let Some(frame) = self.base.announce(ADVERTISEMENT, u16::from(self.length)) {
                    emit(frame);
                }
            }
            Input::Service => self.service(emit),
            _ => {}
        }
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let now = self
            .base
            .estimator
            .now
            .saturating_add(if matches!(event, Event::Timer(PULSE)) {
                u64::from(PULSE_MS)
            } else {
                0
            });
        self.on_timed_event(now, event, emit);
    }

    fn on_timed_event(&mut self, now: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let id = self.base.estimator.id;
        let mut out = |output: Output<'_>| emit_protocol(output, emit);
        match event {
            Event::Start => schedule_first(id, emit),
            Event::Timer(PULSE) => {
                self.step(now, Input::Probe, &mut out);
                if id == NodeId::A {
                    self.step(now, Input::Inject((now / 1000) as u16), &mut out);
                }
                self.step(now, Input::Advertise, &mut out);
                self.step(now, Input::Service, &mut out);
                schedule_next(emit);
            }
            Event::Receive { from, bytes } => {
                self.step(now, Input::Receive { from, bytes }, &mut out)
            }
            Event::Local([lo, hi]) => {
                self.step(now, Input::Inject(u16::from_le_bytes([*lo, *hi])), &mut out)
            }
            _ => self.step(now, Input::Tick, &mut out),
        }
    }
}
