#![no_std]

use beacon_etx::collection::{emit_protocol, Base, DropReason, Envelope, Item, Output};
use beacon_etx::{node_at, schedule_first, schedule_next, Input, Mark, PULSE, PULSE_MS};
use protocol_api::{Action, Event, NodeId, Protocol};

mod rank_guard;
pub mod routing;

use routing::{decreasing, path_rank, select, MAX_RANK};

const ADVERTISEMENT: u8 = 0xe2;
const DATA: u8 = 0xe3;

pub struct Demo {
    pub base: Base,
    pub parent: Option<NodeId>,
    pub cost: Option<u16>,
    hysteresis: u16,
    invalid: [Mark; NodeId::COUNT],
}

impl Demo {
    pub fn new(base: Base, hysteresis: u16) -> Option<Self> {
        if hysteresis > MAX_RANK {
            return None;
        }
        let cost = (base.estimator.id == base.sink).then_some(0);
        Some(Self {
            base,
            parent: None,
            cost,
            hysteresis,
            invalid: [Mark::default(); NodeId::COUNT],
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        Self::new(Base::for_demo(id), 150).expect("valid demo collection limits")
    }

    fn route(&mut self, emit: &mut dyn FnMut(Output<'_>)) {
        if self.base.estimator.id == self.base.sink {
            return;
        }
        let costs = core::array::from_fn(|index| {
            let node = node_at(index);
            let ad = self.base.ads[index];
            if ad.mark <= self.invalid[index] || (ad.value == 0) != (node == self.base.sink) {
                return None;
            }
            path_rank(ad.value, self.base.fresh_cost(node)?)
        });
        let best = select(
            &costs,
            self.parent.map(|node| node.index() as u8),
            self.hysteresis,
        );
        let parent = best.map(|index| node_at(index as usize));
        let cost = best.and_then(|index| costs[index as usize]);
        if (self.parent, self.cost) != (parent, cost) {
            self.parent = parent;
            self.cost = cost;
            emit(Output::Route { parent, cost });
        }
    }

    fn forward(&mut self, item: Item) -> Output<'static> {
        if self.base.estimator.id == self.base.sink {
            return self.base.deliver(item);
        }
        if let Some(parent) = self.parent {
            self.base.send(DATA, parent, item, self.cost)
        } else {
            self.base.drop_item(item, DropReason::NoRoute)
        }
    }

    fn announce(&mut self, emit: &mut dyn FnMut(Output<'_>)) {
        if let Some(frame) = self
            .base
            .announce(ADVERTISEMENT, self.cost.unwrap_or(u16::MAX))
        {
            emit(frame);
        }
    }

    fn receive_data(&mut self, from: NodeId, data: Envelope, emit: &mut dyn FnMut(Output<'_>)) {
        if !self.base.record(from, data) {
            return;
        }
        if self
            .cost
            .zip(data.rank)
            .is_some_and(|(here, sender)| decreasing(sender, here))
        {
            emit(self.forward(data.item));
        } else {
            self.invalid[from.index()] = self.base.ads[from.index()].mark;
            emit(
                self.base
                    .drop_item(data.item, DropReason::InconsistentGradient),
            );
            self.route(emit);
            self.announce(emit);
        }
    }

    pub fn step(&mut self, now: u64, input: Input<'_>, emit: &mut dyn FnMut(Output<'_>)) {
        if now < self.base.estimator.now {
            return;
        }
        if let Some(frame) = self.base.estimator.step(now, input) {
            emit(Output::Broadcast(frame));
        }
        if let Input::Receive { from, bytes } = input {
            if let Some(ad) = self
                .base
                .parse_ad(ADVERTISEMENT, from, bytes)
                .filter(|ad| ad.value <= MAX_RANK || ad.value == u16::MAX)
            {
                self.base.update_ad(from, ad);
            }
        }
        self.route(emit);
        match input {
            Input::Receive { from, bytes } => {
                if let Some(data) = self.base.parse_data(DATA, from, bytes, true) {
                    self.receive_data(from, data, emit);
                }
            }
            Input::Inject(value) => {
                if let Some(item) = self.base.inject(value) {
                    emit(self.forward(item));
                }
            }
            Input::Advertise => self.announce(emit),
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
                self.step(now, Input::Advertise, &mut out);
                if id == NodeId::A {
                    self.step(now, Input::Inject((now / 1000) as u16), &mut out);
                }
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
