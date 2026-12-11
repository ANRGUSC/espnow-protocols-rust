#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

pub const TAG: u8 = 0xd2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identity {
    pub origin: u8,
    pub sequence: u16,
}

#[derive(Clone, Copy)]
pub struct Packet {
    pub id: Identity,
    pub rank: u16,
}

impl Packet {
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let &[TAG, origin, low, high, rank_low, rank_high] = bytes else {
            return None;
        };
        NodeId::from_byte(origin)?;
        Some(Self {
            id: Identity {
                origin,
                sequence: u16::from_le_bytes([low, high]),
            },
            rank: u16::from_le_bytes([rank_low, rank_high]),
        })
    }

    pub fn wire(self) -> [u8; 6] {
        let [low, high] = self.id.sequence.to_le_bytes();
        let [rank_low, rank_high] = self.rank.to_le_bytes();
        [TAG, self.id.origin, low, high, rank_low, rank_high]
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Reservation {
    pub id: Identity,
    pub due_ms: u64,
}

pub enum Input {
    Wake(bool),
    Originate(u16),
    Receive(Packet),
    Timer(Reservation),
}

pub enum Output {
    Broadcast(Packet),
    Timer(Reservation),
    Delivered(Identity),
    Suppressed(Identity),
}

/// Frozen ranks strictly decrease along each transfer admitted for forwarding.
pub fn forward_eligible(previous_rank: u16, rank: u16) -> bool {
    rank < previous_rank
}

pub struct Demo {
    node: NodeId,
    rank: u16,
    delay_ms: u16,
    awake: bool,
    seen: [Option<Identity>; 32],
    used: usize,
    pending: Option<Reservation>,
    timer: Option<(u8, Reservation)>,
    next_timer: u8,
    sent: u8,
    delivered: u8,
    suppressed: u8,
}

impl Demo {
    pub fn new(node: NodeId, rank: u16, delay_ms: u16, awake: bool) -> Self {
        Self {
            node,
            rank,
            delay_ms: delay_ms.max(1),
            awake,
            seen: [None; 32],
            used: 0,
            pending: None,
            timer: None,
            next_timer: 1,
            sent: 0,
            delivered: 0,
            suppressed: 0,
        }
    }

    pub fn for_demo(id: NodeId) -> Self {
        let rank = match id.byte() {
            b'A' => 9,
            b'B' => 4,
            b'C' => 6,
            _ => 0,
        };
        Self::new(id, rank, if id.byte() == b'C' { 4 } else { 1 }, true)
    }

    fn record(&mut self, id: Identity) -> bool {
        if self.seen.contains(&Some(id)) {
            return false;
        }
        if let Some(slot) = self.seen.get_mut(self.used) {
            *slot = Some(id);
            self.used += 1;
            true
        } else {
            false
        }
    }

    pub fn step(&mut self, now_ms: u64, input: Input) -> Option<Output> {
        match input {
            Input::Wake(awake) => self.awake = awake,
            Input::Originate(sequence) if self.awake && self.rank > 0 => {
                let id = Identity {
                    origin: self.node.byte(),
                    sequence,
                };
                if self.record(id) {
                    self.sent += 1;
                    return Some(Output::Broadcast(Packet {
                        id,
                        rank: self.rank,
                    }));
                }
            }
            Input::Timer(reservation)
                if self.pending == Some(reservation) && now_ms >= reservation.due_ms =>
            {
                self.pending = None;
                if self.awake {
                    self.sent += 1;
                    return Some(Output::Broadcast(Packet {
                        id: reservation.id,
                        rank: self.rank,
                    }));
                }
            }
            Input::Receive(packet) if self.awake => {
                if self.pending.map(|pending| pending.id) == Some(packet.id)
                    && packet.rank > 0
                    && forward_eligible(self.rank, packet.rank)
                {
                    self.pending = None;
                    self.suppressed += 1;
                    return Some(Output::Suppressed(packet.id));
                }
                if !forward_eligible(packet.rank, self.rank) {
                    return None;
                }
                if self.rank == 0 && self.record(packet.id) {
                    self.delivered += 1;
                    return Some(Output::Delivered(packet.id));
                }
                if self.rank > 0 && self.pending.is_none() {
                    let due_ms = now_ms.checked_add(u64::from(self.delay_ms))?;
                    if self.record(packet.id) {
                        let reservation = Reservation {
                            id: packet.id,
                            due_ms,
                        };
                        self.pending = Some(reservation);
                        return Some(Output::Timer(reservation));
                    }
                }
            }
            _ => {}
        }
        None
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        self.on_timed_event(0, event, emit);
    }

    fn on_timed_event(&mut self, now_ms: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let input = match event {
            Event::Start if self.node == NodeId::A => {
                emit(Action::SetTimer {
                    after_ms: 400,
                    id: 0,
                });
                return;
            }
            Event::Timer(0) if self.node == NodeId::A => Some(Input::Originate(7)),
            Event::Timer(id) => self
                .timer
                .filter(|(token, _)| *token == id)
                .map(|(_, p)| Input::Timer(p)),
            Event::Receive { bytes, .. } => Packet::decode(bytes).map(Input::Receive),
            Event::Local([0, awake]) => Some(Input::Wake(*awake != 0)),
            _ => None,
        };
        let Some(output) = input.and_then(|input| self.step(now_ms, input)) else {
            return;
        };
        match output {
            Output::Broadcast(packet) => emit(Action::Broadcast(&packet.wire())),
            Output::Timer(reservation) => {
                let id = self.next_timer;
                self.next_timer += 1;
                self.timer = Some((id, reservation));
                emit(Action::SetTimer {
                    after_ms: u32::from(self.delay_ms),
                    id,
                });
            }
            Output::Delivered(id) => emit(Action::Report(format_args!(
                "ORW delivered {}:{}",
                char::from(id.origin),
                id.sequence
            ))),
            Output::Suppressed(id) => emit(Action::Report(format_args!(
                "ORW suppressed {}:{}",
                char::from(id.origin),
                id.sequence
            ))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cohort_test::{json, Value};

    fn replay(node: &mut Demo, event: &Value) -> Value {
        let time = event["at"].as_u64().unwrap();
        let input = match event["kind"].as_str().unwrap() {
            "wake" => Some(Input::Wake(event["awake"].as_bool().unwrap())),
            "originate" => Some(Input::Originate(
                event["seq"].as_u64().unwrap().try_into().unwrap(),
            )),
            "receive" => {
                let bytes: Vec<_> = event["frame"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|field| field.as_u64().unwrap().try_into().unwrap())
                    .collect();
                Packet::decode(&bytes).map(Input::Receive)
            }
            "timer" => Some(Input::Timer(Reservation {
                id: Identity {
                    origin: event["origin"].as_str().unwrap().as_bytes()[0],
                    sequence: event["seq"].as_u64().unwrap().try_into().unwrap(),
                },
                due_ms: event["due"].as_u64().unwrap(),
            })),
            _ => unreachable!(),
        };
        match input.and_then(|input| node.step(time, input)) {
            None => json!([]),
            Some(Output::Broadcast(packet)) => json!([{"kind":"broadcast","frame":packet.wire()}]),
            Some(Output::Timer(reservation)) => json!([{
                "kind":"timer","at":reservation.due_ms,"event":{"kind":"timer",
                "origin":char::from(reservation.id.origin).to_string(),"seq":reservation.id.sequence,"due":reservation.due_ms}
            }]),
            Some(Output::Delivered(id)) => {
                json!([{"kind":"delivered","origin":char::from(id.origin).to_string(),"seq":id.sequence}])
            }
            Some(Output::Suppressed(id)) => {
                json!([{"kind":"suppressed","origin":char::from(id.origin).to_string(),"seq":id.sequence}])
            }
        }
    }

    extern crate std;
    use std::string::ToString;
    use std::vec::Vec;

    #[test]
    fn pinned_fixtures() {
        cohort_test::check(
            include_str!("../../../fixtures/cohort/orw-forwarding.json"),
            |config| {
                Demo::new(
                    NodeId::letter(config["id"].as_str().unwrap().as_bytes()[0]),
                    config["rank"].as_u64().unwrap().try_into().unwrap(),
                    config["delay"].as_u64().unwrap_or(1).try_into().unwrap(),
                    config["awake"].as_bool().unwrap_or(false),
                )
            },
            replay,
            |node| {
                json!({"sent":node.sent,"delivered":node.delivered,"suppressed":node.suppressed,
                "pending": node.pending.map(|p| json!([char::from(p.id.origin).to_string(),p.id.sequence,p.due_ms]))})
            },
        );
    }
}
