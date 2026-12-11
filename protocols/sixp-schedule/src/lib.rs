#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

const REQUEST: u8 = 0xd8;
const OFFER: u8 = 0xd9;
const CONFIRM: u8 = 0xda;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Cell {
    pub slot: u8,
    pub channel: u8,
}

pub fn valid_cell(slot: u8, channel: u8) -> bool {
    slot < 32 && channel < 16
}

pub fn matching_confirm(offer_slot: u8, offer_channel: u8, slot: u8, channel: u8) -> bool {
    offer_slot == slot && offer_channel == channel
}

#[derive(Clone, Copy)]
pub struct Frame {
    tag: u8,
    pub generation: u8,
    pub sequence: u8,
    cell: Cell,
}

impl Frame {
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let &[tag, generation, sequence, slot, channel] = bytes else {
            return None;
        };
        if (tag == REQUEST && slot == 0 && channel == 0)
            || ((tag == OFFER || tag == CONFIRM) && valid_cell(slot, channel))
        {
            Some(Self {
                tag,
                generation,
                sequence,
                cell: Cell { slot, channel },
            })
        } else {
            None
        }
    }

    pub fn wire(self) -> [u8; 5] {
        [
            self.tag,
            self.generation,
            self.sequence,
            self.cell.slot,
            self.cell.channel,
        ]
    }
}

pub enum Input {
    Add,
    Receive(NodeId, Frame),
    Timeout(u8, u8),
    Maintenance(u8),
    Slot(u64),
}

#[derive(Clone, Copy)]
pub enum Output {
    Send(NodeId, Frame),
    Timer {
        deadline: u64,
        generation: u8,
        sequence: u8,
    },
    Timeout,
    Installed(bool, Cell),
    Opportunity(bool, Cell),
}

pub struct Demo {
    node: NodeId,
    peer: NodeId,
    tx: bool,
    generation: u8,
    sequence: u8,
    candidates: [Option<Cell>; 32],
    interval: u16,
    deadline: Option<u64>,
    offer: Option<Cell>,
    cells: [Option<Cell>; 4],
    timer: Option<(u8, u8, u8)>,
    token: u8,
}

impl Demo {
    pub fn new(
        node: NodeId,
        peer: NodeId,
        tx: bool,
        generation: u8,
        interval: u16,
        candidates: &[Cell],
    ) -> Self {
        let mut configured = [None; 32];
        for (destination, cell) in configured
            .iter_mut()
            .zip(candidates.iter().filter(|c| valid_cell(c.slot, c.channel)))
        {
            *destination = Some(*cell);
        }
        Self {
            node,
            peer,
            tx,
            generation,
            sequence: 0,
            candidates: configured,
            interval: interval.max(1),
            deadline: None,
            offer: None,
            cells: [None; 4],
            timer: None,
            token: 0,
        }
    }

    pub fn for_demo(id: NodeId) -> Self {
        let tx = id == NodeId::A;
        let peer = if tx { NodeId::letter(b'B') } else { NodeId::A };
        Self::new(
            id,
            peer,
            tx,
            0,
            500,
            &[
                Cell {
                    slot: 3,
                    channel: 2,
                },
                Cell {
                    slot: 8,
                    channel: 1,
                },
            ],
        )
    }

    fn send(&self, tag: u8, cell: Cell) -> Output {
        Output::Send(
            self.peer,
            Frame {
                tag,
                generation: self.generation,
                sequence: self.sequence,
                cell,
            },
        )
    }

    fn start_timer(&mut self, deadline: u64, emit: &mut impl FnMut(Output)) {
        self.deadline = Some(deadline);
        emit(Output::Timer {
            deadline,
            generation: self.generation,
            sequence: self.sequence,
        });
    }

    fn clear_pending(&mut self) {
        self.deadline = None;
        self.offer = None;
    }

    fn finish(&mut self) {
        self.clear_pending();
        self.sequence += 1;
    }

    fn free(&self, slot: u8) -> bool {
        self.cells.contains(&None) && !self.cells.iter().flatten().any(|cell| cell.slot == slot)
    }

    fn install(&mut self, cell: Cell, emit: &mut impl FnMut(Output)) {
        if let Some(open) = self.cells.iter_mut().find(|entry| entry.is_none()) {
            *open = Some(cell);
            emit(Output::Installed(self.tx, cell));
            self.finish();
        }
    }

    pub fn step(&mut self, now: u64, input: Input, mut emit: impl FnMut(Output)) {
        match input {
            Input::Slot(asn) if asn < (1 << 40) => {
                for cell in self
                    .cells
                    .iter()
                    .flatten()
                    .filter(|cell| asn % 32 == u64::from(cell.slot))
                {
                    let channel = ((asn + u64::from(cell.channel)) % 16) as u8;
                    emit(Output::Opportunity(
                        self.tx,
                        Cell {
                            slot: cell.slot,
                            channel,
                        },
                    ));
                }
            }
            Input::Maintenance(generation) if generation > self.generation => {
                self.generation = generation;
                self.sequence = 0;
                self.cells = [None; 4];
                self.clear_pending();
            }
            Input::Timeout(generation, sequence) => {
                if self.deadline.is_some_and(|deadline| now >= deadline)
                    && generation == self.generation
                    && sequence == self.sequence
                {
                    self.finish();
                    emit(Output::Timeout);
                }
            }
            Input::Add
                if self.sequence < u8::MAX
                    && self.tx
                    && self.deadline.is_none()
                    && self.cells.contains(&None) =>
            {
                if let Some(deadline) = now.checked_add(u64::from(self.interval)) {
                    emit(self.send(
                        REQUEST,
                        Cell {
                            slot: 0,
                            channel: 0,
                        },
                    ));
                    self.start_timer(deadline, &mut emit);
                }
            }
            Input::Receive(peer, frame)
                if self.sequence < u8::MAX
                    && peer == self.peer
                    && frame.generation == self.generation
                    && frame.sequence == self.sequence
                    && self.deadline.is_none_or(|deadline| now < deadline) =>
            {
                if !self.tx && frame.tag == REQUEST {
                    if let Some(offer) = self.offer {
                        emit(self.send(OFFER, offer));
                    } else if let Some(offer) = self
                        .candidates
                        .iter()
                        .flatten()
                        .filter(|cell| self.free(cell.slot))
                        .min()
                        .copied()
                    {
                        if let Some(deadline) = now.checked_add(u64::from(self.interval)) {
                            self.offer = Some(offer);
                            emit(self.send(OFFER, offer));
                            self.start_timer(deadline, &mut emit);
                        }
                    }
                } else if self.tx
                    && frame.tag == OFFER
                    && self.deadline.is_some()
                    && self.free(frame.cell.slot)
                {
                    emit(self.send(CONFIRM, frame.cell));
                    self.install(frame.cell, &mut emit);
                } else if !self.tx
                    && frame.tag == CONFIRM
                    && self.offer.is_some_and(|offer| {
                        matching_confirm(
                            offer.slot,
                            offer.channel,
                            frame.cell.slot,
                            frame.cell.channel,
                        )
                    })
                {
                    self.install(frame.cell, &mut emit);
                }
            }
            _ => {}
        }
    }
}

impl Protocol for Demo {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        self.on_timed_event(0, event, emit);
    }

    fn on_timed_event(&mut self, now_ms: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let input = match event {
            Event::Start if self.tx => {
                emit(Action::SetTimer {
                    after_ms: 400,
                    id: 0,
                });
                return;
            }
            Event::Timer(0) if self.node == NodeId::A => Some(Input::Add),
            Event::Timer(id) => self
                .timer
                .filter(|(token, _, _)| *token == id)
                .map(|(_, g, s)| Input::Timeout(g, s)),
            Event::Receive { from, bytes } => {
                Frame::decode(bytes).map(|frame| Input::Receive(from, frame))
            }
            Event::Local([0]) => Some(Input::Add),
            Event::Local([1, generation]) => Some(Input::Maintenance(*generation)),
            _ => None,
        };
        let Some(input) = input else { return };
        let mut timer = None;
        self.step(now_ms, input, |output| match output {
            Output::Send(to, frame) => emit(Action::Unicast {
                to,
                bytes: &frame.wire(),
            }),
            Output::Timer {
                deadline,
                generation,
                sequence,
            } => timer = Some((deadline, generation, sequence)),
            Output::Timeout => emit(Action::Report(format_args!(
                "6P-style transaction timed out"
            ))),
            Output::Installed(tx, cell) => emit(Action::Report(format_args!(
                "6P-style {} slot {} channel {}",
                if tx { "TX" } else { "RX" },
                cell.slot,
                cell.channel
            ))),
            Output::Opportunity(_, _) => {}
        });
        if let Some((deadline, generation, sequence)) = timer {
            self.token = self.token % 254 + 1;
            self.timer = Some((self.token, generation, sequence));
            emit(Action::SetTimer {
                after_ms: (deadline - now_ms) as u32,
                id: self.token,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use cohort_test::{json, Value};
    use std::vec::Vec;

    fn byte(value: &Value) -> u8 {
        value.as_u64().unwrap().try_into().unwrap()
    }
    fn node(value: &Value) -> NodeId {
        NodeId::letter(value.as_str().unwrap().as_bytes()[0])
    }
    fn direction(tx: bool) -> &'static str {
        if tx {
            "tx"
        } else {
            "rx"
        }
    }

    #[test]
    fn pinned_fixtures() {
        cohort_test::check(
            include_str!("../../../fixtures/cohort/sixp-schedule.json"),
            |config| {
                let cells: Vec<_> = config["candidates"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|cell| Cell {
                        slot: byte(&cell[0]),
                        channel: byte(&cell[1]),
                    })
                    .collect();
                Demo::new(
                    node(&config["id"]),
                    node(&config["peer"]),
                    config["role"] == "tx",
                    0,
                    10,
                    &cells,
                )
            },
            |state, event| {
                let input = match event["kind"].as_str().unwrap() {
                    "add" => Some(Input::Add),
                    "slot" => Some(Input::Slot(event["asn"].as_u64().unwrap())),
                    "timer" => Some(Input::Timeout(
                        byte(&event["generation"]),
                        byte(&event["sequence"]),
                    )),
                    "maintenance" => Some(Input::Maintenance(byte(&event["generation"]))),
                    "receive" => {
                        let bytes: Vec<_> = event["frame"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(byte)
                            .collect();
                        Frame::decode(&bytes)
                            .map(|frame| Input::Receive(node(&event["from"]), frame))
                    }
                    _ => unreachable!(),
                };
                let mut actions = Vec::new();
                if let Some(input) = input {
                    state.step(event["at"].as_u64().unwrap(), input, |output| actions.push(match output {
                        Output::Send(to, frame) => json!({"kind":"send","to":std::format!("{to}"),"frame":frame.wire()}),
                        Output::Timer {deadline,generation,sequence} => json!({"kind":"timer","at":deadline,
                            "event":{"kind":"timer","generation":generation,"sequence":sequence}}),
                        Output::Timeout => json!({"kind":"timeout"}),
                        Output::Installed(tx, cell) => json!({"kind":"installed","direction":direction(tx),"cell":[cell.slot,cell.channel]}),
                        Output::Opportunity(tx, cell) => json!({"kind":"cell-opportunity","direction":direction(tx),"slot":cell.slot,"channel":cell.channel}),
                    }));
                }
                json!(actions)
            },
            |state| {
                json!({"generation":state.generation,"sequence":state.sequence,"pending":state.deadline.is_some(),
                "cells": state.cells.iter().flatten().map(|cell| json!({"direction":direction(state.tx),"slot":cell.slot,"channel":cell.channel})).collect::<Vec<_>>()})
            },
        );
    }
}
