#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

pub mod transition;

pub type Demo = RingNode;

pub struct RingNode {
    predecessor: NodeId,
    bottom: bool,
    modulus: u16,
    cached: bool,
    pub value: u16,
    pub moves: u64,
    pub cached_value: Option<u16>,
    sequence: u16,
    cached_sequence: u16,
}

impl RingNode {
    pub fn new(
        predecessor: NodeId,
        bottom: bool,
        size: u16,
        modulus: u16,
        value: u16,
        cached: bool,
    ) -> Option<Self> {
        (2 <= size && size <= modulus && modulus <= 256 && value < modulus).then_some(Self {
            predecessor,
            bottom,
            modulus,
            cached,
            value,
            moves: 0,
            cached_value: None,
            sequence: 0,
            cached_sequence: 0,
        })
    }

    pub fn for_demo(id: NodeId) -> Self {
        let predecessor = match id.byte() {
            b'A' => b'C',
            b'B' => b'A',
            _ => b'B',
        };
        Self::new(
            NodeId::letter(predecessor),
            id == NodeId::A,
            3,
            3,
            (id.byte() - b'A') as u16 % 3,
            true,
        )
        .unwrap()
    }

    pub fn advertise(&mut self) -> Option<(u16, u16)> {
        if !self.cached {
            return None;
        }
        self.sequence = self.sequence.checked_add(1)?;
        Some((self.sequence, self.value))
    }

    pub fn receive(&mut self, from: NodeId, sequence: u16, value: u16) {
        if self.cached
            && from == self.predecessor
            && sequence > self.cached_sequence
            && value < self.modulus
        {
            self.cached_sequence = sequence;
            self.cached_value = Some(value);
        }
    }

    pub fn activate(&mut self, read: Option<u16>) -> Option<(u16, u16, u16)> {
        let read = if self.cached { self.cached_value } else { read }?;
        let old = self.value;
        self.value = transition::next_register(self.bottom, old, read, self.modulus)?;
        self.moves = self.moves.saturating_add(1);
        Some((old, read, self.value))
    }
}

impl Protocol for RingNode {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => emit(Action::SetTimer {
                after_ms: 250,
                id: 0,
            }),
            Event::Timer(0) => {
                if let Some((old, read, next)) = self.activate(None) {
                    emit(Action::Report(format_args!(
                        "register {old} -> {next}; predecessor cache {read}"
                    )));
                }
                if let Some((sequence, value)) = self.advertise() {
                    let [a, b] = sequence.to_le_bytes();
                    let [c, d] = value.to_le_bytes();
                    emit(Action::Broadcast(&[a, b, c, d]));
                    emit(Action::SetTimer {
                        after_ms: 750,
                        id: 0,
                    });
                }
            }
            Event::Receive {
                from,
                bytes: [a, b, c, d],
            } => {
                self.receive(
                    from,
                    u16::from_le_bytes([*a, *b]),
                    u16::from_le_bytes([*c, *d]),
                );
            }
            _ => {}
        }
    }
}
