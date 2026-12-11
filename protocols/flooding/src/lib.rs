#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

const START: u8 = 0;
const UPDATE: u8 = 2;
const HEADER: usize = 6;
pub const MAX_VALUE_LEN: usize = 32;

/// The transition shared by publication and reception of one configuration.
/// The boolean records whether the runtime should request one broadcast.
pub fn step(current: Option<u32>, incoming: u32) -> (Option<u32>, bool) {
    let newer = match current {
        Some(version) => version < incoming,
        None => true,
    };
    if newer {
        (Some(incoming), true)
    } else {
        (current, false)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Update<'a> {
    pub origin: NodeId,
    pub version: u32,
    pub value: &'a [u8],
}

impl<'a> Update<'a> {
    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        let [UPDATE, origin, a, b, c, d, value @ ..] = bytes else {
            return None;
        };
        if value.len() > MAX_VALUE_LEN {
            return None;
        }
        Some(Self {
            origin: NodeId::from_byte(*origin)?,
            version: u32::from_le_bytes([*a, *b, *c, *d]),
            value,
        })
    }

    fn encode(self, buffer: &mut [u8; HEADER + MAX_VALUE_LEN]) -> &[u8] {
        let end = HEADER + self.value.len();
        buffer[0] = UPDATE;
        buffer[1] = self.origin.byte();
        buffer[2..HEADER].copy_from_slice(&self.version.to_le_bytes());
        buffer[HEADER..end].copy_from_slice(self.value);
        &buffer[..end]
    }
}

pub struct Flood {
    id: NodeId,
    current: Option<u32>,
    value: [u8; MAX_VALUE_LEN],
    value_len: usize,
}

impl Flood {
    pub const fn new(id: NodeId) -> Self {
        Self {
            id,
            current: None,
            value: [0; MAX_VALUE_LEN],
            value_len: 0,
        }
    }

    pub fn current(&self) -> Option<(u32, &[u8])> {
        self.current
            .map(|version| (version, &self.value[..self.value_len]))
    }

    fn accept(&mut self, update: Update<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let (current, broadcast) = step(self.current, update.version);
        self.current = current;
        if broadcast {
            self.value_len = update.value.len();
            self.value[..self.value_len].copy_from_slice(update.value);
            let mut packet = [0; HEADER + MAX_VALUE_LEN];
            emit(Action::Broadcast(update.encode(&mut packet)));
            emit(Action::Report(format_args!(
                "accepted version {} from {}",
                update.version, update.origin
            )));
        }
    }

    pub fn publish(&mut self, version: u32, value: &[u8], emit: &mut dyn FnMut(Action<'_>)) {
        if value.len() <= MAX_VALUE_LEN {
            self.accept(
                Update {
                    origin: self.id,
                    version,
                    value,
                },
                emit,
            );
        }
    }
}

impl Protocol for Flood {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start if self.id == NodeId::A => {
                emit(Action::SetTimer {
                    after_ms: 1000,
                    id: START,
                });
            }
            Event::Timer(START) if self.id == NodeId::A => self.publish(1, b"hello!", emit),
            Event::Receive { bytes, .. } => {
                if let Some(update) = Update::decode(bytes) {
                    self.accept(update, emit);
                }
            }
            // Local requests contain a little-endian version followed by the value.
            Event::Local([a, b, c, d, value @ ..]) => {
                self.publish(u32::from_le_bytes([*a, *b, *c, *d]), value, emit);
            }
            _ => {}
        }
    }
}
