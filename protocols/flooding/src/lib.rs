#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

mod wire;

pub use wire::MAX_VALUE_LEN;
use wire::{handle_frame, HEADER};

const START: u8 = 0;
const _: () = assert!(wire::MAX_FRAME_LEN == HEADER + MAX_VALUE_LEN);

/// The transition shared by publication and reception of one configuration.
/// The boolean records whether the runtime should request one broadcast.
pub fn step(current: Option<u32>, incoming: u32) -> (Option<u32>, bool) {
    if wire::is_newer(current, incoming) {
        (Some(incoming), true)
    } else {
        (current, false)
    }
}

/// Existing board-table mode, restricted to ASCII A through Z.
pub type Flood = FloodNode<NodeId>;
pub type Update<'a> = FloodUpdate<'a, NodeId>;

/// Full byte domain, including 0 and 255. Node 0 starts the demo timer.
pub type ByteFlood = FloodNode<u8>;
pub type ByteUpdate<'a> = FloodUpdate<'a, u8>;

/// Mapping between a runtime identity and the one-byte origin field.
pub trait Identity: Copy + Eq + core::fmt::Display {
    const STARTER: Self;
    fn byte(self) -> u8;
    fn from_byte(byte: u8) -> Option<Self>;
}

impl Identity for NodeId {
    const STARTER: Self = NodeId::A;
    fn byte(self) -> u8 {
        self.byte()
    }
    fn from_byte(byte: u8) -> Option<Self> {
        NodeId::from_byte(byte)
    }
}

impl Identity for u8 {
    const STARTER: Self = 0;
    fn byte(self) -> u8 {
        self
    }
    fn from_byte(byte: u8) -> Option<Self> {
        Some(byte)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloodUpdate<'a, I> {
    pub origin: I,
    pub version: u32,
    pub value: &'a [u8],
}

impl<'a, I: Identity> FloodUpdate<'a, I> {
    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        let snapshot = wire::decode(bytes)?;
        Some(Self {
            origin: I::from_byte(snapshot.origin)?,
            version: snapshot.version,
            value: snapshot.value,
        })
    }

    fn encode(self, buffer: &mut [u8; HEADER + MAX_VALUE_LEN]) -> &[u8] {
        let end = HEADER + self.value.len();
        buffer[..HEADER].copy_from_slice(&wire::header(self.origin.byte(), self.version));
        buffer[HEADER..end].copy_from_slice(self.value);
        &buffer[..end]
    }
}

pub struct FloodNode<I> {
    id: I,
    current: Option<u32>,
    value: [u8; MAX_VALUE_LEN],
    value_len: usize,
}

impl<I: Identity> FloodNode<I> {
    pub const fn new(id: I) -> Self {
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

    fn receive(&mut self, bytes: &[u8], emit: &mut dyn FnMut(Action<'_, I>)) {
        let Some(accepted) = handle_frame(self.current, bytes) else {
            return;
        };
        let snapshot = accepted.snapshot;
        let Some(origin) = I::from_byte(snapshot.origin) else {
            return;
        };
        self.current = Some(snapshot.version);
        self.value_len = snapshot.value.len();
        self.value[..self.value_len].copy_from_slice(snapshot.value);
        emit(Action::Broadcast(accepted.broadcast));
        emit(Action::Report(format_args!(
            "accepted version {} from {}",
            snapshot.version, origin
        )));
    }

    pub fn publish(&mut self, version: u32, value: &[u8], emit: &mut dyn FnMut(Action<'_, I>)) {
        if value.len() <= MAX_VALUE_LEN {
            let mut packet = [0; HEADER + MAX_VALUE_LEN];
            let update = FloodUpdate {
                origin: self.id,
                version,
                value,
            };
            self.receive(update.encode(&mut packet), emit);
        }
    }
}

impl<I: Identity> Protocol<I> for FloodNode<I> {
    fn on_event(&mut self, event: Event<'_, I>, emit: &mut dyn FnMut(Action<'_, I>)) {
        match event {
            Event::Start if self.id == I::STARTER => {
                emit(Action::SetTimer {
                    after_ms: 1000,
                    id: START,
                });
            }
            Event::Timer(START) if self.id == I::STARTER => self.publish(1, b"hello!", emit),
            Event::Receive { bytes, .. } => self.receive(bytes, emit),
            // Local requests contain a little-endian version followed by the value.
            Event::Local([a, b, c, d, value @ ..]) => {
                self.publish(u32::from_le_bytes([*a, *b, *c, *d]), value, emit);
            }
            _ => {}
        }
    }
}
