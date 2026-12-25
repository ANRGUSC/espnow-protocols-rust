#![no_std]

use core::fmt;

/// Portable packet size supported by the simulator and the C radio adapter.
pub const MAX_PACKET_LEN: usize = 240;

/// Node identifiers are literal wire bytes. The board demo uses ASCII A through Z.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(u8);

impl NodeId {
    pub const COUNT: usize = 256;
    pub const A: Self = Self::letter(b'A');

    pub const fn new(byte: u8) -> Self {
        Self(byte)
    }

    /// Compatibility constructor. All byte values are now valid.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        Some(Self(byte))
    }

    pub const fn from_letter(byte: u8) -> Option<Self> {
        if byte.is_ascii_uppercase() {
            Some(Self(byte))
        } else {
            None
        }
    }

    pub const fn letter(byte: u8) -> Self {
        assert!(byte.is_ascii_uppercase());
        Self(byte)
    }

    pub const fn byte(self) -> u8 {
        self.0
    }

    pub const fn from_index(index: usize) -> Self {
        assert!(index < Self::COUNT);
        Self(b'A'.wrapping_add(index as u8))
    }

    pub fn all() -> impl Iterator<Item = Self> {
        (0..=u8::MAX).map(Self)
    }

    /// Dense table offset preserving the original A = 0, ..., Z = 25.
    pub const fn index(self) -> usize {
        self.0.wrapping_sub(b'A') as usize
    }
}

impl fmt::Display for NodeId {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_ascii_uppercase() {
            fmt::Display::fmt(&char::from(self.0), out)
        } else {
            write!(out, "{}", self.0)
        }
    }
}

/// A fixed-size set for the node-ID space.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NodeSet([u64; 4]);

impl NodeSet {
    pub const fn is_empty(self) -> bool {
        self.0[0] | self.0[1] | self.0[2] | self.0[3] == 0
    }

    pub const fn contains(self, node: NodeId) -> bool {
        self.0[node.index() / 64] & (1 << (node.index() % 64)) != 0
    }

    pub fn insert(&mut self, node: NodeId) -> bool {
        let was_present = self.contains(node);
        self.0[node.index() / 64] |= 1 << (node.index() % 64);
        !was_present
    }

    pub fn remove(&mut self, node: NodeId) -> bool {
        let was_present = self.contains(node);
        self.0[node.index() / 64] &= !(1 << (node.index() % 64));
        was_present
    }

    pub fn iter(self) -> impl Iterator<Item = NodeId> {
        NodeId::all().filter(move |id| self.contains(*id))
    }
}

impl FromIterator<NodeId> for NodeSet {
    fn from_iter<T: IntoIterator<Item = NodeId>>(iter: T) -> Self {
        let mut set = Self::default();
        for node in iter {
            set.insert(node);
        }
        set
    }
}

pub type TimerId = u8;

#[derive(Clone, Copy, Debug)]
pub enum Event<'a> {
    Start,
    Receive { from: NodeId, bytes: &'a [u8] },
    Timer(TimerId),
    Local(&'a [u8]),
}

#[derive(Clone, Copy, Debug)]
pub enum Action<'a> {
    Broadcast(&'a [u8]),
    Unicast { to: NodeId, bytes: &'a [u8] },
    SetTimer { after_ms: u32, id: TimerId },
    Report(fmt::Arguments<'a>),
}

/// Runs one node's transition. The runtime consumes action data before the
/// callback returns and delivers subsequent events outside this transition.
pub trait Protocol {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>));

    /// Dispatch with the runtime's monotonic clock in milliseconds.
    fn on_timed_event(&mut self, _now_ms: u64, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        self.on_event(event, emit);
    }
}
