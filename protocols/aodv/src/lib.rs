#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

const DISCOVER: u8 = 0;
const RREQ: u8 = 1;
const RREP: u8 = 2;
const SEEN_CAPACITY: usize = 32;
const MAX_HOPS: u8 = NodeId::COUNT as u8 - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RequestKey {
    origin: NodeId,
    dest: NodeId,
    seq: u16,
    id: u16,
}

#[derive(Clone, Copy)]
struct Request {
    key: RequestKey,
    hops: u8,
}

impl Request {
    fn decode(bytes: &[u8]) -> Option<Self> {
        let [RREQ, origin, dest, seq_lo, seq_hi, id_lo, id_hi, hops] = *bytes else {
            return None;
        };
        Some(Self {
            key: RequestKey {
                origin: NodeId::from_byte(origin)?,
                dest: NodeId::from_byte(dest)?,
                seq: u16::from_le_bytes([seq_lo, seq_hi]),
                id: u16::from_le_bytes([id_lo, id_hi]),
            },
            hops,
        })
    }

    fn encode(self) -> [u8; 8] {
        let [seq_lo, seq_hi] = self.key.seq.to_le_bytes();
        let [id_lo, id_hi] = self.key.id.to_le_bytes();
        [
            RREQ,
            self.key.origin.byte(),
            self.key.dest.byte(),
            seq_lo,
            seq_hi,
            id_lo,
            id_hi,
            self.hops,
        ]
    }
}

#[derive(Clone, Copy)]
struct Reply {
    dest: NodeId,
    seq: u16,
    origin: NodeId,
    hops: u8,
}

impl Reply {
    fn decode(bytes: &[u8]) -> Option<Self> {
        let [RREP, dest, seq_lo, seq_hi, origin, hops] = *bytes else {
            return None;
        };
        Some(Self {
            dest: NodeId::from_byte(dest)?,
            seq: u16::from_le_bytes([seq_lo, seq_hi]),
            origin: NodeId::from_byte(origin)?,
            hops,
        })
    }

    fn encode(self) -> [u8; 6] {
        let [seq_lo, seq_hi] = self.seq.to_le_bytes();
        [
            RREP,
            self.dest.byte(),
            seq_lo,
            seq_hi,
            self.origin.byte(),
            self.hops,
        ]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub next: NodeId,
    pub seq: u16,
    pub hops: u8,
}

pub struct Aodv {
    id: NodeId,
    demo_target: NodeId,
    seq: u16,
    request_id: u16,
    routes: [Option<Route>; NodeId::COUNT],
    seen: [Option<RequestKey>; SEEN_CAPACITY],
    seen_next: usize,
}

impl Aodv {
    pub const fn new(id: NodeId, demo_target: NodeId) -> Self {
        Self {
            id,
            demo_target,
            seq: 0,
            request_id: 0,
            routes: [None; NodeId::COUNT],
            seen: [None; SEEN_CAPACITY],
            seen_next: 0,
        }
    }

    pub fn route(&self, dest: NodeId) -> Option<Route> {
        self.routes[dest.index()]
    }

    fn remember(&mut self, key: RequestKey) -> bool {
        if self.seen.contains(&Some(key)) {
            return false;
        }
        self.seen[self.seen_next] = Some(key);
        self.seen_next = (self.seen_next + 1) % SEEN_CAPACITY;
        true
    }

    fn update_route(&mut self, dest: NodeId, next: NodeId, seq: u16, hops: u8) {
        let route = &mut self.routes[dest.index()];
        if dest != self.id
            && route.is_none_or(|old| seq > old.seq || (seq == old.seq && hops < old.hops))
        {
            *route = Some(Route { next, seq, hops });
        }
    }

    fn discover(&mut self, dest: NodeId, emit: &mut dyn FnMut(Action<'_>)) {
        if dest == self.id {
            return;
        }
        let Some(id) = self.request_id.checked_add(1) else {
            return;
        };
        self.request_id = id;
        self.seq = self.seq.saturating_add(1);
        let key = RequestKey {
            origin: self.id,
            dest,
            seq: self.seq,
            id,
        };
        emit(Action::Report(format_args!("route discovery -> {dest}")));
        emit(Action::Broadcast(&Request { key, hops: 0 }.encode()));
    }

    fn request(&mut self, from: NodeId, mut request: Request, emit: &mut dyn FnMut(Action<'_>)) {
        let RequestKey {
            origin, dest, seq, ..
        } = request.key;
        if origin == self.id
            || origin == dest
            || request.hops >= MAX_HOPS
            || !self.remember(request.key)
        {
            return;
        }
        request.hops += 1;
        self.update_route(origin, from, seq, request.hops);
        let reply = if dest == self.id {
            self.seq = self.seq.max(seq.saturating_add(1));
            Some(Reply {
                dest,
                seq: self.seq,
                origin,
                hops: 0,
            })
        } else {
            self.route(dest)
                .filter(|route| route.next != from)
                .map(|route| Reply {
                    dest,
                    seq: route.seq,
                    origin,
                    hops: route.hops,
                })
        };
        if let Some(reply) = reply {
            if let Some(reverse) = self.route(origin) {
                emit(Action::Unicast {
                    to: reverse.next,
                    bytes: &reply.encode(),
                });
            }
        } else if request.hops < MAX_HOPS {
            emit(Action::Broadcast(&request.encode()));
        }
    }

    fn reply(&mut self, from: NodeId, mut reply: Reply, emit: &mut dyn FnMut(Action<'_>)) {
        if reply.dest == self.id || reply.dest == reply.origin || reply.hops >= MAX_HOPS {
            return;
        }
        reply.hops += 1;
        self.update_route(reply.dest, from, reply.seq, reply.hops);
        if reply.origin == self.id {
            if let Some(route) = self.route(reply.dest) {
                emit(Action::Report(format_args!(
                    "route to {} via {}, hops={}",
                    reply.dest, route.next, route.hops
                )));
            }
        } else if reply.hops < MAX_HOPS {
            if let Some(reverse) = self.route(reply.origin).filter(|route| route.next != from) {
                emit(Action::Unicast {
                    to: reverse.next,
                    bytes: &reply.encode(),
                });
            }
        }
    }
}

impl Protocol for Aodv {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start if self.id == NodeId::A => {
                emit(Action::SetTimer {
                    after_ms: 1000,
                    id: DISCOVER,
                });
            }
            Event::Timer(DISCOVER) if self.id == NodeId::A => self.discover(self.demo_target, emit),
            Event::Local([dest]) => {
                if let Some(dest) = NodeId::from_byte(*dest) {
                    self.discover(dest, emit);
                }
            }
            Event::Receive { from, bytes } if from != self.id => {
                if let Some(request) = Request::decode(bytes) {
                    self.request(from, request, emit);
                } else if let Some(reply) = Reply::decode(bytes) {
                    self.reply(from, reply, emit);
                }
            }
            _ => {}
        }
    }
}
