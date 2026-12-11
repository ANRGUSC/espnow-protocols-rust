#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

mod transition;

use transition::{Rank, Reply, Request, RequestKey, SEEN_CAPACITY};

const DISCOVER: u8 = 0;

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
        if self
            .seen
            .iter()
            .flatten()
            .any(|&seen| transition::same_request(seen, key))
        {
            return false;
        }
        self.seen[self.seen_next] = Some(key);
        self.seen_next = transition::next_seen_slot(self.seen_next);
        true
    }

    fn update_route(&mut self, dest: NodeId, next: NodeId, seq: u16, hops: u8) {
        let route = &mut self.routes[dest.index()];
        let old = route.map(|route| Rank {
            seq: route.seq,
            hops: route.hops,
        });
        if transition::permits_route(self.id.byte(), dest.byte(), old, Rank { seq, hops }) {
            *route = Some(Route { next, seq, hops });
        }
    }

    fn discover(&mut self, dest: NodeId, emit: &mut dyn FnMut(Action<'_>)) {
        if dest == self.id {
            return;
        }
        let Some(id) = transition::next_request_id(self.request_id) else {
            return;
        };
        self.request_id = id;
        self.seq = self.seq.saturating_add(1);
        let key = RequestKey {
            origin: self.id.byte(),
            dest: dest.byte(),
            seq: self.seq,
            id,
        };
        emit(Action::Report(format_args!("route discovery -> {dest}")));
        emit(Action::Broadcast(&transition::encode_request(Request {
            key,
            hops: 0,
        })));
    }

    fn request(&mut self, from: NodeId, mut request: Request, emit: &mut dyn FnMut(Action<'_>)) {
        let key = request.key;
        let next_hops =
            transition::request_hops(self.id.byte(), key.origin, key.dest, request.hops);
        let Some(hops) = next_hops else {
            return;
        };
        let origin = NodeId::from_byte(key.origin);
        let dest = NodeId::from_byte(key.dest);
        let (Some(origin), Some(dest)) = (origin, dest) else {
            return;
        };
        if !self.remember(key) {
            return;
        }
        request.hops = hops;
        self.update_route(origin, from, key.seq, hops);
        let reply = if dest == self.id {
            self.seq = self.seq.max(key.seq.saturating_add(1));
            Some(Reply {
                dest: key.dest,
                seq: self.seq,
                origin: key.origin,
                hops: 0,
            })
        } else {
            self.route(dest)
                .filter(|route| route.next != from)
                .map(|route| Reply {
                    dest: key.dest,
                    seq: route.seq,
                    origin: key.origin,
                    hops: route.hops,
                })
        };
        if let Some(reply) = reply {
            if let Some(reverse) = self.route(origin) {
                emit(Action::Unicast {
                    to: reverse.next,
                    bytes: &transition::encode_reply(reply),
                });
            }
        } else if transition::can_forward(request.hops) {
            emit(Action::Broadcast(&transition::encode_request(request)));
        }
    }

    fn reply(&mut self, from: NodeId, mut reply: Reply, emit: &mut dyn FnMut(Action<'_>)) {
        let next_hops =
            transition::reply_hops(self.id.byte(), reply.origin, reply.dest, reply.hops);
        let Some(hops) = next_hops else {
            return;
        };
        let origin = NodeId::from_byte(reply.origin);
        let dest = NodeId::from_byte(reply.dest);
        let (Some(origin), Some(dest)) = (origin, dest) else {
            return;
        };
        reply.hops = hops;
        self.update_route(dest, from, reply.seq, hops);
        if origin == self.id {
            if let Some(route) = self.route(dest) {
                emit(Action::Report(format_args!(
                    "route to {} via {}, hops={}",
                    dest, route.next, route.hops
                )));
            }
        } else if transition::can_forward(reply.hops) {
            if let Some(reverse) = self.route(origin).filter(|route| route.next != from) {
                emit(Action::Unicast {
                    to: reverse.next,
                    bytes: &transition::encode_reply(reply),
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
                if let Some(request) = transition::decode_request(bytes) {
                    self.request(from, request, emit);
                } else if let Some(reply) = transition::decode_reply(bytes) {
                    self.reply(from, reply, emit);
                }
            }
            _ => {}
        }
    }
}
