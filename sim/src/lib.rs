use protocol_api::{Action, Event, NodeId, Protocol, TimerId, MAX_PACKET_LEN};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BinaryHeap};

/// A directed link. Probabilities use 0..=1000, and added delay is
/// sampled independently for each delivered copy.
#[derive(Clone, Copy, Debug, Default)]
pub struct Link {
    pub delay_ms: u32,
    pub jitter_ms: u32,
    pub loss_per_mille: u16,
    pub duplicate_per_mille: u16,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Trace {
    Broadcast {
        at_ms: u64,
        from: NodeId,
        bytes: Vec<u8>,
    },
    Unicast {
        at_ms: u64,
        from: NodeId,
        to: NodeId,
        bytes: Vec<u8>,
    },
    Report {
        at_ms: u64,
        node: NodeId,
        message: String,
    },
}

enum Input {
    Start,
    Receive { from: NodeId, bytes: Vec<u8> },
    Timer(TimerId),
    Local(Vec<u8>),
}

enum Output {
    Send { to: Option<NodeId>, bytes: Vec<u8> },
    Timer { after_ms: u32, id: TimerId },
    Report(String),
}

struct Scheduled {
    at_ms: u64,
    order: u64,
    to: NodeId,
    input: Input,
}

impl Ord for Scheduled {
    fn cmp(&self, other: &Self) -> Ordering {
        (other.at_ms, other.order).cmp(&(self.at_ms, self.order))
    }
}

impl PartialOrd for Scheduled {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Scheduled {
    fn eq(&self, other: &Self) -> bool {
        (self.at_ms, self.order) == (other.at_ms, other.order)
    }
}

impl Eq for Scheduled {}

pub struct Simulator<P> {
    nodes: BTreeMap<NodeId, P>,
    links: BTreeMap<NodeId, BTreeMap<NodeId, Link>>,
    events: BinaryHeap<Scheduled>,
    trace: Vec<Trace>,
    now: u64,
    next_order: u64,
    random: u64,
}

impl<P: Protocol> Simulator<P> {
    pub fn new(seed: u64) -> Self {
        Self {
            nodes: BTreeMap::new(),
            links: BTreeMap::new(),
            events: BinaryHeap::new(),
            trace: Vec::new(),
            now: 0,
            next_order: 0,
            random: seed,
        }
    }

    pub fn add_node(&mut self, id: NodeId, node: P) {
        assert!(!self.nodes.contains_key(&id), "node already registered");
        self.nodes.insert(id, node);
        self.enqueue(self.now, id, Input::Start);
    }

    pub fn node(&self, id: NodeId) -> Option<&P> {
        self.nodes.get(&id)
    }

    pub fn set_link(&mut self, from: NodeId, to: NodeId, link: Option<Link>) {
        assert!(from != to, "self-links are unsupported");
        assert!(
            self.nodes.contains_key(&from) && self.nodes.contains_key(&to),
            "unknown endpoint"
        );
        if let Some(link) = link {
            assert!(link.loss_per_mille <= 1000 && link.duplicate_per_mille <= 1000);
            self.links.entry(from).or_default().insert(to, link);
        } else if let Some(row) = self.links.get_mut(&from) {
            row.remove(&to);
        }
    }

    pub fn local_at(&mut self, at_ms: u64, to: NodeId, bytes: Vec<u8>) {
        assert!(at_ms >= self.now && self.nodes.contains_key(&to));
        self.enqueue(at_ms, to, Input::Local(bytes));
    }

    pub fn trace(&self) -> &[Trace] {
        &self.trace
    }

    pub fn run_until(&mut self, until_ms: u64) {
        assert!(until_ms >= self.now);
        while self
            .events
            .peek()
            .is_some_and(|item| item.at_ms <= until_ms)
        {
            let next = self.events.pop().expect("queue has an event");
            self.now = next.at_ms;
            self.deliver(next.to, &next.input);
        }
        self.now = until_ms;
    }

    fn enqueue(&mut self, at_ms: u64, to: NodeId, input: Input) {
        let order = self.next_order;
        self.next_order = order.checked_add(1).expect("event sequence exhausted");
        self.events.push(Scheduled {
            at_ms,
            order,
            to,
            input,
        });
    }

    fn deliver(&mut self, at: NodeId, input: &Input) {
        let event = match input {
            Input::Start => Event::Start,
            Input::Receive { from, bytes } => Event::Receive { from: *from, bytes },
            Input::Timer(id) => Event::Timer(*id),
            Input::Local(bytes) => Event::Local(bytes),
        };
        let mut outputs = Vec::new();
        self.nodes
            .get_mut(&at)
            .expect("scheduled node exists")
            .on_timed_event(self.now, event, &mut |action| {
                outputs.push(match action {
                    Action::Broadcast(bytes) => Output::Send {
                        to: None,
                        bytes: bytes.to_vec(),
                    },
                    Action::Unicast { to, bytes } => Output::Send {
                        to: Some(to),
                        bytes: bytes.to_vec(),
                    },
                    Action::SetTimer { after_ms, id } => Output::Timer { after_ms, id },
                    Action::Report(message) => Output::Report(message.to_string()),
                });
            });
        for output in outputs {
            match output {
                Output::Send { to, bytes } => self.send(at, to, bytes),
                Output::Timer { after_ms, id } => {
                    if let Some(when) = self.now.checked_add(u64::from(after_ms.max(1))) {
                        self.enqueue(when, at, Input::Timer(id));
                    }
                }
                Output::Report(message) => self.trace.push(Trace::Report {
                    at_ms: self.now,
                    node: at,
                    message,
                }),
            }
        }
    }

    fn send(&mut self, from: NodeId, to: Option<NodeId>, bytes: Vec<u8>) {
        if (1..=MAX_PACKET_LEN).contains(&bytes.len()) {
            match to {
                Some(to) => {
                    if let Some(&link) = self.links.get(&from).and_then(|row| row.get(&to)) {
                        self.deliver_on_link(from, to, link, &bytes);
                    }
                }
                None => {
                    // Preserve deterministic destination order while scheduling events.
                    if let Some(row) = self.links.get(&from) {
                        let targets: Vec<_> = row.iter().map(|(&id, &link)| (id, link)).collect();
                        for (id, link) in targets {
                            self.deliver_on_link(from, id, link, &bytes);
                        }
                    }
                }
            }
        }
        self.trace.push(match to {
            Some(to) => Trace::Unicast {
                at_ms: self.now,
                from,
                to,
                bytes,
            },
            None => Trace::Broadcast {
                at_ms: self.now,
                from,
                bytes,
            },
        });
    }

    fn deliver_on_link(&mut self, from: NodeId, to: NodeId, link: Link, bytes: &[u8]) {
        if self.sample(1000) < u64::from(link.loss_per_mille) {
            return;
        }
        let copies = if self.sample(1000) < u64::from(link.duplicate_per_mille) {
            2
        } else {
            1
        };
        for _ in 0..copies {
            let jitter = self.sample(u64::from(link.jitter_ms) + 1);
            let delay = (u64::from(link.delay_ms) + jitter).max(1);
            if let Some(when) = self.now.checked_add(delay) {
                self.enqueue(
                    when,
                    to,
                    Input::Receive {
                        from,
                        bytes: bytes.to_vec(),
                    },
                );
            }
        }
    }

    fn sample(&mut self, range: u64) -> u64 {
        // SplitMix64, with a fixed algorithm so a run can be replayed across platforms.
        self.random = self.random.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.random;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (value ^ (value >> 31)) % range
    }
}
