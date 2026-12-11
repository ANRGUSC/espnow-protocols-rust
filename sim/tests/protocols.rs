use aodv::Aodv;
use consensus::Consensus;
use echo::Echo;
use espnow_sim::{Link, Simulator, Trace};
use flooding::{Flood, Update};
use hello::Hello;
use leader_election::Election;
use protocol_api::{Action, Event, NodeId, Protocol};
use two_phase_commit::{TwoPhaseCommit, COORDINATOR, PARTICIPANTS};

const A: NodeId = NodeId::A;
const B: NodeId = NodeId::letter(b'B');
const C: NodeId = NodeId::letter(b'C');
const D: NodeId = NodeId::letter(b'D');
const E: NodeId = NodeId::letter(b'E');

fn connect<P: Protocol>(sim: &mut Simulator<P>, a: NodeId, b: NodeId, link: Link) {
    sim.set_link(a, b, Some(link));
    sim.set_link(b, a, Some(link));
}

fn publish(version: u32, value: &[u8]) -> Vec<u8> {
    let mut request = version.to_le_bytes().to_vec();
    request.extend_from_slice(value);
    request
}

fn broadcasts(sim: &Simulator<Flood>, version: u32) -> usize {
    sim.trace()
        .iter()
        .filter(|entry| match entry {
            Trace::Broadcast { bytes, .. } => {
                Update::decode(bytes).is_some_and(|update| update.version == version)
            }
            _ => false,
        })
        .count()
}

#[test]
fn flood_reaches_the_line_once_per_node_per_version() {
    let mut sim = Simulator::new(42);
    for id in [A, B, C] {
        sim.add_node(id, Flood::new(id));
    }
    let link = Link {
        delay_ms: 10,
        jitter_ms: 20,
        duplicate_per_mille: 1000,
        ..Link::default()
    };
    connect(&mut sim, A, B, link);
    connect(&mut sim, B, C, link);
    sim.local_at(2000, A, publish(2, b"second"));
    sim.local_at(2020, A, publish(2, b"duplicate at publisher"));
    sim.local_at(2040, C, publish(1, b"stale at another publisher"));
    sim.run_until(2200);
    for id in [A, B, C] {
        assert_eq!(
            sim.node(id).unwrap().current(),
            Some((2, b"second".as_slice()))
        );
    }
    assert_eq!(broadcasts(&sim, 1), 3);
    assert_eq!(broadcasts(&sim, 2), 3);
}

#[test]
fn flood_ignores_reordering_and_counts_failed_radio_delivery_as_one_request() {
    let mut sim = Simulator::new(5);
    for id in [A, B, C] {
        sim.add_node(id, Flood::new(id));
    }
    sim.set_link(
        A,
        B,
        Some(Link {
            delay_ms: 300,
            ..Link::default()
        }),
    );
    sim.set_link(
        B,
        C,
        Some(Link {
            loss_per_mille: 1000,
            ..Link::default()
        }),
    );
    sim.run_until(1001);
    sim.set_link(A, B, Some(Link::default()));
    sim.local_at(1020, A, publish(2, b"new"));
    sim.run_until(1500);
    assert_eq!(sim.node(B).unwrap().current(), Some((2, b"new".as_slice())));
    assert_eq!(sim.node(C).unwrap().current(), None);
    assert_eq!(broadcasts(&sim, 1), 1);
    assert_eq!(broadcasts(&sim, 2), 2);
}

#[test]
fn flood_rejects_invalid_wire_and_preserves_first_value_for_a_version() {
    let mut node = Flood::new(B);
    for bytes in [
        &[2, b'A', 1, 0][..],
        &[2, 0, 1, 0, 0, 0],
        &[1, b'A', 1, 0, 0, 0],
        &[2; 39],
    ] {
        node.on_event(Event::Receive { from: A, bytes }, &mut |_| {
            panic!("invalid packet emitted an action")
        });
    }
    let mut captured = Vec::new();
    node.publish(u32::MAX, b"valid", &mut |action| {
        if let Action::Broadcast(bytes) = action {
            captured.extend_from_slice(bytes);
        }
    });
    assert_eq!(
        Update::decode(&captured),
        Some(Update {
            origin: B,
            version: u32::MAX,
            value: b"valid"
        })
    );
    node.publish(u32::MAX, b"duplicate", &mut |_| {
        panic!("duplicate emitted an action")
    });
    assert_eq!(node.current(), Some((u32::MAX, b"valid".as_slice())));
}

#[test]
fn echo_builds_one_tree_in_a_triangle_with_duplicate_messages() {
    let mut sim = Simulator::new(10);
    for id in [A, B, C] {
        let peers = [A, B, C].into_iter().filter(|&peer| peer != id).collect();
        sim.add_node(id, Echo::new(id, peers));
    }
    let link = Link {
        delay_ms: 5,
        duplicate_per_mille: 1000,
        ..Link::default()
    };
    for (a, b) in [(A, B), (A, C), (B, C)] {
        connect(&mut sim, a, b, link);
    }
    sim.run_until(2000);
    let root = sim.node(A).unwrap();
    assert!(root.is_complete());
    assert_eq!(root.children().iter().collect::<Vec<_>>(), [B, C]);
    for id in [B, C] {
        let node = sim.node(id).unwrap();
        assert_eq!(node.parent(), Some(A));
        assert!(node.children().is_empty());
    }
    let completions = sim.trace().iter().filter(|entry| {
        matches!(entry, Trace::Report { node: A, message, .. } if message == "echo complete")
    }).count();
    assert_eq!(completions, 1);
}

#[test]
fn echo_duplicate_parent_explore_does_not_finish_before_the_child() {
    let mut sim = Simulator::new(1);
    sim.add_node(A, Echo::new(A, [B].into_iter().collect()));
    sim.add_node(B, Echo::new(B, [A, C].into_iter().collect()));
    sim.add_node(C, Echo::new(C, [B].into_iter().collect()));
    sim.set_link(
        A,
        B,
        Some(Link {
            delay_ms: 5,
            duplicate_per_mille: 1000,
            ..Link::default()
        }),
    );
    sim.set_link(B, A, Some(Link::default()));
    connect(
        &mut sim,
        B,
        C,
        Link {
            delay_ms: 20,
            ..Link::default()
        },
    );

    sim.run_until(1510);
    let relay = sim.node(B).unwrap();
    assert_eq!(relay.parent(), Some(A));
    assert!(!relay.is_complete());
    assert!(!sim.node(A).unwrap().is_complete());
    assert!(!sim
        .trace()
        .iter()
        .any(|entry| matches!(entry, Trace::Unicast { from: B, to: A, .. })));

    sim.run_until(1600);
    let root = sim.node(A).unwrap();
    assert!(root.is_complete());
    assert_eq!(root.children().iter().collect::<Vec<_>>(), [B]);
    assert_eq!(
        sim.node(B).unwrap().children().iter().collect::<Vec<_>>(),
        [C]
    );
}

#[test]
fn echo_finite_schedule_can_lose_the_only_reply() {
    let mut sim = Simulator::new(2);
    sim.add_node(A, Echo::new(A, [B].into_iter().collect()));
    sim.add_node(B, Echo::new(B, [A].into_iter().collect()));
    sim.set_link(
        A,
        B,
        Some(Link {
            duplicate_per_mille: 1000,
            ..Link::default()
        }),
    );
    sim.set_link(
        B,
        A,
        Some(Link {
            loss_per_mille: 1000,
            ..Link::default()
        }),
    );

    sim.run_until(10_000);
    assert!(sim.node(B).unwrap().is_complete());
    assert!(!sim.node(A).unwrap().is_complete());
    assert_eq!(
        sim.trace()
            .iter()
            .filter(
                |entry| matches!(entry, Trace::Unicast { from: B, to: A, bytes, .. }
                if bytes.as_slice() == [2, b'B'])
            )
            .count(),
        1,
    );
}

#[test]
fn aodv_discovers_a_route_along_the_line() {
    let mut sim = Simulator::new(1);
    let ids = [A, B, C, D, E];
    for id in ids {
        sim.add_node(id, Aodv::new(id, E));
    }
    for pair in ids.windows(2) {
        connect(
            &mut sim,
            pair[0],
            pair[1],
            Link {
                duplicate_per_mille: 1000,
                ..Link::default()
            },
        );
    }
    sim.run_until(2000);
    for (index, pair) in ids.windows(2).enumerate() {
        let route = sim.node(pair[0]).unwrap().route(E).unwrap();
        assert_eq!(route.next, pair[1]);
        assert_eq!(usize::from(route.hops), 4 - index);
    }
    assert!(sim.node(E).unwrap().route(E).is_none());
}

#[test]
fn vote_collection_and_election_converge_when_all_messages_arrive() {
    let mut votes = Simulator::new(2);
    let mut election = Simulator::new(2);
    for id in [A, B, C] {
        votes.add_node(id, Consensus::new(id, id != A));
        // Equal ranks at the two ends exercise deterministic tie breaking.
        election.add_node(id, Election::new(id, u32::from(id != B)));
    }
    for (a, b) in [(A, B), (B, C)] {
        connect(&mut votes, a, b, Link::default());
        connect(&mut election, a, b, Link::default());
    }
    votes.run_until(15_000);
    election.run_until(10_000);
    for id in [A, B, C] {
        assert_eq!(votes.node(id).unwrap().decision(), Some(true));
        assert_eq!(election.node(id).unwrap().leader(), (C, 2));
    }
}

#[test]
fn two_phase_commit_commits_only_with_a_yes_from_every_participant() {
    for dissenter in [None, Some(PARTICIPANTS[2])] {
        let mut sim = Simulator::new(4);
        sim.add_node(COORDINATOR, TwoPhaseCommit::new(COORDINATOR, true));
        for id in PARTICIPANTS {
            sim.add_node(id, TwoPhaseCommit::new(id, dissenter != Some(id)));
            connect(
                &mut sim,
                COORDINATOR,
                id,
                Link {
                    duplicate_per_mille: 1000,
                    ..Link::default()
                },
            );
        }
        sim.run_until(2000);
        for id in [
            COORDINATOR,
            PARTICIPANTS[0],
            PARTICIPANTS[1],
            PARTICIPANTS[2],
        ] {
            assert_eq!(sim.node(id).unwrap().decision(), Some(dissenter.is_none()));
        }
    }
}

#[test]
fn two_phase_commit_ignores_votes_from_nonparticipants() {
    let mut node = TwoPhaseCommit::new(COORDINATOR, true);
    node.on_event(Event::Timer(0), &mut |_| {});
    for from in [PARTICIPANTS[0], PARTICIPANTS[1], A, B] {
        node.on_event(
            Event::Receive {
                from,
                bytes: &[2, 1],
            },
            &mut |_| panic!("unexpected decision"),
        );
    }
    assert_eq!(node.decision(), None);
}

#[test]
fn two_phase_commit_stays_undecided_when_a_vote_is_lost() {
    let mut sim = Simulator::new(4);
    sim.add_node(COORDINATOR, TwoPhaseCommit::new(COORDINATOR, true));
    for id in PARTICIPANTS {
        sim.add_node(id, TwoPhaseCommit::new(id, true));
        connect(&mut sim, COORDINATOR, id, Link::default());
    }
    sim.set_link(
        PARTICIPANTS[2],
        COORDINATOR,
        Some(Link {
            loss_per_mille: 1000,
            ..Link::default()
        }),
    );

    sim.run_until(30_000);
    for id in [
        COORDINATOR,
        PARTICIPANTS[0],
        PARTICIPANTS[1],
        PARTICIPANTS[2],
    ] {
        assert_eq!(sim.node(id).unwrap().decision(), None);
    }
    assert!(sim.trace().iter().any(|entry| matches!(entry,
        Trace::Unicast { from, to, bytes, .. }
            if *from == PARTICIPANTS[2] && *to == COORDINATOR && bytes.as_slice() == [2, 1]
    )));
}

#[test]
fn hello_repeats_on_one_shot_timers() {
    let mut sim = Simulator::new(3);
    sim.add_node(A, Hello(A));
    sim.add_node(B, Hello(B));
    connect(&mut sim, A, B, Link::default());
    sim.run_until(3001);
    let reports: Vec<_> = sim
        .trace()
        .iter()
        .filter_map(|entry| match entry {
            Trace::Report {
                at_ms,
                node: B,
                message,
            } => Some((*at_ms, message.as_str())),
            _ => None,
        })
        .collect();
    assert_eq!(
        reports,
        [(1001, "got 'hi' from A"), (3001, "got 'hi' from A")]
    );
}
