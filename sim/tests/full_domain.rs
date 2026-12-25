use espnow_sim::{Link, Simulator, Trace};
use protocol_api::{NodeId, NodeSet, Protocol, MAX_PACKET_LEN};

#[test]
fn all_identities_are_distinct_and_sets_preserve_every_bit() {
    let mut set = NodeSet::default();
    for id in NodeId::all() {
        assert_eq!(NodeId::from_byte(id.byte()), Some(id));
        assert_eq!(NodeId::from_index(id.index()), id);
        assert!(set.insert(id));
        assert!(!set.insert(id));
    }
    assert!(set.iter().eq(NodeId::all()));
    for id in NodeId::all() {
        assert!(set.remove(id));
        assert!(!set.contains(id));
    }
    assert!(set.is_empty());
    assert_eq!(NodeId::all().count(), 256);
    assert_eq!(NodeId::A.index(), 0);
}

fn ring<P: Protocol>(make: impl Fn(NodeId) -> P) -> Simulator<P> {
    let mut sim = Simulator::new(42);
    for id in NodeId::all() {
        sim.add_node(id, make(id));
    }
    for id in NodeId::all() {
        sim.set_link(
            id,
            NodeId::new(id.byte().wrapping_add(1)),
            Some(Link {
                delay_ms: 1,
                ..Link::default()
            }),
        );
    }
    sim.run_until(1500);
    for id in NodeId::all() {
        assert!(sim.node(id).is_some());
    }
    for event in sim.trace() {
        if let Trace::Broadcast { bytes, .. } | Trace::Unicast { bytes, .. } = event {
            assert!((1..=MAX_PACKET_LEN).contains(&bytes.len()));
        }
    }
    sim
}

#[test]
fn all_protocol_demos_run_with_256_registered_nodes() {
    ring(hello::Hello);
    ring(flooding::Flood::new);
    ring(|id| echo::Echo::new(id, NodeSet::default()));
    ring(|id| aodv::Aodv::new(id, NodeId::new(255)));
    ring(|id| consensus::Consensus::new(id, true));
    ring(|id| leader_election::Election::new(id, 42));
    ring(|id| two_phase_commit::TwoPhaseCommit::new(id, true));
    ring(coap_confirmable::Demo::for_demo);
    ring(|id| trickle::Demo::with_seed(id, 42));
    ring(tag_aggregation::Demo::for_demo);
    ring(g_counter::Demo::for_demo);
    ring(spray_and_wait::Demo::for_demo);
    ring(paged_dissemination::Demo::for_demo);
    ring(ctp_collection::Demo::for_demo);
    ring(distributed_snapshot::Demo::for_demo);
    ring(stabilizing_ring::Demo::for_demo);
    ring(push_sum::Demo::for_demo);
    ring(ftsp_sync::Demo::for_demo);
    ring(sixp_schedule::Demo::for_demo);
    ring(orw_forwarding::Demo::for_demo);
    ring(beacon_etx::Demo::for_demo);
    ring(bcp_collection::Demo::for_demo);
}

#[test]
fn last_candidate_and_all_votes_reach_every_node() {
    let mut election = ring(|id| leader_election::Election::new(id, 42));
    election.run_until(10000);
    let mut vote = ring(|id| consensus::Consensus::new(id, id.byte() >= 127));
    vote.run_until(15000);
    for id in NodeId::all() {
        assert_eq!(election.node(id).unwrap().leader(), (NodeId::new(255), 43));
        assert_eq!(vote.node(id).unwrap().decision(), Some(true));
    }
    assert_eq!(vote.trace().iter().filter(|e|matches!(e,Trace::Report{message,..} if message.contains("votes seen=256, ones=129"))).count(),256);
}

#[test]
fn longest_simple_route_has_255_hops() {
    let mut sim = Simulator::new(1);
    let dest = NodeId::new(255);
    for id in NodeId::all() {
        sim.add_node(id, aodv::Aodv::new(id, dest));
    }
    for byte in 0..255 {
        let (a, b) = (NodeId::new(byte), NodeId::new(byte + 1));
        sim.set_link(a, b, Some(Link::default()));
        sim.set_link(b, a, Some(Link::default()));
    }
    sim.local_at(0, NodeId::new(0), vec![255]);
    sim.run_until(999);
    assert_eq!(
        sim.node(NodeId::new(0)).unwrap().route(dest).unwrap().hops,
        255
    );
}

#[test]
fn full_roster_commit_and_abort_with_duplicate_messages() {
    use two_phase_commit::GroupCommit;
    let root = NodeId::new(0);
    let peers: NodeSet = NodeId::all().skip(1).collect();
    for unanimous in [true, false] {
        let mut sim = Simulator::new(3);
        for id in NodeId::all() {
            sim.add_node(
                id,
                GroupCommit::new(id, root, peers, unanimous || id.byte() != 255).unwrap(),
            );
        }
        for id in peers.iter() {
            let link = Some(Link {
                duplicate_per_mille: 1000,
                ..Link::default()
            });
            sim.set_link(root, id, link);
            sim.set_link(id, root, link);
        }
        sim.run_until(10);
        for id in NodeId::all() {
            assert_eq!(sim.node(id).unwrap().decision(), Some(unanimous));
        }
    }
}

#[test]
fn root_counts_256_samples_without_wrapping() {
    use tag_aggregation::{Aggregate, Collector};
    let children: Vec<_> = NodeId::all().skip(1).map(|id| (id, 1)).collect();
    let mut root = Collector::new(NodeId::new(0), None, &children).unwrap();
    root.open(1, 1);
    for (id, _) in children {
        root.receive(
            id,
            Aggregate {
                epoch: 1,
                sum: 1,
                count: 1,
            },
        );
    }
    let result = root.result().unwrap();
    assert_eq!((result.sum, result.count), (256, 256));
    assert_eq!(Aggregate::decode(&result.encode()), Some(result));
}

#[test]
fn counter_pages_survive_loss_reordering_and_duplicates() {
    use g_counter::{Counter, Summary, WIRE_CAPACITY};
    for size in [59, 60, 64, 255, 256] {
        let roster: Vec<_> = NodeId::all().take(size).collect();
        let words: Vec<_> = (0..size as u32).collect();
        let mut replica = Counter::new(roster[0], &roster, 7, 100, &vec![0; size]).unwrap();
        let summary = Summary::new(7, &words).unwrap();
        assert_eq!(
            Summary::decode(summary.encode(&mut [0; WIRE_CAPACITY])),
            Some(summary)
        );
        let mut frames = vec![];
        summary.frames(|frame| frames.push(frame.to_vec()));
        for bytes in frames.iter().rev().skip(1).chain(frames.iter().rev()) {
            assert!(bytes.len() <= MAX_PACKET_LEN);
            assert!(Summary::decode(&bytes[..bytes.len() - 1]).is_none());
            assert!(replica.receive(roster[1], Summary::decode(bytes).unwrap()));
        }
        assert_eq!(replica.summary(), summary);
    }
}
