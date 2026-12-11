use espnow_sim::{Link, Simulator, Trace};
use protocol_api::{NodeId, NodeSet, Protocol};
use std::process::ExitCode;

fn demo<P: Protocol>(nodes: &[NodeId], make: impl Fn(NodeId, NodeSet) -> P) {
    let edges: Vec<_> = nodes.windows(2).map(|pair| (pair[0], pair[1])).collect();
    topology(nodes, &edges, make);
}

fn topology<P: Protocol>(
    nodes: &[NodeId],
    edges: &[(NodeId, NodeId)],
    make: impl Fn(NodeId, NodeSet) -> P,
) {
    let mut sim = Simulator::new(1);
    for &node in nodes {
        let neighbors = edges
            .iter()
            .filter_map(|&(left, right)| {
                if left == node {
                    Some(right)
                } else if right == node {
                    Some(left)
                } else {
                    None
                }
            })
            .collect();
        sim.add_node(node, make(node, neighbors));
    }
    let link = Some(Link {
        delay_ms: 10,
        ..Link::default()
    });
    for &(left, right) in edges {
        sim.set_link(left, right, link);
        sim.set_link(right, left, link);
    }
    sim.run_until(16_000);
    for entry in sim.trace() {
        match entry {
            Trace::Broadcast { at_ms, from, bytes } => {
                println!("{at_ms:>5} ms {from} broadcast {bytes:02x?}");
            }
            Trace::Unicast {
                at_ms,
                from,
                to,
                bytes,
            } => {
                println!("{at_ms:>5} ms {from} -> {to} {bytes:02x?}");
            }
            Trace::Report {
                at_ms,
                node,
                message,
            } => {
                println!("{at_ms:>5} ms {node} {message}");
            }
        }
    }
}

fn main() -> ExitCode {
    let line = b"ABCDE".map(NodeId::letter);
    let [a, b, c, d, _] = line;
    let mesh = [(a, b), (a, c), (b, d), (c, d), (b, c)];
    let triangle = [(a, b), (b, c), (c, a)];
    let collection_tree = [(a, b), (a, c), (b, d)];
    let protocol = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "flooding".to_owned());
    match protocol.as_str() {
        "hello" => demo(&line[..2], |id, _| hello::Hello(id)),
        "flooding" => demo(&line, |id, _| flooding::Flood::new(id)),
        "echo" => demo(&line, echo::Echo::new),
        "aodv" => demo(&line, |id, _| aodv::Aodv::new(id, line[4])),
        "consensus" => demo(&line, |id, _| {
            consensus::Consensus::new(id, id.index() % 2 == 0)
        }),
        "leader-election" => demo(&line, |id, _| {
            leader_election::Election::new(id, id.index() as u32)
        }),
        "two-phase-commit" => {
            let nodes = b"PCQR".map(NodeId::letter);
            // 2PC needs direct links from the coordinator to every participant.
            let mut sim = Simulator::new(1);
            let coordinator = two_phase_commit::COORDINATOR;
            for id in nodes {
                sim.add_node(
                    id,
                    two_phase_commit::TwoPhaseCommit::new(id, id != nodes[3]),
                );
            }
            for id in two_phase_commit::PARTICIPANTS {
                sim.set_link(coordinator, id, Some(Link::default()));
                sim.set_link(id, coordinator, Some(Link::default()));
            }
            sim.run_until(16_000);
            for entry in sim.trace() {
                println!("{entry:?}");
            }
        }
        "coap-confirmable" => demo(&line[..2], |id, _| coap_confirmable::Demo::for_demo(id)),
        "trickle" => demo(&line, |id, _| trickle::Demo::for_demo(id)),
        "tag-aggregation" => topology(&line[..4], &collection_tree, |id, _| {
            tag_aggregation::Demo::for_demo(id)
        }),
        "g-counter" => demo(&line, |id, _| g_counter::Demo::for_demo(id)),
        "spray-and-wait" => topology(&line[..4], &mesh, |id, _| {
            spray_and_wait::Demo::for_demo(id)
        }),
        "paged-dissemination" => demo(&line[..2], |id, _| paged_dissemination::Demo::for_demo(id)),
        "ctp-collection" => topology(&line[..4], &mesh, |id, _| {
            ctp_collection::Demo::for_demo(id)
        }),
        "distributed-snapshot" => topology(&line[..3], &triangle, |id, _| {
            distributed_snapshot::Demo::for_demo(id)
        }),
        "stabilizing-ring" => topology(&line[..3], &triangle, |id, _| {
            stabilizing_ring::Demo::for_demo(id)
        }),
        "push-sum" => topology(&line[..3], &triangle, |id, _| push_sum::Demo::for_demo(id)),
        "ftsp-sync" => demo(&line, |id, _| ftsp_sync::Demo::for_demo(id)),
        "sixp-schedule" => demo(&line[..2], |id, _| sixp_schedule::Demo::for_demo(id)),
        "orw-forwarding" => topology(&line[..4], &mesh, |id, _| {
            orw_forwarding::Demo::for_demo(id)
        }),
        "beacon-etx" => topology(&line[..4], &mesh, |id, _| beacon_etx::Demo::for_demo(id)),
        "bcp-collection" => topology(&line[..4], &mesh, |id, _| {
            bcp_collection::Demo::for_demo(id)
        }),
        _ => {
            eprintln!(
                "Unknown protocol {protocol}. See the repository README for the simulator IDs."
            );
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
