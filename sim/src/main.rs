use espnow_sim::{Link, Simulator, Trace};
use protocol_api::{NodeId, NodeSet, Protocol};
use std::process::ExitCode;

fn demo<P: Protocol>(nodes: &[NodeId], make: impl Fn(NodeId, NodeSet) -> P) {
    let mut sim = Simulator::new(1);
    for (position, &node) in nodes.iter().enumerate() {
        let neighbors = nodes
            .iter()
            .enumerate()
            .filter_map(|(i, &id)| (position.abs_diff(i) == 1).then_some(id))
            .collect();
        sim.add_node(node, make(node, neighbors));
    }
    let link = Some(Link {
        delay_ms: 10,
        ..Link::default()
    });
    for pair in nodes.windows(2) {
        sim.set_link(pair[0], pair[1], link);
        sim.set_link(pair[1], pair[0], link);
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
        _ => {
            eprintln!("Choose hello, flooding, echo, aodv, consensus, leader-election, or two-phase-commit.");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
