use consensus::Consensus;
use espnow_sim::Simulator;
use protocol_api::NodeId;

#[test]
fn flood_and_majority_can_disagree_under_total_loss() {
    let a = NodeId::A;
    let b = NodeId::letter(b'B');
    let mut sim = Simulator::new(1);
    sim.add_node(a, Consensus::new(a, false));
    sim.add_node(b, Consensus::new(b, true));
    sim.run_until(15_000);
    assert_eq!(sim.node(a).unwrap().decision(), Some(false));
    assert_eq!(sim.node(b).unwrap().decision(), Some(true));
}
