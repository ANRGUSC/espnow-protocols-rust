use beacon_etx::{
    window::{acknowledged_cost, directional_cost},
    Demo, Estimator, DEFAULT_TTL_MS, MAX_PEERS, PULSE,
};
use cohort_test::{check, json};
use protocol_api::{Action, Event, NodeId, Protocol};

mod common;

#[test]
fn replays_directional_probe_cases() {
    check(
        include_str!("../../../fixtures/cohort/beacon-etx.json"),
        |config| {
            Estimator::new(
                common::node(&config["id"]),
                common::setting(config, "epoch", 1).try_into().unwrap(),
                common::setting(config, "ttl_ms", u64::from(DEFAULT_TTL_MS))
                    .try_into()
                    .unwrap(),
                common::setting(config, "capacity", u64::from(MAX_PEERS))
                    .try_into()
                    .unwrap(),
            )
            .unwrap()
        },
        |state, event| {
            let frame = common::frame(event);
            match state.step(common::now(event), common::input(event, &frame)) {
                Some(frame) => json!([{"kind":"broadcast","frame":frame.as_slice()}]),
                None => json!([]),
            }
        },
        |state| {
            let mut peers = json!({});
            for index in 0..NodeId::COUNT {
                let node = beacon_etx::node_at(index);
                if let Some(sample) = state.sample(node) {
                    peers[common::id_text(node)] = json!({
                        "epoch":sample.epoch, "end":sample.end,
                        "incoming":sample.incoming,"outgoing":sample.outgoing,
                        "incoming_cost":directional_cost(sample.incoming.0,sample.incoming.1),
                        "outgoing_cost":sample.outgoing.and_then(|(r,s)| directional_cost(r,s)),
                        "ack_cost":sample.link_cost(),
                    });
                }
            }
            json!({"sequence":state.sequence.map_or(-1,i32::from),"peers":peers})
        },
    );
}

#[test]
fn timer_allocates_sequences_and_real_time_ages_a_silent_neighbor() {
    let mut node = Demo::for_demo(NodeId::A);
    let mut planned = Vec::new();
    node.on_timed_event(0, Event::Start, &mut |action| {
        if let Action::SetTimer { id, after_ms } = action {
            planned.push((id, after_ms));
        }
    });
    assert_eq!(planned, [(PULSE, 100)]);
    node.on_timed_event(100, Event::Timer(PULSE), &mut |action| {
        if let Action::Broadcast(raw) = action {
            assert_eq!(raw, [225, b'A', 1, 0, 0, 0, 0]);
        }
    });
    let other = NodeId::letter(b'B');
    node.on_timed_event(
        200,
        Event::Receive {
            from: other,
            bytes: &[225, b'B', 1, 0, 0, 0, 0],
        },
        &mut |_| {},
    );
    assert!(node.0.sample(other).is_some());
    node.on_timed_event(25_200, Event::Timer(PULSE), &mut |_| {});
    assert!(node.0.sample(other).is_none());
    assert_eq!(node.0.sequence, Some(1));
    assert_eq!(acknowledged_cost(1, 20, 1, 20), Some(40_000));
    assert_eq!(acknowledged_cost(0, 20, 1, 20), None);
}
