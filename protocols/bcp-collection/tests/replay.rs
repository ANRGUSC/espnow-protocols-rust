use bcp_collection::{
    selection::{link_score, maximum_positive},
    Demo, MAX_QUEUE,
};
use cohort_test::{check, json};
use protocol_api::{Action, Event, NodeId, Protocol};

#[path = "../../beacon-etx/tests/common/mod.rs"]
mod common;

#[test]
fn replays_diamond_and_queue_cases() {
    check(
        include_str!("../../../fixtures/cohort/bcp-collection.json"),
        |config| {
            Demo::new(
                common::base(config),
                common::setting(config, "queue_capacity", u64::from(MAX_QUEUE))
                    .try_into()
                    .unwrap(),
                common::setting(config, "penalty", 1).try_into().unwrap(),
                common::setting(config, "rate", 1).try_into().unwrap(),
            )
            .unwrap()
        },
        |state, event| {
            let frame = common::frame(event);
            let mut actions = Vec::new();
            state.step(
                common::now(event),
                common::input(event, &frame),
                &mut |output| actions.push(common::outcome(output)),
            );
            json!(actions)
        },
        |state| {
            let mut result =
                json!({"queued":state.queued().map(common::identity).collect::<Vec<_>>()});
            common::add_ledger(&mut result, &state.base.ledger);
            result
        },
    );
}

#[test]
fn score_uses_signed_64_bits_and_selection_prefers_lowest_equal_origin() {
    assert_eq!(link_score(0, 16, 255, 40_000, 255), -2_601_408_000);
    let mut scores = [None; 256];
    scores[1] = Some(1);
    scores[2] = Some(1);
    assert_eq!(maximum_positive(&scores), Some(1));
    scores[1] = Some(0);
    scores[2] = Some(0);
    assert_eq!(maximum_positive(&scores), None);
}

#[test]
fn runtime_local_injection_enters_the_fifo() {
    let mut node = Demo::for_demo(NodeId::letter(b'B'));
    node.on_timed_event(100, Event::Local(&[1, 2]), &mut |action| {
        assert!(!matches!(
            action,
            Action::Broadcast(_) | Action::Unicast { .. }
        ));
    });
    let item = node.queued().next().unwrap();
    assert_eq!((item.sequence, item.value), (0, 513));
}
