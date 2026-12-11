use cohort_test::{check, json};
use ctp_collection::Demo;
use protocol_api::{Action, Event, NodeId, Protocol};

#[path = "../../beacon-etx/tests/common/mod.rs"]
mod common;

#[test]
fn replays_gradient_repair_and_hysteresis_cases() {
    check(
        include_str!("../../../fixtures/cohort/ctp-collection.json"),
        |config| {
            Demo::new(
                common::base(config),
                common::setting(config, "hysteresis", 150)
                    .try_into()
                    .unwrap(),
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
            let mut result = json!({"parent":state.parent.map(common::id_text),"cost":state.cost});
            common::add_ledger(&mut result, &state.base.ledger);
            result
        },
    );
}

#[test]
fn runtime_local_injection_at_sink_reports_the_exact_value() {
    let mut sink = Demo::for_demo(NodeId::letter(b'D'));
    let mut reports = Vec::new();
    sink.on_timed_event(100, Event::Local(&[0xcd, 0xab]), &mut |action| {
        if let Action::Report(message) = action {
            reports.push(message.to_string());
        }
    });
    assert_eq!(reports, ["deliver D:0 value=43981"]);
}

#[test]
fn equal_rank_is_inconsistent_and_requires_repair() {
    assert!(!ctp_collection::routing::decreasing(100, 100));
    assert!(ctp_collection::routing::decreasing(101, 100));
    assert!(!ctp_collection::routing::decreasing(60_001, 100));
}
