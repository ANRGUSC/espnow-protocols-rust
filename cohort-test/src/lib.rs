//! Deterministic host-only conformance replay of hash-pinned protocol fixtures.

use std::collections::BTreeMap;

pub use serde_json::{json, Value};

pub fn check<S>(
    source: &str,
    init: impl Fn(&Value) -> S,
    step: impl Fn(&mut S, &Value) -> Value,
    observe: impl Fn(&S) -> Value,
) {
    let fixture: Value = serde_json::from_str(source).expect("valid fixture JSON");
    assert_eq!(fixture["version"], 1);
    let cases = fixture["cases"].as_array().expect("fixture cases");
    assert!(!cases.is_empty());
    for case in cases {
        let name = case["name"].as_str().expect("case name");
        let mut nodes: BTreeMap<_, _> = case["nodes"]
            .as_object()
            .expect("node configurations")
            .iter()
            .map(|(id, config)| {
                let mut config = config.clone();
                config["id"] = Value::String(id.clone());
                (id.as_str(), init(&config))
            })
            .collect();
        let mut previous_ms = 0;
        for (index, row) in case["events"]
            .as_array()
            .expect("events")
            .iter()
            .enumerate()
        {
            let this_ms = row["at"].as_u64().expect("nonnegative monotone time");
            assert!(
                this_ms >= previous_ms,
                "{name}: event {index} is out of order"
            );
            previous_ms = this_ms;
            let node = row["node"].as_str().expect("event node");
            let state = nodes.get_mut(node).expect("configured event node");
            let mut event = row.clone();
            let expected = event
                .as_object_mut()
                .expect("event object")
                .remove("expect")
                .expect("expected action list");
            assert_eq!(
                step(state, &event),
                expected,
                "{name}: event {index} {event}"
            );
        }
        for (id, expected) in case["final"].as_object().expect("case observations") {
            assert_eq!(
                observe(&nodes[id.as_str()]),
                *expected,
                "{name}: final state of {id}"
            );
        }
    }
}
