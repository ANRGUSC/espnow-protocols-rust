use cohort_test::{check, json, Value};
use protocol_api::NodeId;
use stabilizing_ring::Demo;

fn number(data: &Value, field: &str) -> u16 {
    data[field].as_u64().unwrap() as u16
}
fn node(data: &Value, field: &str) -> NodeId {
    NodeId::letter(data[field].as_str().unwrap().as_bytes()[0])
}

#[test]
fn pinned_ring_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/stabilizing-ring.json"),
        |config| {
            Demo::new(
                node(config, "predecessor"),
                config["bottom"].as_bool().unwrap(),
                number(config, "size"),
                number(config, "modulus"),
                number(config, "value"),
                config["mode"] == "cached",
            )
            .unwrap()
        },
        |state, event| {
            match event["kind"].as_str().unwrap() {
        "advertise" => state.advertise().map_or(json!([]), |(sequence,value)| {
            json!([{"kind":"broadcast", "frame":{"type":"register", "sequence":sequence,"value":value}}])
        }),
        "receive" => {
            let frame = &event["frame"];
            if frame["type"] == "register" {
                state.receive(node(event,"from"), number(frame,"sequence"), number(frame,"value"));
            }
            json!([])
        }
        "activate" => state.activate(event["read"].as_u64().map(|x| x as u16)).map_or(json!([]), |(before,read,after)| {
            json!([{"kind":"move", "before":before,"read":read,"after":after}])
        }),
        _ => unreachable!(),
    }
        },
        |state| json!({"value":state.value,"moves":state.moves,"cached_value":state.cached_value}),
    );
}
