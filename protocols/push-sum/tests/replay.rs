use cohort_test::{check, json, Value};
use protocol_api::NodeId;
use push_sum::{Demo, Share};

fn number(data: &Value, field: &str) -> u32 {
    data[field].as_u64().unwrap() as u32
}
fn node(data: &Value) -> NodeId {
    NodeId::letter(data.as_str().unwrap().as_bytes()[0])
}

#[test]
fn pinned_push_sum_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/push-sum.json"),
        |config| {
            let peers: Vec<_> = config["peers"]
                .as_array()
                .unwrap()
                .iter()
                .map(node)
                .collect();
            Demo::new(
                node(&config["id"]),
                &peers,
                number(config, "sum"),
                number(config, "weight"),
            )
            .unwrap()
        },
        |state, event| {
            match event["kind"].as_str().unwrap() {
        "push" => state.push(node(&event["to"])).map_or(json!([]), |share| {
            json!([{"kind":"send", "to":event["to"], "frame":{"type":"share", "transfer":share.transfer,"sum":share.sum,"weight":share.weight}}])
        }),
        "receive" => {
            let frame = &event["frame"];
            let share = Share { transfer: number(frame,"transfer") as u8, sum: number(frame,"sum"), weight: number(frame,"weight") };
            if frame["type"] == "share" && state.receive(node(&event["from"]), share) {
                json!([{"kind":"accepted","from":event["from"],"transfer":share.transfer,"sum":share.sum,"weight":share.weight}])
            } else { json!([]) }
        }
        _ => unreachable!(),
    }
        },
        |state| json!({"sum":state.sum,"weight":state.weight,"sent":state.sent}),
    );
}
