use cohort_test::{check, json, Value};
use ftsp_sync::{Beacon, Demo};
use protocol_api::NodeId;

fn integer(data: &Value, field: &str) -> i64 {
    data[field].as_i64().unwrap()
}
fn node(data: &Value) -> NodeId {
    NodeId::letter(data.as_str().unwrap().as_bytes()[0])
}

#[test]
fn pinned_clock_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/ftsp-sync.json"),
        |config| {
            let peers: Vec<_> = config["peers"]
                .as_array()
                .into_iter()
                .flatten()
                .map(node)
                .collect();
            Demo::new(
                node(&config["id"]),
                node(&config["root"]),
                &peers,
                config["offset"].as_i64().unwrap_or(0),
                config["ppm"].as_i64().unwrap_or(0),
                config["holdover"].as_i64().unwrap_or(2000),
            )
            .unwrap()
        },
        |state, event| {
            let local = event["local_tick"]
                .as_i64()
                .unwrap_or_else(|| state.local_at(integer(event, "at") as u64));
            match event["kind"].as_str().unwrap() {
            "beacon" => state.beacon(local).map_or(json!([]), |beacon| json!([{"kind":"broadcast", "frame":{
                "type":"sync", "root":beacon.root.to_string(), "sequence":beacon.sequence, "root_tick":beacon.root_tick}}])),
            "query" => json!([{"kind":"clock", "local_tick":local, "root_tick":state.estimate(local)}]),
            "receive" => {
                let frame = &event["frame"];
                let beacon = Beacon { root:node(&frame["root"]), sequence:integer(frame,"sequence") as u16, root_tick:integer(frame,"root_tick") };
                state.receive(node(&event["from"]), beacon, local, event["delay"].as_i64().unwrap_or(0))
                    .map_or(json!([]), |(local_tick,root_tick)| json!([{"kind":"sample", "sequence":beacon.sequence,"local_tick":local_tick,"root_tick":root_tick}]))
            }
            _ => unreachable!(),
        }
        },
        |state| json!({"sequence":state.sequence,"relayed":state.relayed,"samples":state.samples()}),
    );
}
