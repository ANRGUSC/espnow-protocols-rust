use cohort_test::{check, json, Value};
use distributed_snapshot::{Demo, Frame, Output, Status};
use protocol_api::NodeId;

fn node(data: &Value) -> NodeId {
    NodeId::letter(data.as_str().unwrap().as_bytes()[0])
}
fn number(data: &Value, field: &str) -> u16 {
    data[field].as_u64().unwrap() as u16
}

fn local(demo: &Demo) -> Value {
    demo.local.map_or(
        Value::Null,
        |(sent, received)| json!({"sent":sent,"received":received}),
    )
}

fn channels(demo: &Demo) -> Value {
    Value::Object(
        demo.channels()
            .map(|(peer, messages, _)| (peer.to_string(), json!(messages)))
            .collect(),
    )
}

fn output(demo: &Demo, action: Output) -> Value {
    match action {
        Output::Send(to, frame) => {
            let frame = match frame {
                Frame::Data { sequence, value } => {
                    json!({"type":"data","sequence":sequence,"value":value})
                }
                Frame::Marker { sequence, snapshot } => {
                    json!({"type":"marker","sequence":sequence,"snapshot":snapshot})
                }
            };
            json!({"kind":"send","to":to.to_string(),"frame":frame})
        }
        Output::Snapshot => {
            json!({"kind":"snapshot","snapshot":demo.snapshot,"local":local(demo),"channels":channels(demo)})
        }
        Output::Error(reason) => {
            json!({"kind":"snapshot-error","snapshot":demo.snapshot,"reason":reason})
        }
    }
}

#[test]
fn pinned_snapshot_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/distributed-snapshot.json"),
        |config| {
            let peers = |field: &str| {
                config[field]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(node)
                    .collect::<Vec<_>>()
            };
            Demo::new(
                node(&config["id"]),
                &peers("incoming"),
                &peers("outgoing"),
                number(config, "snapshot"),
                config["fifo"].as_bool().unwrap_or(true),
            )
            .unwrap()
        },
        |state, event| {
            let outputs = match event["kind"].as_str().unwrap() {
                "start" => state.start(),
                "send-data" => {
                    return Value::Array(
                        state
                            .send_data(node(&event["to"]), number(event, "value"))
                            .map(|x| output(state, x))
                            .into_iter()
                            .collect(),
                    )
                }
                "receive" => {
                    let frame = &event["frame"];
                    let sequence = number(frame, "sequence");
                    let frame = match frame["type"].as_str().unwrap() {
                        "data" => Frame::Data {
                            sequence,
                            value: number(frame, "value"),
                        },
                        "marker" => Frame::Marker {
                            sequence,
                            snapshot: number(frame, "snapshot"),
                        },
                        _ => unreachable!(),
                    };
                    state.receive(node(&event["from"]), frame)
                }
                _ => unreachable!(),
            };
            Value::Array(
                outputs
                    .into_iter()
                    .flatten()
                    .map(|x| output(state, x))
                    .collect(),
            )
        },
        |state| {
            let status = match state.status {
                Status::Idle => "idle",
                Status::Recording => "recording",
                Status::Complete => "complete",
                Status::Failed => "failed",
            };
            let mut closed: Vec<_> = state
                .channels()
                .filter(|(_, _, closed)| *closed)
                .map(|(peer, _, _)| peer.to_string())
                .collect();
            closed.sort_unstable();
            json!({"status":status,"local":local(state),"channels":channels(state),"closed":closed,"sent":state.sent,"received":state.received})
        },
    );
}
