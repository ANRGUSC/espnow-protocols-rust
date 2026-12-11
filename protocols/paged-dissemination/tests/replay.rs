use cohort_test::{check, json, Value};
use paged_dissemination::{Demo, Frame, Manifest, Output};
use protocol_api::NodeId;

fn node(data: &Value) -> NodeId {
    NodeId::letter(data.as_str().unwrap().as_bytes()[0])
}
fn number(data: &Value, field: &str) -> u16 {
    data[field].as_u64().unwrap() as u16
}

fn frame(data: &Value) -> Frame {
    let version = number(data, "version");
    match data["type"].as_str().unwrap() {
        "manifest" => {
            let lengths: Vec<_> = data["lengths"]
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x.as_u64().unwrap() as u8)
                .collect();
            let checksums: Vec<_> = data["checksums"]
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x.as_u64().unwrap() as u16)
                .collect();
            Frame::Manifest(Manifest::new(version, &lengths, &checksums).unwrap())
        }
        "request" => Frame::Request {
            version,
            page: number(data, "page") as u8,
            missing: number(data, "missing") as u8,
        },
        "chunk" => Frame::Chunk {
            version,
            page: number(data, "page") as u8,
            index: number(data, "index") as u8,
            byte: number(data, "byte") as u8,
        },
        _ => unreachable!(),
    }
}

fn wire(frame: Frame) -> Value {
    match frame {
        Frame::Manifest(m) => {
            json!({"type":"manifest","version":m.version,"lengths":m.lengths(),"checksums":m.checksums()})
        }
        Frame::Request {
            version,
            page,
            missing,
        } => json!({"type":"request","version":version,"page":page,"missing":missing}),
        Frame::Chunk {
            version,
            page,
            index,
            byte,
        } => json!({"type":"chunk","version":version,"page":page,"index":index,"byte":byte}),
    }
}

fn output(action: Output) -> Value {
    match action {
        Output::Broadcast(frame) => json!({"kind":"broadcast","frame":wire(frame)}),
        Output::Send(to, frame) => json!({"kind":"send","to":to.to_string(),"frame":wire(frame)}),
        Output::Page {
            version,
            page,
            valid,
        } => {
            json!({"kind": if valid { "page-validated" } else { "page-rejected" }, "version":version,"page":page})
        }
        Output::Staged { version, pages } => {
            json!({"kind":"staged","version":version,"pages":pages})
        }
    }
}

#[test]
fn pinned_object_transfer_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/paged-dissemination.json"),
        |config| {
            let publisher = node(&config["publisher"]);
            if node(&config["id"]) != publisher {
                return Demo::new(publisher);
            }
            let pages: Vec<Vec<u8>> = config["pages"]
                .as_array()
                .unwrap()
                .iter()
                .map(|page| {
                    page.as_array()
                        .unwrap()
                        .iter()
                        .map(|byte| byte.as_u64().unwrap() as u8)
                        .collect()
                })
                .collect();
            let slices = pages.iter().map(Vec::as_slice).collect::<Vec<_>>();
            Demo::source(publisher, number(config, "version"), &slices).unwrap()
        },
        |state, event| {
            let actions = match event["kind"].as_str().unwrap() {
                "announce" => state.announce().into_iter().map(output).collect(),
                "timer" => state.request().into_iter().map(output).collect(),
                "receive" => state
                    .receive(node(&event["from"]), frame(&event["frame"]))
                    .into_iter()
                    .flatten()
                    .map(output)
                    .collect(),
                _ => unreachable!(),
            };
            Value::Array(actions)
        },
        |state| {
            let validated: Vec<_> = (0..4)
                .filter(|page| state.validated & (1 << page) != 0)
                .collect();
            json!({"version":state.version(),"validated":validated,"staged":state.staged()})
        },
    );
}
