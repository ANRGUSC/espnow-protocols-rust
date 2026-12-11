// Each of the three replay adapters uses a different subset of these helpers.
#![allow(dead_code)]

use beacon_etx::{
    collection::{Base, Item, Ledger, Output, SINK},
    Input, DEFAULT_TTL_MS, MAX_PEERS,
};
use cohort_test::{json, Value};
use protocol_api::NodeId;

pub fn node(id: &Value) -> NodeId {
    NodeId::letter(id.as_str().expect("node identifier").as_bytes()[0])
}

pub fn id_text(id: NodeId) -> String {
    char::from(id.byte()).to_string()
}

pub fn setting(config: &Value, key: &str, fallback: u64) -> u64 {
    config[key].as_u64().unwrap_or(fallback)
}

pub fn now(event: &Value) -> u64 {
    event["at"].as_u64().unwrap()
}

pub fn frame(event: &Value) -> Vec<u8> {
    event["frame"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|byte| byte.as_u64().unwrap().try_into().unwrap())
        .collect()
}

pub fn input<'a>(event: &Value, frame: &'a [u8]) -> Input<'a> {
    match event["kind"].as_str().unwrap() {
        "probe" => Input::Probe,
        "receive" => Input::Receive {
            from: node(&event["from"]),
            bytes: frame,
        },
        "advertise" => Input::Advertise,
        "service" => Input::Service,
        "inject" => Input::Inject(event["value"].as_u64().unwrap().try_into().unwrap()),
        "tick" => Input::Tick,
        kind => panic!("unknown fixture input {kind}"),
    }
}

pub fn base(config: &Value) -> Base {
    Base::new(
        node(&config["id"]),
        setting(config, "epoch", 1).try_into().unwrap(),
        setting(config, "ttl_ms", u64::from(DEFAULT_TTL_MS))
            .try_into()
            .unwrap(),
        setting(config, "capacity", u64::from(MAX_PEERS))
            .try_into()
            .unwrap(),
        config["sink"]
            .as_str()
            .map_or(SINK, |_| node(&config["sink"])),
        setting(config, "adv_ttl_ms", u64::from(DEFAULT_TTL_MS))
            .try_into()
            .unwrap(),
    )
    .unwrap()
}

pub fn identity(item: Item) -> Value {
    json!([id_text(item.origin), item.epoch, item.sequence])
}

pub fn outcome(output: Output<'_>) -> Value {
    match output {
        Output::Broadcast(frame) => json!({"kind":"broadcast","frame":frame.as_slice()}),
        Output::Send { to, frame } => {
            json!({"kind":"send","to":id_text(to),"frame":frame.as_slice()})
        }
        Output::Route { parent, cost } => {
            json!({"kind":"route","parent":parent.map(id_text),"cost":cost})
        }
        Output::Drop { item, reason } => {
            json!({"kind":"drop","item":identity(item),"reason":reason.name()})
        }
        Output::Deliver(item) => json!({"kind":"deliver","item":identity(item),"value":item.value}),
        Output::Decide(choice) => {
            let scores: Vec<_> = choice.scores.iter().flatten().map(|score| {
                json!({"peer":id_text(score.peer),"backlog":score.backlog,"etx":score.etx,"score":score.value})
            }).collect();
            json!({"kind":"choice","peer":choice.peer.map(id_text),"backlog":choice.backlog,"scores":scores})
        }
    }
}

pub fn add_ledger(observed: &mut Value, ledger: &Ledger) {
    observed["injected"] = json!(ledger.injected);
    observed["sent"] = json!(ledger.sent);
    observed["delivered"] = json!(ledger.delivered);
    observed["dropped"] = json!(ledger.dropped);
    observed["duplicates"] = json!(ledger.duplicates);
}
