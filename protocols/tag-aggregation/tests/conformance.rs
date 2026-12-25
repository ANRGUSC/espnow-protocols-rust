use cohort_test::{check, json, Value};
use protocol_api::NodeId;
use tag_aggregation::{Aggregate, Collector, Completion, Incomplete, Status};

fn id(value: &str) -> Option<NodeId> {
    let [byte] = value.as_bytes() else {
        return None;
    };
    NodeId::from_byte(*byte)
}

fn init(config: &Value) -> Collector {
    let own = id(config["id"].as_str().unwrap()).unwrap();
    let parent = config["parent"].as_str().and_then(id);
    let children: Vec<_> = config["children"]
        .as_object()
        .into_iter()
        .flatten()
        .map(|(peer, count)| (id(peer).unwrap(), count.as_u64().unwrap() as u8))
        .collect();
    Collector::new(own, parent, &children).unwrap()
}

fn complete(action: Completion) -> Value {
    match action {
        Completion::Root(a) => json!({"kind":"result","epoch":a.epoch,"sum":a.sum,"count":a.count}),
        Completion::Send(peer, a) => json!({"kind":"send","to":peer.to_string(),
                   "frame":{"type":"aggregate","epoch":a.epoch,"sum":a.sum,"count":a.count}}),
    }
}

fn incomplete(value: Incomplete) -> Value {
    json!({"kind":"incomplete","epoch":value.epoch,
        "missing":value.missing.iter().map(|peer| peer.to_string()).collect::<Vec<_>>()})
}

fn decode(frame: &Value) -> Option<Aggregate> {
    if frame["type"] != "aggregate" || frame.as_object()?.len() != 4 {
        return None;
    }
    Some(Aggregate {
        epoch: u32::try_from(frame["epoch"].as_u64()?).ok()?,
        sum: i32::try_from(frame["sum"].as_i64()?).ok()?,
        count: u16::try_from(frame["count"].as_u64()?).ok()?,
    })
}

fn step(state: &mut Collector, event: &Value) -> Value {
    let mut actions = Vec::new();
    let epoch = event["epoch"]
        .as_u64()
        .and_then(|value| u32::try_from(value).ok());
    match event["kind"].as_str().unwrap() {
        "open" => {
            let sample = event["sample"]
                .as_i64()
                .and_then(|value| i16::try_from(value).ok());
            if let (Some(epoch), Some(sample)) = (epoch, sample) {
                let plan = state.open(epoch, sample);
                actions.extend(plan.expired.map(incomplete));
                actions.extend(plan.complete.map(complete));
            }
        }
        "close" => actions.extend(epoch.and_then(|epoch| state.close(epoch)).map(incomplete)),
        "receive" => {
            let from = event["from"].as_str().and_then(id);
            if let (Some(from), Some(frame)) = (from, decode(&event["frame"])) {
                actions.extend(state.receive(from, frame).map(complete));
            }
        }
        _ => {}
    }
    json!(actions)
}

fn observe(state: &Collector) -> Value {
    let status = match state.status() {
        Status::Idle => "idle",
        Status::Open => "open",
        Status::Complete => "complete",
        Status::Incomplete => "incomplete",
    };
    json!({"epoch":state.epoch(),"status":status,
          "result":state.result().map(|a| json!({"sum":a.sum,"count":a.count})),
          "missing":state.missing().iter().map(|node| node.to_string()).collect::<Vec<_>>()})
}

#[test]
fn pinned_pywi_sim_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/tag-aggregation.json"),
        init,
        step,
        observe,
    );
}

#[test]
fn wrapper_aggregates_branch_and_leaf_in_one_epoch() {
    use protocol_api::{Action, Event, Protocol};
    use tag_aggregation::Demo;

    let ids = (*b"ABCD").map(NodeId::letter);
    let mut nodes = ids.map(Demo::for_demo);
    let mut packets = Vec::new();
    for (from, node) in ids.into_iter().zip(&mut nodes) {
        node.on_event(Event::Start, &mut |action| {
            if let Action::Unicast { to, bytes } = action {
                packets.push((from, to, bytes.to_vec()));
            }
        });
    }
    let mut result = Vec::new();
    while let Some((from, to, packet)) = packets.pop() {
        nodes[to.index()].on_event(
            Event::Receive {
                from,
                bytes: &packet,
            },
            &mut |action| match action {
                Action::Unicast { to: child, bytes } => packets.push((to, child, bytes.to_vec())),
                Action::Report(report) => result.push(report.to_string()),
                _ => {}
            },
        );
    }
    assert_eq!(result, ["epoch 7 sum=10 count=4"]);
}
