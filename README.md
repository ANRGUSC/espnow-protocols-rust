# espnow-protocols-rust

A Rust sibling to [ANRGUSC/espnow-protocols](https://github.com/ANRGUSC/espnow-protocols). The protocol libraries and shared API are `no_std` Rust. The ESP32-C3 firmware uses the C `wisim` adapter for ESP-NOW setup, packet I/O, callbacks, timers, and dispatch.

[Browse Protocol Rosetta](https://anrgusc.github.io/espnow-protocols-rust/) to step through all 22 demos and follow featured guarantees from their assumptions to the Rust implementation, Lean statement, and CI evidence. The [technical report](tech-report/espnow-verification.pdf) documents both cohorts, the verification method, and the measured results.

## Verify the Rust protocols with Lean

The [Lean proofs and verification guide](proofs/README.md) live under `proofs/`. Charon and Aeneas translate selected production Rust functions for the ESP32-C3 target. Lean checks their correspondence to independent specifications and proves properties over modeled protocol histories. Each proof states its delivery and state assumptions. The host tests exercise the simulator and runtime wrappers.

On Linux, install Elan and Rustup and put `charon` and `aeneas` from the [pinned Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.10-0a8562f) on your `PATH`. From the repository root, run the verifier with any catalog slug.

```sh
bash scripts/verify-protocol flooding
```

The script regenerates the selected protocol's Lean translation, builds its proofs with the pinned Lean toolchain, and checks the axioms used by its audited theorems. The [Lean CI workflow](.github/workflows/lean.yml) runs the affected proof targets on code changes. The table summarizes the original seven. The [verification matrix](docs/cohort/verification-matrix.json) links the 15 additions to exact theorem statements, source paths, and their proof jobs.

| Protocol ID | What Lean proves | Proofs and assumptions |
| --- | --- | --- |
| `flooding` | Stored versions track the maximum valid version processed. A network of N nodes requests at most N broadcasts per version while node state is retained. | [Theorem list](proofs/Flooding/Check.lean) · [Model and assumptions](proofs/README.md#versioned-flooding-global-theorems) |
| `echo` | Parent links are acyclic. Under authentic delivery, a root completion report certifies that all nodes in its configured component joined and completed. | [Echo proofs](proofs/Echo/) · [Scope](proofs/Echo/README.md) |
| `two-phase-commit` | Commit requires a YES from every participant. Under authentic delivery in a single transaction, all recorded decisions agree. | [Two-phase commit proofs](proofs/TwoPhaseCommit/) · [Scope](proofs/TwoPhaseCommit/README.md) |
| `hello` | The wire bytes and frame checks match the specification. Only A can request a broadcast, and on-time timer service gives the exact periodic schedule. | [Hello proofs](proofs/Hello/) · [Scope](proofs/Hello/README.md) |
| `leader-election` | Each node retains the highest-ranked candidate it has accepted. Nodes that receive the fixed, authentic global maximum agree on it. | [Leader election proofs](proofs/LeaderElection/) · [Scope](proofs/LeaderElection/README.md) |
| `consensus` | The first deciding timer uses the votes then present. Ties decide false. Nodes with matching authentic vote sets at their deciding timers agree. | [Flood-and-majority proofs](proofs/Consensus/) · [Scope](proofs/Consensus/README.md) |
| `aodv` | Route installation improves rank, hop increments are bounded, and next-hop routes are loop-free under authentic delivery with retained route tables. | [AODV proofs](proofs/Aodv/) · [Scope](proofs/Aodv/README.md) |

## Project layout

| Path | Role |
| --- | --- |
| `protocol-api/` | A small `no_std` Rust API for node IDs, events, and actions such as unicast, broadcast, and setting a timer. |
| `protocols/` | One reusable crate per protocol. Each node instance owns its state and handles incoming messages, timers, and local requests. |
| `sim/` | A deterministic host simulator with directed links and configurable loss, duplication, latency, and jitter. |
| `espnow/` | The Rust FFI adapter and the vendored C `wisim` component. |
| `examples/firmware/` | An ESP-IDF project that selects one Rust protocol and supplies its demo configuration. |
| `proofs/` | The [Lean and Aeneas verification roadmap](proofs/README.md). |

## Preview Protocol Rosetta locally

Run the static build and its link checker from the repository root with Python 3.10 or later. The build uses Git history to distinguish the displayed source revision from the proof and host-test receipts.

```sh
python scripts/build_protocol_site.py
python scripts/check_protocol_site.py target/rosetta-preview/espnow-protocols-rust
python -m http.server 8000 --directory target/rosetta-preview
```

Open the [local catalog](http://localhost:8000/espnow-protocols-rust/) or jump to the [flooding broadcast bound](http://localhost:8000/espnow-protocols-rust/protocols/flooding/#broadcast-bound).

## Run the discrete-event simulator

The simulator is checked into this repository in [`sim/`](sim/). Install Rust 1.85 or later and run these commands from the repository root. The simulator requires no ESP-IDF tools or hardware.

```sh
cargo run --locked -p espnow-sim -- flooding
cargo run --locked -p espnow-sim -- echo
cargo run --locked -p espnow-sim -- aodv
cargo test --locked --workspace
```

Replace `flooding` with any catalog slug. With no argument, the simulator runs flooding. The console trace shows simulated time, send requests, and protocol reports. Many demos run on a line topology. Hello uses two nodes, two-phase commit uses a star centered on the coordinator, and BCP uses a collection diamond. For scenarios with custom links, loss, duplication, or timing, see the [simulator regression tests](sim/tests/protocols.rs) and [cross-language fixtures](fixtures/cohort/).

The [cross-language cohort](docs/cohort/conformance.md) adds `coap-confirmable`,
`trickle`, `tag-aggregation`, `g-counter`, `spray-and-wait`,
`paged-dissemination`, `ctp-collection`, `distributed-snapshot`,
`stabilizing-ring`, `push-sum`, `ftsp-sync`, `sixp-schedule`,
`orw-forwarding`, `beacon-etx`, and `bcp-collection`.

| Protocol | Demo |
| --- | --- |
| `hello` | A broadcasts `hi` every two seconds after its initial timer. |
| `flooding` | A publishes version 1. Each node forwards an update only when it advances its stored version. |
| `echo` | A initiates a spanning tree. Each node waits for a response from every neighbor it explored. |
| `aodv` | A discovers a route to E. Replies travel back along the reverse path. |
| `consensus` | Each node floods a binary vote and decides by the majority it knows at 15 seconds. |
| `leader-election` | Each node floods a priority and tracks the maximum, breaking ties by node ID. |
| `two-phase-commit` | C coordinates a single transaction with P, Q, and R. R votes NO in the demo. |

The simulator records one broadcast request per protocol action. Each such request can produce zero or more packet deliveries. The versioned flood has one version stream shared across publishers. A valid newer version replaces the stored value, and equal or older versions are ignored. The simulator and firmware use the same decoder and Rust transition.

### Up to 256 logical nodes in every Rust protocol

Create a node with `NodeId::new(byte)` for any byte from 0 through 255.
The byte is the wire identity, so `NodeId::new(65)` and `NodeId::A` are the
same node. Neither 0 nor 255 is reserved. Broadcast uses a separate action.
`NodeId::from_byte` now accepts every byte. Use `from_letter` to validate
an ASCII board label. Table indices preserve A = 0 through Z = 25. Use
`from_index` for the inverse and `NodeId::all()` for wire order.

```rust
use espnow_sim::{Link, Simulator};
use flooding::Flood;
use protocol_api::NodeId;

let mut sim = Simulator::new(7);
for id in NodeId::all() {
    sim.add_node(id, Flood::new(id));
}
for byte in 0..255 {
    sim.set_link(NodeId::new(byte), NodeId::new(byte + 1), Some(Link::default()));
}
// The demo publisher A (65) reaches the end of the line.
sim.run_until(1500);
assert_eq!(sim.node(NodeId::new(255)).unwrap().current().unwrap().0, 1);
```

The identity space is independent of protocol roles, topology and radio
capacity. The ESP-IDF example still uses the installed A–Z board table.
Existing examples keep their demo participants. For larger experiments:

- Use `two_phase_commit::GroupCommit` with an explicit coordinator and
  participant set. The Lean model covers the original C/P/Q/R transition.
- Use `Summary::frames` for G-counter transport. Up to 59 words fit in
  a single frame. Larger groups use independent max-merge pages with tag
  0xfc, little-endian group, count, starting index and up to 58 words.
  Contiguous `encode` is for storage. In both formats count zero means 256.
  The page transport is outside the Lean merge-word proof.
- TAG uses a 16-bit local total and encodes 256 as zero in the count byte.
  AODV allows 255 hops. Per-node resource bounds such as the snapshot
  demo's eight channels remain independent of network size.
- Run `cargo test -p espnow-sim --test full_domain --test flood_bytes`
  for all 22 demo startup runs and targeted full-network checks.

## Build and flash an ESP32-C3

1. Activate an ESP-IDF 5.x toolchain and install the Rust target with `rustup target add riscv32imc-unknown-none-elf`.
2. Enter your boards' Wi-Fi MAC addresses in [`espnow/wisim/node_table.c`](espnow/wisim/node_table.c). You can read the MAC from the firmware's startup log or use the [C repository's MAC reader](https://github.com/ANRGUSC/espnow-protocols/tree/main/tools/print_mac). The same firmware image runs on every board.
3. From the repository root, run the following commands. Set `PROTOCOL` to any catalog slug. Flash each board with the same protocol and channel.

```sh
cd examples/firmware
idf.py set-target esp32c3
idf.py -D PROTOCOL=flooding build
idf.py -p PORT flash monitor
```

Configure `WISIM_CHANNEL` and `WISIM_RSSI_THRESHOLD` with `idf.py -D` as needed. Echo on hardware expects every configured peer with a nonzero MAC to be reachable. Its simulator example uses the line topology for both links and echo neighbors.

The C adapter comes from [`espnow-protocols` at `cb558a3`](https://github.com/ANRGUSC/espnow-protocols/tree/cb558a3190f372d9a8eddd7800009eebfd65d622/components/wisim), with startup ordering adjusted so the dispatcher queue exists before ESP-NOW receive callbacks are registered. The Rust flood adds a versioned packet format, and Echo adds a cross-edge rejection message. Run the same Rust build on all participating boards.

These are single-run teaching protocols. Vote collection can disagree under loss, Echo and 2PC can wait indefinitely for missing messages, and protocol state is volatile across reboots. The [verification guide](proofs/README.md) documents the checked guarantees and their assumptions.

## License

[BSD 3-Clause License](LICENSE).

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.
