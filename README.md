# espnow-protocols-rust

A Rust sibling to [ANRGUSC/espnow-protocols](https://github.com/ANRGUSC/espnow-protocols). The protocol libraries and shared API are `no_std` Rust. The ESP32-C3 firmware uses the C `wisim` adapter for ESP-NOW setup, packet I/O, callbacks, timers, and dispatch.

## Project layout

| Path | Role |
| --- | --- |
| `protocol-api/` | A small `no_std` Rust API for node IDs, events, and actions such as unicast, broadcast, and setting a timer. |
| `protocols/` | One reusable crate per protocol. Each node instance owns its state and handles incoming messages, timers, and local requests. |
| `sim/` | A deterministic host simulator with directed links and configurable loss, duplication, latency, and jitter. |
| `espnow/` | The Rust FFI adapter and the vendored C `wisim` component. |
| `examples/firmware/` | An ESP-IDF project that selects one Rust protocol and supplies its demo configuration. |
| `proofs/` | The [Lean and Aeneas verification roadmap](proofs/README.md). |

## Run the discrete-event simulator

The simulator is checked into this repository in [`sim/`](sim/). Install Rust 1.85 or later and run these commands from the repository root. The simulator requires no ESP-IDF tools or hardware.

```sh
cargo run --locked -p espnow-sim -- flooding
cargo run --locked -p espnow-sim -- echo
cargo run --locked -p espnow-sim -- aodv
cargo test --locked --workspace
```

Replace `flooding` with any demo name below. With no argument, the simulator runs flooding. The console trace shows simulated time, send requests, and protocol reports. Most demos run on a line topology. Hello uses two nodes, and two-phase commit uses a star centered on the coordinator. For scenarios with custom links, loss, duplication, or timing, see the [simulator regression tests](sim/tests/protocols.rs).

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

## Build and flash an ESP32-C3

1. Activate an ESP-IDF 5.x toolchain and install the Rust target with `rustup target add riscv32imc-unknown-none-elf`.
2. Enter your boards' Wi-Fi MAC addresses in [`espnow/wisim/node_table.c`](espnow/wisim/node_table.c). You can read the MAC from the firmware's startup log or use the [C repository's MAC reader](https://github.com/ANRGUSC/espnow-protocols/tree/main/tools/print_mac). The same firmware image runs on every board.
3. From the repository root, run the following commands. Set `PROTOCOL` to any name in the demo table. Flash each board with the same protocol and channel.

```sh
cd examples/firmware
idf.py set-target esp32c3
idf.py -D PROTOCOL=flooding build
idf.py -p PORT flash monitor
```

Configure `WISIM_CHANNEL` and `WISIM_RSSI_THRESHOLD` with `idf.py -D` as needed. Echo on hardware expects every configured peer with a nonzero MAC to be reachable. Its simulator example uses the line topology for both links and echo neighbors.

The C adapter comes from [`espnow-protocols` at `cb558a3`](https://github.com/ANRGUSC/espnow-protocols/tree/cb558a3190f372d9a8eddd7800009eebfd65d622/components/wisim), with startup ordering adjusted so the dispatcher queue exists before ESP-NOW receive callbacks are registered. The Rust flood adds a versioned packet format, and Echo adds a cross-edge rejection message. Run the same Rust build on all participating boards.

These are single-run teaching protocols. Vote collection can disagree under loss, Echo and 2PC can wait indefinitely for missing messages, and protocol state is volatile across reboots. The [verification roadmap](proofs/README.md) states the proposed guarantees and their assumptions.

## License

[PolyForm Noncommercial 1.0.0](LICENSE), matching the C repository.
