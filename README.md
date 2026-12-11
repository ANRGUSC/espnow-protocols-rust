# espnow-protocols-rust

A Rust sibling to [ANRGUSC/espnow-protocols](https://github.com/ANRGUSC/espnow-protocols). The protocols and their shared API will be written in Rust. The first ESP32-C3 deployment will use the existing C `wisim` adapter for ESP-NOW setup, packet I/O, callbacks, timers, and dispatch through a small Rust FFI wrapper.

## Planned layout

| Path | Role |
| --- | --- |
| `protocol-api/` | A small `no_std` Rust API for node IDs, events, and actions such as unicast, broadcast, and setting a timer. |
| `protocols/` | One reusable `no_std` Rust crate per protocol. Each node instance owns its state and handles incoming messages, timers, and local requests. Versioned flooding is the first port. |
| `sim/` | A host simulator that runs multiple instances of the protocol with controlled topology, loss, duplication, and timing. |
| `espnow/` | The ESP32 adapter and Rust FFI wrapper for the C `wisim` component. |
| `examples/` | Thin firmware entry points that select a protocol, supply its configuration, and start the board adapter. |
| `proofs/` | Aeneas-generated Lean definitions, shared network semantics, and theorems over the extracted Rust protocols. |

For versioned flooding, the simulator and board adapter will deliver packet bytes through the same Rust decoder and protocol step. When the incoming version is newer, the protocol updates its node state and emits a broadcast request. The simulator delivers that request to simulated neighbors, and the board adapter submits it to `wisim`. The proof tracks the requests emitted by protocol steps across nodes.
