# Echo verification

The targets below were selected against baseline `5353d8e`, the Rust `echo` simulator demo and ESP32-C3 firmware with `-D PROTOCOL=echo`. Node A is the initiator. A run starts from fresh node state, uses one fixed neighbor configuration, and lasts until reboot. Echo packets carry no run identifier.

In the [production handler](../../protocols/echo/src/lib.rs), A's start timer causes it to send EXPLORE to its configured neighbors. A non-root node joins on the first EXPLORE from a configured neighbor and forwards EXPLORE to its other neighbors. Only an ECHO or REJECT from an awaited neighbor with the matching sender byte can discharge that wait. Only an ECHO records a child. Once its waits are empty, a non-root sends ECHO to its parent and A emits `echo complete`. The [existing triangle regression](../../sim/tests/protocols.rs) specifies how duplicate and crossed explorations should behave. The tree recorded by the children sets and the meaning of A's report are the observable results.

The [ESP-NOW C adapter](../../espnow/wisim/wisim.c) can drop receive and timer events when its dispatcher queue has no capacity. Echo has no retry or recovery path. The simulator can exercise the corresponding event schedules with directed loss, duplication, and delay.

## Ranked proof targets

| Priority | Claim and proof strategy | Check |
| --- | --- | --- |
| 1. Single-node receive and completion | For every representable byte slice and each input to the production receive decision, the generated Lean function returns the exact specified decision. A well-formed two-byte frame is necessary, and replies must match a configured, outstanding sender. The start and finish gates and emitted frame layouts are checked separately. The trace model proves immutable parent after joining, single consumption per neighbor, and at most one terminal action, either ECHO or the root report. | A line with a delayed child duplicates the parent's EXPLORE. The relay stays silent and incomplete until its child replies. CI changes the parent-duplicate branch to send REJECT and checks that the simulator regression and the freshly extracted proof detect the change. |
| 2. Tree and root completion soundness | For every finite prefix satisfying `Network.Run.Valid`, in a fixed symmetric configured graph, every joined node reaches A along its parent chain. The chain cannot cycle because its join times strictly decrease. A recorded child selected that parent and completed. If A completes, every node in its configured component has joined and completed. | The model relies on authentic earlier sends with matching bytes and on the local wait and completion obligations in `Run.Valid`. Sender spoofing and packets from earlier runs can violate those premises. The simulator exercises crossed edges with duplicate traffic on a triangle. |
| 3. Conditional coverage and completion | If A started and the finite prefix closes the required explores, cross-edge rejects, and echoes from completed children, the entire configured component joins and completes. The proof walks configured links for coverage and uses reverse join order for completion. | Lean checks the two-node case with and without the leaf ECHO delivered. The simulator reproduces the lost-reply case with duplicated EXPLORE. Connectivity alone cannot guarantee completion under loss. |

## Run the checks

```sh
cargo run --locked -p espnow-sim -- echo
cargo test --locked -p espnow-sim echo_
bash scripts/verify-protocol echo
```

Install the pinned Aeneas and Rust tools as described in the [verification roadmap](../README.md). The verification script extracts `protocols/echo/src/core.rs` for `riscv32imc-unknown-none-elf`, rejects incomplete generated Lean, and checks the `Echo` library and its theorem axioms. The GitHub Actions check also runs the mutation described above.

## Implementation boundary

`Spec.lean` defines the independent byte and transition specification. `Local.lean` connects it to the extracted Rust decisions. `Trace.lean` proves local state and action invariants over a sequence of events. `RustTrace.lean` supplies an executable replay whose decisions come from the extracted Rust and whose state and action updates use the Lean specification.

The Rust event wrapper still implements neighbor set updates and callback emission. Those are exercised by the simulator tests. `Network.lean` proves the global claims from a causal run summary. Establishing `Run.Valid` for every concrete Rust network trace is a separate proof obligation. ESP-IDF callbacks, delivery fairness, and reboot recovery also remain outside the checked boundary.
