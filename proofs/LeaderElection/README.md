# Leader election verification

The baseline is `aebf5ca`, the leader election simulator and the ESP32-C3 build with `-D PROTOCOL=leader-election`. Each node starts with its own priority. Each accepts and rebroadcasts the first valid frame for an origin and keeps the greatest candidate under lexicographic order on `(priority, origin)`. The 10-second report observes the best candidate known locally at that time.

| Priority | Claim | Challenge |
| --- | --- | --- |
| 1. Input and local update | Only a three-byte tagged candidate with uppercase origin and priority 1 through 100 is accepted by the decoder. First-seen candidates are forwarded, and a new candidate replaces the best exactly when its priority is greater or its equal priority has a greater origin. | The Rust and Lean negative controls reverse the origin tie break. Invalid flags and an attempted conflicting duplicate exercise the other gates. |
| 2. Finite histories | After any prefix, the stored candidate is the lexicographic maximum of the initial candidate and all accepted frames. A node forwards a given origin at most once during the run. | A low candidate can arrive after a high one, and an origin can appear multiple times in different orders. |
| 3. Network agreement and loss | If a single fresh run has one fixed authentic candidate per origin, nodes that include the global maximum agree on it. Nodes with the same authentic candidate set also agree. | If the two candidates are isolated at report time, each node can report itself. Equal priorities alone do not cause a split when both candidates have been received. |

The [Rust wrapper](../../protocols/leader-election/src/lib.rs) owns the neighbor-independent seen set, timers, and callbacks. Extracted code covers the [packet and ranking decisions](../../protocols/leader-election/src/transition.rs). Lean interprets those decisions in a finite receive history. The C dispatcher can lose receives or report timers, and the example has no refresh or recovery policy.

```sh
cargo run --locked -p espnow-sim -- leader-election
cargo test --locked -p leader-election
bash scripts/verify-protocol leader-election
```
