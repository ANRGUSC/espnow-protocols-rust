# Flood-and-majority verification

The baseline is `3518280`, with the `consensus` simulator demo and `-D PROTOCOL=consensus` on ESP32-C3. Each node seeds its own binary vote. A first vote from a valid origin is stored and forwarded. At its decision timer, each node reports whether a strict majority of the votes it has stored are YES, with a tie deciding false. The [existing complete-delivery regression](../../sim/tests/protocols.rs) exercises common input sets. The radio dispatcher can drop delivery or timer service, and the example has no mechanism to recover missing votes or coordinate a common decision snapshot.

| Priority | Claim | Challenge |
| --- | --- | --- |
| 1. Local vote and arithmetic correctness | The decoder accepts precisely a three-byte tag-1 frame with uppercase origin and a binary vote. An already-recorded origin never supplies another vote. The extracted strict-majority test is equivalent to doubling the YES count and comparing it to the total, including the false result on a tie. | The tie-accepting mutation must break the Rust regression and fresh Lean proof. |
| 2. Decision history | A node forwards any given origin at most once in a fresh run. The decision timer uses the votes already stored at that event. Later receives can be forwarded and can change the live tally, while a recorded decision persists. | Deliver an equal split before the timer and an extra YES after it. The final tally is YES while the stored decision is false. |
| 3. Conditional agreement | Two nodes that use the same authentic set of vote origins at their first deciding timers agree. Each origin has one fixed vote per run. | Two isolated nodes with opposite own votes can decide differently. Receives after the timer cannot establish agreement retroactively. |

The [transition file](../../protocols/consensus/src/transition.rs) is shared by firmware and the simulator. Lean checks the codec, vote gate, and majority arithmetic and uses those results in a receive-and-timer history. The [wrapper](../../protocols/consensus/src/lib.rs) owns the table, supplies its counts, and emits callbacks. The tests exercise those integration paths.

```sh
cargo run --locked -p espnow-sim -- consensus
cargo test --locked -p consensus
cargo test --locked -p espnow-sim --test majority_loss
bash scripts/verify-protocol consensus
```
