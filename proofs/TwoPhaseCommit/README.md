# Two-phase commit verification

The review started from `df7ce08` and covers the `two-phase-commit` simulator demo and the Rust protocol selected by `-D PROTOCOL=two-phase-commit` on the ESP32-C3. One fresh execution uses coordinator C and participants P, Q, and R. The [production wrapper](../../protocols/two-phase-commit/src/lib.rs) schedules C's start timer. Its transition requests PREPARE, collects one vote from each participant, and sends the outcome. A participant records that it handled PREPARE, sends its configured vote, and accepts a decision from C under the local guard. A report is what an application can observe.

The [existing simulator tests](../../sim/tests/protocols.rs) establish intended behavior for unanimous YES, a NO, duplicated messages, and extraneous senders. In an alternate path, a lost PREPARE or VOTE can leave C waiting. In the [radio adapter](../../espnow/wisim/wisim.c), a receive or timer event can be dropped on a full queue. Each Rust instance keeps volatile state, messages carry no transaction identifier, and this example has no timeout, log recovery, or retransmission policy.

| Priority | Target and assumptions | Challenge |
| --- | --- | --- |
| 1. Single-node validity | For every byte slice and local state, the extracted transition returns the specified next state and plan. A vote occupies at most one slot from P, Q, or R and the first accepted vote keeps that slot. C decides only after all three votes and chooses COMMIT exactly when each is YES. A participant requires C's sender identity, its own prior PREPARE, and willingness before accepting COMMIT. A latched decision persists. | Deliver extra senders, conflicting duplicates, malformed input, and one NO. Removing R from the conjunction must break both the proof and the dissenting-vote regression. |
| 2. Agreement and commit authorization | In any finite authentic history of this single fresh execution, nodes with outcomes agree with C, and COMMIT entails a matching YES from every configured participant. Delivery may reorder, duplicate, delay, or lose a send, and a received packet must correspond to an earlier send in this execution. | The simulator uses duplicated delivery in both the commit and abort cases. Replaying a prior transaction's decision or forging C's identity violates the assumptions. |
| 3. Conditional progress and blocking | Under delivery of the start timer and the requested PREPARE, VOTE, and DECISION messages, the run can complete. A lost vote can leave all four instances undecided. A lost decision can leave C decided and a participant waiting. | Exercise the actual simulator with a dropped R-to-C vote. Separate decision consistency from the guarantee that every participant learns the outcome. |

The [extraction entry point](extract.rs) uses the production transition file. The Lean model describes state and plans and interprets send requests. Firmware callback invocation, dispatcher behavior, durability, and protection against replay require separate contracts.

```sh
cargo run --locked -p espnow-sim -- two-phase-commit
cargo test --locked -p espnow-sim two_phase_commit
bash scripts/verify-protocol two-phase-commit
```
