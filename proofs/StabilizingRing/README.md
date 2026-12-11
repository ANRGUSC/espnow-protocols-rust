# Dijkstra's self-stabilizing ring

Targets identified at Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659`. The central-daemon model uses a fixed logical ring, one distinguished bottom node, one enabled atomic transition per move, and (K) at least the number of nodes. The deployed demo caches received predecessor advertisements, which may age before activation. [Dijkstra, EWD 426, first solution](https://www.cs.utexas.edu/~EWD/transcriptions/EWD04xx/EWD426.html)

1. **Exact atomic register update.** For any Rust scalar inputs, `transition::next_register` matches `nextRegister`, including illegal domains, disabled moves, wraparound at the bottom, and a follower copying its predecessor. The move report is emitted after update by `Demo::activate`. A bottom inequality mutation breaches the multi-token and wrap trace. `rust_next_register_correct` formalizes the production decision. Firmware register reads are cached and may differ from the current predecessor.
2. **Closure and convergence for three-node K=3.** In the fixed three-node atomic projection, every legal tuple has an enabled move. Exactly one enabled privilege is legitimacy. An enabled move preserves legitimacy, and every sequence of two enabled moves ends legitimate. The direct Lean check enumerates all 27 register tuples. `rust_step_refines`, `rust_legitimate_closed`, and `rust_three_node_settles_after_two_moves` refer to the extracted register result via an exact atomic predecessor read. The fixture starts with two enabled nodes. Formalized, with CI evidence recorded by protocol job.
3. **General convergence and wireless refinement.** For any configured ring with (K \ge N), show eventual legitimacy under the paper's enabled-move model. A full proof needs the general propagation and fresh-color argument. Then establish adapter assumptions for a wireless read to implement an atomic step, or adopt a different stale-read model. A cached A=1 can delay B's otherwise enabled move after A advances to 2, even when stale sequence numbers are ignored. The delayed-read fixture exercises that boundary. Both general convergence and wireless refinement are proposed.

Scheduled timer callbacks can stutter. The convergence bound counts enabled atomic moves, with no real-time or ESP-NOW delivery deadline.

```sh
cargo test --locked -p stabilizing-ring
bash scripts/verify-protocol stabilizing-ring
```
