# G-counter anti-entropy verification targets

Targets were selected with identify-protocol-theorems against Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659` and the pinned PyWiSim fixtures. The production kernel is extracted for the ESP32-C3's riscv32imc-unknown-none-elf target. Independent intent comes from [Shapiro et al., RR-7506 §3.1.2](https://www.lip6.fr/Marc.Shapiro/papers/2011/Comprehensive-CRDTs-RR7506-2011-01.pdf#page=16). A fixed roster allocates a monotone component to each stable replica identity.

Counter::receive validates sender, group, vector length and the replica's local component. It calls merge_word per component. The wrapper uses periodic timer generations, the compact C-compatible wire codec and a u64 aggregate query.

| Rank | Observer and quantified claim | Positive witness and challenge | Strategy and status |
| --- | --- | --- | --- |
| 1. Exact component merge | For all u32 current and offered components, the extracted merge returns their maximum, including equal inputs and stale values. | Deliver a higher component then replay an older one. Reversing the ordering suppresses the initial merge and breaks conformance. | Split the machine scalar order in rust_merge_word_correct and prove the selected word's natural value. |
| 2. Replica convergence after final coverage | For any finite population and each fixed component, replicas whose seeds and authentic inputs are bounded by the final value and include that value converge to it after finite Rust-linked replays. | Partition A and B, increment independently, heal and replay a stale summary. With total isolation the direct model gives different finals. | Induct over component merges, show both bounds, and quantify nodes in rust_replicas_agree_after_final_delivery. Summing component agreements yields equal modeled queries. |
| 3. Overflow and persistence across reboot | An out-of-range increment is refused. After durable restore of a replica component, the next increment must preserve all earlier increments. | Increment the largest component, then try a reboot without restoring the component. | Open full byte/overflow/reboot refinement target. The golden wire test and overflow fixture are host evidence only. Persistence requires runtime storage and restart assumptions. |

The theorem requires a final value for each component and actual coverage at each replica. It does not guarantee link service, durable restore, or correct behavior if two current nodes use the same identity.

The audited declarations are in [Check.lean](Check.lean). Source and observed CI results are distinct. Run the pinned extraction with `bash scripts/verify-protocol g-counter` and replay the host conformance fixture with `cargo test --locked -p g-counter`. The mutation in [mutation.json](mutation.json) must fail the pinned fixture and the named local theorem after fresh extraction.
