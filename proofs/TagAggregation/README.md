# TAG-style aggregation verification targets

Targets were selected with identify-protocol-theorems against Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659` and the pinned PyWiSim fixtures. The production kernel is extracted for the ESP32-C3's riscv32imc-unknown-none-elf target. Independent intent comes from [Madden et al., OSDI 2002 §4.1](https://www.usenix.org/legacy/publications/library/proceedings/osdi02/tech/full_papers/madden/madden_html/paperhtml.html). This profile supplies a fixed collection tree and externally opened epochs.

Collector::receive supplies the open, current-epoch, awaited-child and report-shape flags to admits_child before accumulating. Collector::open starts an epoch; close records incomplete on the missing-child path. The root publishes after draining its outstanding set.

| Rank | Observer and quantified claim | Positive witness and challenge | Strategy and status |
| --- | --- | --- | --- |
| 1. Exact report admission | For all four Boolean inputs, the extracted child gate admits exactly an open current-epoch report with a matching pending child and admissible numeric shape. | Suppress a duplicate B report and reject a stale C report. Removing the pending check duplicates a child's contribution. | Exhaust the gate truth table in rust_admits_child_correct. Source of the flags remains the production wrapper boundary. |
| 2. Complete result equals exact expected totals | For one fresh epoch with truthful subtree reports from distinct configured children, completion after a finite replay entails the own sample plus every expected subtree sum and count exactly once. | A four-node tree aggregates to (10,4) in the fixture. A missing child means no complete report; a stale report cannot drain that slot. | Conserve collected aggregate plus missing child totals across replay. rust_complete_epoch_exact uses the extracted admission rule, and assumes faithful flags and truthful subtree values. |
| 3. Conditional epoch completion | For each fresh fixed-tree epoch, if every configured subtree runs and its one valid report reaches an open parent before close, the root eventually obtains a complete result. | Delay a leaf report beyond its parent's close to defeat unconditional completion. | Open full-tree progress target. Compose eligibility, bounded accumulators and timer/radio service in reverse tree order. |

The proof does not establish clock synchronization, byte-decoder correctness or numeric integration in the event wrapper. Disjoint, truthful subtree reports are an explicit network assumption.

The audited declarations are in [Check.lean](Check.lean). Source and observed CI results are distinct. Run the pinned extraction with `bash scripts/verify-protocol tag-aggregation` and replay the host conformance fixture with `cargo test --locked -p tag-aggregation`. The mutation in [mutation.json](mutation.json) must fail the pinned fixture and the named local theorem after fresh extraction.
