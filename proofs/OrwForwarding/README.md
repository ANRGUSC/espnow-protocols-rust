# ORW-style forwarding proof targets

Source of intent: [Ghadimi et al., Sections 3.5–3.6](https://doi.org/10.1145/2533686) describe progress-based eligibility and duplicate suppression by overhearing. Here an injected, frozen rank substitutes for EDC estimation and an explicit wake event substitutes for MAC probing. The unit of a hop is one accepted forwarding edge on a packet lineage.

| Rank | Statement and implementation | Premises and challenges |
| --- | --- | --- |
| 1 | For every pair of production u16 ranks, `transition::forward_eligible` accepts exactly a strict descent. `Demo::step` uses it when admitting a packet. | No timer fairness is needed. A relative rank of 9→4 is admitted and 4→4 is rejected. Replacing `<` with `<=` admits the equality case in the pinned host regression. |
| 2 | Every finite chain of accepted Rust rank decisions has length at most its initial rank minus its final rank. A positive-length chain cannot return to a rank it started with. | Rank remains frozen for the lineage, and a delivery honestly identifies the rank used by the sender. Sleep, loss, and contention can suppress otherwise eligible edges. A physically returned packet carrying fabricated ranks does not satisfy these premises. |
| 3 | At most one sink application delivery per packet identity within a fresh boot, subject to retained admission state. | Prove the bounded identity table's insertion and lifetime invariant with full Rust receive-state extraction. Two relays can legitimately forward when overhearing is lost. The fixture observes two logical relay requests and one sink delivery. |

`Local.lean` and `RustNetwork.lean` cover the extracted rank guard and rank histories. The no-duplicate sink statement remains an implementation proof target. The model does not establish delivery probability, expected duty-cycle cost, progress during a partition, or correctness after rank changes. These need a wake/error model or another metric-update invariant. The actual radio and epoch reset are separate obligations.
