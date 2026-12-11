# Common-rate backpressure collection verification targets

`protocols/bcp-collection` uses `Demo::service`, `selection::link_score` and `selection::maximum_positive` on a bounded FIFO with fresh backlog and beacon-link observations. The observer sees logical service choices, queue admission, transfer requests and delivery. The decision follows [Moeller et al., equations 3–5 and §4.1](https://anrg.usc.edu/www/papers/IPSN10_Moeller_Sridharan_Krishnamachari_Gnawali.pdf#page=4) with the [cohort's fixed positive common rate and ownership model](https://github.com/ANRGUSC/PyWiSim/blob/7ccb31252e81c6ff47f4b589b6000c24ca30d1df/docs/cohort/collection.md).

| Rank and target | Statement, observer and assumptions | Witness and challenge | Proof strategy and scope |
| --- | --- | --- | --- |
| 1. Maximum strictly positive score | For every finite list of eligible signed scores supplied in node order and a nonempty FIFO, the scan selects a greatest positive score or waits if every score is nonpositive. The first maximum survives a tie. Bounds on queue size, ETX, penalty and common rate ensure scores fit signed 64 bits. | With equal positive scores B wins before C. When the maximum is zero, wait. Changing `>` to `≥` changes both outcomes. | `rust_improves_correct` extracts the comparison. `rust_scan_correct` links a Lean replay using it to the fold; `rust_eligible_maximum` and `rust_waits_iff_no_positive` show its score guarantees. Complete extraction of the Rust traversal, arithmetic and freshness filtering remains open. |
| 2. Logical flow accounting | Every prefix that starts empty preserves `injected = queued + pending + delivered + dropped`. A logical send transfers one owned item from FIFO to scheduler custody. The first admissible delivery, loss or rejected genuine transfer discharges that custody. Copies do not own items. | The diamond logs 12 injections, 9 queued items and 3 unique sink deliveries. Replaying a received frame does not count another delivery. A network scheduler allowing duplicated ownership would invalidate the accounting. | `rust_modeled_flow_conserved` uses a modeled scheduler constrained to allow sends only after a positive comparison replay. Item IDs and adapter execution are an independent refinement obligation. |
| 3. Changing link and backlog | On given snapshots with freshly received observations, the computed score reflects the chosen queue differential, acknowledged-link proxy and common rate. Increasing the advertised backlog can switch the chosen relay. | A initially picks C under poor A→B probe delivery, then B when the link recovers, then C as B's backlog grows. A stale attractive relay must be excluded. | Proposed arithmetic and adapter correspondence. The fixture exercises the full transitions and log. Throughput, stochastic stability and fair item service remain separate targets. |

This subset uses FIFO, bounded loss semantics and send-request ownership transfer. Logical conservation alone does not establish reliability. No board measurements or radio retry guarantees follow from these checks.

```sh
cargo test --locked -p bcp-collection
bash scripts/verify-protocol bcp-collection
```
