# Beacon ETX verification targets

The Rust port is in `protocols/beacon-etx`. `Estimator::step` handles probe service, retention, delivery and expiry. `window_after` keeps a bounded sequence bitmap and uses the extracted `in_window` comparison to admit offsets. `Estimator::sample` gives incoming and feedback-based outgoing ratios separately. The experiment pins the event schedule and counts requested probes, following the bidirectional semantics in [De Couto et al., §3.1](https://homepages.dcc.ufmg.br/~mmvieira/cc/papers/ETX-p134-decouto.pdf#page=4) and the [cohort's wire contract](https://github.com/ANRGUSC/PyWiSim/blob/7ccb31252e81c6ff47f4b589b6000c24ca30d1df/docs/cohort/collection.md).

| Rank and target | Statement, observer and assumptions | Witness and challenge | Proof strategy and scope |
| --- | --- | --- | --- |
| 1. Window admission | For every 16-bit sequence offset the Rust comparison returns true exactly for offsets 0 through 19. The result governs retention and late placement in one peer's bitmap. A caller must derive the offset in the same epoch without wrap. | With high sequence 20, sequence 1 is admissible and sequence 0 is too old. Changing `<` to `≤` admits sequence 0 in the pinned reorder test. | `rust_window_correct` links the generated Boolean to the independent interval. |
| 2. Distinctness and attribution | For every finite receipt log, observer, sender, epoch and endpoint, the snapshot count is bounded by `min(20, endpoint + 1)`. Each counted offset denotes a distinct authentic receive attributed to that sender and epoch. | Receive offset 1 twice, then a frame for a different epoch. The count includes offset 1 only once. Under total silence an observer can have unknown evidence. | `rust_snapshot_sound` screens a canonical enumeration through the extracted guard and filters a given authentic log. Mapping firmware bitmap state to this log remains an implementation obligation. |
| 3. Measurement and recovery | For all bounded count pairs, finite cost has the stated rounded-up formula and unknown and observed zero remain distinct ratio states. Stale feedback cannot establish a current ratio. Under stable membership, serviced probes rotate through all neighbors, while actual reception requires delivery. | A→B has 18/20 and B→A has 10/20, so costs in hundredths are 112 and 200 with product proxy 223. Lose every new beacon or feed an old epoch to an evicted entry. | Proposed arithmetic, expiry and report rotation proofs. The host fixture exercises these cases. A proof should connect epochs, retained marks and timers before lifting to network freshness. |

An interval proof gives neither a statistical error bound nor a measure of actual data/ACK transmissions. Traffic distribution, antenna effects, driver admission and scheduler service need separate models. The current probes use requested sequence slots and cannot recognize a missing suffix before a later receive or timeout.

```sh
cargo test --locked -p beacon-etx
bash scripts/verify-protocol beacon-etx
```
