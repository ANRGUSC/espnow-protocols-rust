# Integer Push-Sum

Targets identified at Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659`. The source uses real-valued half-splits and randomized directed gossip. This demo uses integer units, an injected destination, and a retained bounded seen set for each peer and fresh run. [Kempe, Dobra, and Gehrke, Algorithm 1 and §3](https://david-kempe.com/publications/aggregation.pdf)

1. **Mass is conserved across ownership boundaries.** For every finite authentic trace, each coordinate’s total of node-held units plus outstanding transfer units stays constant. A send removes its share from its sender and creates a ledger entry. A unique matching receipt consumes the pending entry. A loss leaves outstanding mass in this accounting. `Demo::push` obtains the amounts from `transition::split`. `rust_history_conserves` checks this extracted split inside the trace relation. Identity matching and duplicate-suppression refinement remain wrapper obligations. In the loss trace, totals are 501 sum units and 514 weight units, with 150 and 192 outstanding. Formalized, with CI evidence recorded by protocol job.
2. **Exact bounded split and addition.** For every `u32` input, `rust_split_correct` checks that the sent share is floor-half and the sender retains the exact remainder. The `/ 3` negative control preserves conservation but changes the specified split and is caught by the fixture and local theorem. A proposed extension proves `transition::accepts`, successful bounded accumulation and at most one merge for each admitted `(origin, transfer)` under `Demo::receive`. The duplicate and capacity fixtures exercise separate rejection paths. Split formalized. Admission and duplicate refinement are proposed.
3. **Approximation under service.** Identify a statistical scheduler, service model, quantization scale and rounding error growth before bounding deviation from the average. Permanent loss, choices that repeatedly isolate a node and the unit-weight cutoff all distinguish convergence from conservation. Derive an explicit accumulated rounding bound for the implemented variant or strengthen the representation. Proposed.

```sh
cargo test --locked -p push-sum
bash scripts/verify-protocol push-sum
```
