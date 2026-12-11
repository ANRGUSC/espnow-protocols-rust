# Chandy–Lamport distributed snapshot

Targets identified at Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659`. A first marker triggers local capture when needed. Every marker closes its own incoming lane. Data delivered between local capture and that lane's marker is crossing data when logical delivery is FIFO and corresponds to authentic application sends. The implementation bounds reorder and crossing buffers and uses a fresh snapshot ID. [Chandy and Lamport, §§3.1–3.3](https://lamport.azurewebsites.net/pubs/chandy.pdf)

1. **Ordered crossing interval.** For every directed logical lane and finite delivered trace with one local capture and one closing marker, the open lane records exactly the supplied data values delivered between them, in order. `Demo::deliver` calls `transition::records_crossing`. `rust_history_refines` replaces that extracted guard with the direct rule, and `rust_channel_records_crossing_interval` composes the history. The wrapper supplies the marker/session gate, FIFO receipt stream and bound of eight recorded values. The reordered fixture shows that the deliberately unordered mode loses crossing data. Formalized, with CI evidence recorded by protocol job.
2. **Local admission and saturation.** The checked `rust_records_crossing_correct` is exact for every pair of recording/closed flags. Separate proposed lemmas cover `transition::in_window`, sequence uniqueness, `Demo::receive` drain order, and an explicit `capture-full` outcome when the crossing record exceeds capacity. A mutation recording while closed breaks the open-lane trace. The fixture shows a marker waiting for its missing preceding data frame. Recording-gate proof formalized. Full FIFO-buffer refinement is proposed.
3. **Consistent global cut and completion.** A completed snapshot of a fixed strongly connected graph is a consistent cut when every logical lane starts empty, same-run messages and markers are authentic, marker order is preserved, delays are finite and the buffers do not overflow. A marker overtaking data falsifies the unqualified version. Prove message conservation against causal send histories and induction over reachable graph nodes for progress. Proposed. Port-level staged completion of one lane requires fewer premises than this global theorem.

The transport does not repair an indefinitely missing sequence and snapshots do not survive reboot.

```sh
cargo test --locked -p distributed-snapshot
bash scripts/verify-protocol distributed-snapshot
```
