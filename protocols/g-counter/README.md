# G-counter

[Shapiro et al., RR-7506, section 3.1.2](https://www.lip6.fr/Marc.Shapiro/papers/2011/Comprehensive-CRDTs-RR7506-2011-01.pdf#page=16)
defines a state-based counter with one monotone component per replica and
pointwise-max merge. This version has u32 components, a u64 sum, bounded
increments and periodic state exchange. One stable identity owns each component.
Replicas must agree on group and the sorted roster of up to 26 letters. Recovery
requires restoration of the local component; permanent partitions can prevent
convergence. The protocol assumes authentic state summaries.

The Rust and C wire formats agree. A frame starts with tag 0xFD, a u16
little-endian group and a u8 component count, then one u32 little-endian word
per configured replica. All 26 words fit in 108 bytes. The golden-byte test
checks exact layout independently of normalized fixture replay.

Run the fixture and wrapper checks with `cargo test --locked -p g-counter`.
Run the demo with `cargo run --locked -p espnow-sim -- g-counter`.
