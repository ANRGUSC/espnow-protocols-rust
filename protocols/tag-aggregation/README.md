# TAG-style tree aggregation

[Madden et al., OSDI 2002, section 4.1](https://www.usenix.org/legacy/publications/library/proceedings/osdi02/tech/full_papers/madden/madden_html/paperhtml.html)
motivates epoch-based SUM and COUNT over a collection tree. A configured node
contributes one i16 sample per increasing u32 epoch, and admits one matching
subtree report per expected child. The root emits a complete result only.
Close reports missing children for an incomplete epoch. At most 26 samples
fit its i32 sum and u8 count. Accurate subtree sizes, authentic complete child
reports and matching epoch configuration are assumptions. Query installation,
clock synchronization and rollover are outside the profile.

The Rust frame is 0xD3, a little-endian u32 epoch, a little-endian i32 sum and
a u8 count. The scoped C example uses an equivalent JSON frame. Fixture replay
compares normalized behavior.

Run the fixture and wrapper checks with `cargo test --locked -p tag-aggregation`.
Run the demo with `cargo run --locked -p espnow-sim -- tag-aggregation`.
