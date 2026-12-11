# Binary Spray and Wait

[Spyropoulos, Psounis and Raghavendra, Definition 3.2](https://courses.cs.duke.edu/fall05/cps296.1/papers/paper-SpyPso.pdf#page=1)
defines binary splits followed by direct delivery. This profile handles one
message with a u8 permission budget. A sender deducts the grant before emitting
it, resends pending grants without another deduction, and never refunds credit.
A receiver accepts a distinct grant once and ACKs exact replays. The destination
delivers the value at most once. A dropped grant may strand its permissions.
The model assumes one fresh run, authentic and stable identities, and
trustworthy contact observations.

The fixed Rust frame uses 0xD5, type 1 (grant), 2 (direct delivery) or 3 (ACK),
a u16 little-endian message ID, a count byte, and a u16 little-endian value.
An ACK uses the count byte for confirmed transfer kind (0 grant, 1 direct)
and carries value zero. The C example uses an equivalent JSON frame. Fixture
replay compares normalized behavior.

Run the fixture and wrapper checks with `cargo test --locked -p spray-and-wait`.
Run the demo with `cargo run --locked -p espnow-sim -- spray-and-wait`.
