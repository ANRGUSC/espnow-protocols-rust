# Trickle

[RFC 6206 sections 4.2 and 6.5](https://www.rfc-editor.org/rfc/rfc6206.html#section-4.2)
define the listen-only half, second-half transmission decision, consistency
counter, interval doubling and suppression. k=0 means infinity. The example
uses integer milliseconds and a bounded u16 counter. Inconsistency above Imin
resets the interval. At Imin the interval and counter remain unchanged; the
application still takes the maximum version. A local version update can start
a new minimum interval. Generations never wrap, and each of the 32 wrapper
timer slots holds the original generation until the callback arrives.

The Rust advertisement is 0xD2 followed by a u16 version in little-endian
order. The C example transports its JSON equivalent. Fixtures prescribe exact
draws. The live wrapper samples a seeded generator.

Run the fixture and wrapper checks with `cargo test --locked -p trickle`.
Run the demo with `cargo run --locked -p espnow-sim -- trickle`.
