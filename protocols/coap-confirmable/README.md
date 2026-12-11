# CoAP-style confirmable exchange

[RFC 7252 sections 4.2, 4.4–4.5 and 4.8.2](https://www.rfc-editor.org/rfc/rfc7252.html#section-4.2)
guide the single outbound CON slot, addressed ACKs, exponential retries, and
separate bounded receive and message-ID reuse caches. The first admitted CON
executes and requests an ACK. During the protected lifetime its duplicate
requests another ACK without another effect. Retry count is bounded. Reuse
assumes the receiver entry has expired and all old frames have left the network.
Identities and volatile state must persist through the exchange. Tokens, reset
messages and congestion control are outside this profile.

Rust uses 0xD1, type 1 for CON or 2 for ACK, a little-endian u16 message ID,
and a little-endian u16 payload for CON. The scoped C example uses an equivalent
JSON frame. Fixture replay compares normalized behavior. The runtime wrapper
keeps 16 pending timer slots.

Run the fixture and wrapper checks with `cargo test --locked -p coap-confirmable`.
Run the demo with `cargo run --locked -p espnow-sim -- coap-confirmable`.
