# AODV-style route discovery verification

The baseline is `9ac44fb`, the `aodv` simulator and `-D PROTOCOL=aodv` on ESP32-C3. A local discovery or A's demo timer broadcasts an RREQ. Receivers establish a reverse route to the origin. A destination or a node with a cached route can reply. RREPs establish a route to the destination and travel back toward the origin. The [five-node line regression](../../sim/tests/protocols.rs) checks the resulting next hops.

| Priority | Claim | Challenge |
| --- | --- | --- |
| 1. Local wire, cache, and rank rules | The RREQ and RREP decoders check their packet tags, exact lengths, and node-ID bounds. Sequence and request identifiers use little-endian bytes. Accepted hop increments stay at or below 255, and forwarding stops at that bound. Request identity includes origin, destination, sequence, and request ID. A key is suppressed while it remains in the 32-entry cache. A new route wins on a newer sequence, then on fewer hops at the same sequence. | Use multi-byte sequence values, a stale shorter route, an equal-sequence shorter route, the hop boundary, and cache eviction. The negative control reverses the hop comparison. |
| 2. Loop freedom | For a fixed destination, every next hop either is the destination or has a strictly better rank. This holds over finite authentic histories of root, cached, and relayed advertisements with retained route tables. Delay, reordering, duplicate delivery, or loss can change which routes are installed. Strict improvement rules out a cycle in every reachable table snapshot. | Exercise a relayed advertisement whose incoming rank loses to an existing route. The retained route still supports the rank advertised by the relay. |
| 3. Route discovery and loss | A concrete line schedule can install routes and return a reply to the origin. Losing delivery may leave a route undiscovered. | Compare the line simulator regression with an execution where an advertisement is sent and never delivered. |

The [transition file](../../protocols/aodv/src/transition.rs) provides the production codec and local guards. The Lean network model abstracts a request by its origin rank and a reply by its destination rank. Cached and relayed rank advertisements are derived from model transitions. Authentic delivery means packet bytes and sender refer to an earlier send in the same run. The Rust wrapper supplies the cache, table storage, and callbacks. The radio dispatcher can drop receives or timer events when its queue is full. Reboot, route deletion, and timed expiry would require extending the model.

```sh
cargo run --locked -p espnow-sim -- aodv
cargo test --locked -p aodv
bash scripts/verify-protocol aodv
```
