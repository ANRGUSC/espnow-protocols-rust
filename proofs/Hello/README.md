# Hello verification

The baseline is `8bc3e26`, the Hello simulator and the ESP32-C3 build with `-D PROTOCOL=hello`. The [Rust wrapper](../../protocols/hello/src/lib.rs) interprets events and the [transition file](../../protocols/hello/src/transition.rs) determines timer eligibility, the outbound bytes, and the accepted frame body. The [simulator regression](../../sim/tests/protocols.rs) expects B to report A's first two messages at 1001 and 3001 ms with a 1 ms link delay. The [C dispatcher](../../espnow/wisim/wisim.c) can drop timer or receive events if its queue fills.

| Priority | Claim | Challenge |
| --- | --- | --- |
| 1. Exact packet and receive gate | The emitted packet is tag 1 followed by sixteen bytes containing `hi` and zero padding. Only a 17-byte tag-1 frame yields a receive body. The body is the input suffix, with its visible prefix ending at the first NUL. The model and extracted byte predicate agree on what terminates text. | Reject a short packet, an unknown tag, and invalid UTF-8 before the first NUL. Invalid bytes after the NUL do not affect the visible text. |
| 2. Timer and broadcast authorization | Only A requests the 1000 ms startup timer. Only A handling token 0 requests the periodic broadcast and schedules a 2000 ms follow-up. On exact one-shot service, successive broadcasts occur at 1000, 3000, 5000 ms, and so on. | Mutating the timer guard to allow another node breaks the Rust regression and the freshly extracted proof. A dropped timer can stop future broadcasts. |
| 3. Authentic network receipt | In a finite execution, each modeled successful Hello receipt names an earlier A broadcast and produces its visible `hi` prefix. This assumes same bytes, source and a configured link. Loss can erase delivery and duplication can repeat the report. | Exercise a two-node schedule. A missing delivery and a forged 17-byte frame are different cases. The latter can pass local framing while failing network provenance. |

The extraction checks the production Rust timer decisions, wire bytes, frame gate, and terminator predicate. The network proofs interpret their requests with exact timer service and authentic delivery. Rust's standard iterator chooses the first terminator, standard UTF-8 validation checks the prefix, and the wrapper emits callbacks. The host tests exercise those paths.

```sh
cargo run --locked -p espnow-sim -- hello
cargo test --locked -p hello
bash scripts/verify-protocol hello
```
