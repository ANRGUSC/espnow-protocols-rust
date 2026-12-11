# Trickle verification targets

Targets were selected with identify-protocol-theorems against Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659` and the pinned PyWiSim fixtures. The production kernel is extracted for the ESP32-C3's riscv32imc-unknown-none-elf target. The independent contract is [RFC 6206 §§4.2 and 6.5](https://www.rfc-editor.org/rfc/rfc6206.html#section-4.2). Interval service and classification of unequal version advertisements are explicit application/runtime choices.

State::timer tests the ticket and decision window, consumes the decision, then executes permits. Receive and local update can reset the interval; Demo::on_timed_event stores original generation IDs in bounded runtime slots.

| Rank | Observer and quantified claim | Positive witness and challenge | Strategy and status |
| --- | --- | --- | --- |
| 1. Exact redundancy gate | For every u16 consistency count and k, the extracted function permits transmission iff k=0 or c<k. When k is positive and c≥k it returns false. | At k=2 and c=2 expect suppression; changing the comparison to ≤ violates the pinned fixture. | Split numeric order and disabled cases in rust_permits_correct and rust_suppresses_at_redundancy. |
| 2. At most one send per generation | Under retained state and generation/window qualification, any finite local prefix for one generation requests at most one advertisement. Consuming a suppressed decision also prevents replay. | Service the qualifying timer twice. A sparse first attempt sends once and a saturated first attempt sends zero times. | Induct over the qualifying decision sequence. Use the extracted decision gate at the unique eligible event in rust_one_decision_per_generation. |
| 3. Support for eventual configuration propagation | On a connected temporal network with a retained maximum version, give conditions under which inconsistency resets and serviced opportunities actually deliver that version everywhere. | A permanently partitioned pair can remain different. Freeze the maximum's only useful advance across a bridge as a challenge to progress. | Open. Model the schedule, interval draw law, stale queue slots and propagation together before stating a probability or deadline. |

The wrapper supplies timer qualification and consistency counts. The theorem does not cover reset refinement, physical airtime, random delivery guarantees, or probability.

The audited declarations are in [Check.lean](Check.lean). Source and observed CI results are distinct. Run the pinned extraction with `bash scripts/verify-protocol trickle` and replay the host conformance fixture with `cargo test --locked -p trickle`. The mutation in [mutation.json](mutation.json) must fail the pinned fixture and the named local theorem after fresh extraction.
