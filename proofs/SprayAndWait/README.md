# Binary Spray and Wait verification targets

Targets were selected with identify-protocol-theorems against Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659` and the pinned PyWiSim fixtures. The production kernel is extracted for the ESP32-C3's riscv32imc-unknown-none-elf target. Independent intent comes from [Spyropoulos et al., Definition 3.2](https://courses.cs.duke.edu/fall05/cps296.1/papers/paper-SpyPso.pdf#page=1). This example adds irreversible reservations and duplicate-safe acknowledgement handling.

Carrier::contact computes split then reserves and records the grant before emission. An existing pending grant is replayed with the same identity. Carrier::receive deduplicates by sender and message, and a valid ACK clears only pending metadata.

| Rank | Observer and quantified claim | Positive witness and challenge | Strategy and status |
| --- | --- | --- | --- |
| 1. Exact binary split | For every u8 holding, the extracted grant computation returns its floor-half. In the sending branch n>1, subtracting this amount leaves the ceil-half. | A holder of seven reserves three. Dividing by three instead breaks the first conformance grant. | Use the scalar division specification in rust_grant_half_correct and arithmetic conservation in split_keeps_total. |
| 2. Credits never exceed initial budget | Any finite authenticated accounting run for one message has at most the initial sum of held and outstanding transferable credits. A receive transfers ownership only once. Replays and ACK observations do not mint credits. | Lose an ACK after acceptance, replay the grant and contact a third node. Losing the grant itself can strand its credits. | Induct over reserve, transfer, direct delivery and silent events. rust_credits_never_exceed_initial uses the extracted half-grant operation. Unique pairing of first accepts with reservations is a premise of the model. |
| 3. Delivery under contact and loss | If a holder has a usable serviced destination contact with reliable frame delivery, that contact can yield the application result. A finite trace with lost grants provides no such unconditional promise. | Withhold the only usable relay grant, then end the contact. Stable connectivity in an unordered graph is insufficient. | Open. Refine the per-peer pending and accepted maps, then model time-respecting contact opportunities, retransmission and queue service. |

Counts represent ownership, rather than ACK metadata and physical transmissions. Firmware delivery, restart and custody reclamation are outside this checked replay.

The audited declarations are in [Check.lean](Check.lean). Source and observed CI results are distinct. Run the pinned extraction with `bash scripts/verify-protocol spray-and-wait` and replay the host conformance fixture with `cargo test --locked -p spray-and-wait`. The mutation in [mutation.json](mutation.json) must fail the pinned fixture and the named local theorem after fresh extraction.
