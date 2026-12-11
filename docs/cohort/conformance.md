# Protocol cohort conformance

The 15 protocols in this cohort replay 44 version-1 PyWiSim cases, including
prescribed loss, duplicate frames, late callbacks, and bounded-capacity paths.
The shared inputs in the fixture pin file are byte-identical to the pinned
Python and C revisions. Each Rust test calls its own production transition
and checks its ordered actions and final node observations.

```sh
python3 scripts/check_cohort_fixtures.py
cargo test --locked --workspace
cargo run --locked -p espnow-sim -- beacon-etx
cargo run --locked -p espnow-sim -- bcp-collection
```

Host fixtures explicitly inject timestamped receptions, wake state, clock samples,
encounter schedules, random draws, and per-protocol timer callbacks. The ordinary
simulator uses its virtual clock. The ESP32 adapter supplies monotonic elapsed
milliseconds from ESP-IDF. A fixed simulated schedule demonstrates a behavior
under its inputs. It does not measure radio throughput, clock precision,
power use, or physical delivery.

Some C demo messages use tagged JSON on the radio while Rust uses bounded binary
frames. Their normalized fixture projections are comparable. Mixed-language
over-the-air compatibility is a separate claim that requires matching encoders
and decoders. The G-counter compact summary and the byte-level ETX, CTP, BCP,
ORW, and 6P frames have explicit wire layouts in the ports.

- [PyWiSim integration](https://github.com/ANRGUSC/PyWiSim/pull/2)
- [C integration](https://github.com/ANRGUSC/espnow-protocols/pull/1)
- [Successful C host replay and ESP32-C3 build matrix](https://github.com/ANRGUSC/espnow-protocols/actions/runs/48752808948)
- [Pinned verification matrix](verification-matrix.json)
- [Integration job and step receipts](integration-receipts.json)
- [Local monotonic timing receipts](local-proof-timing.jsonl)
- [Technical report](../../tech-report/espnow-verification.pdf)

For a cross-language spot check, run these commands from the respective repositories on Linux.

```sh
# PyWiSim
python3 -B -m examples.cohort.replay bcp-collection

# espnow-protocols
python3 host_sim/cohort_check.py --only bcp-collection --output /tmp/bcp-cohort

# espnow-protocols-rust
cargo test --locked -p bcp-collection
cargo run --locked -p espnow-sim -- bcp-collection
bash scripts/verify-protocol bcp-collection
python3 scripts/build_protocol_site.py --output target/rosetta-pages/espnow-protocols-rust
python3 scripts/check_protocol_site.py target/rosetta-pages/espnow-protocols-rust
```
