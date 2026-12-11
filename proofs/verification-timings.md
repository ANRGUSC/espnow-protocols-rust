# Verification timings

Milestone clocks measure elapsed time through the first green branch workflow at the published code. Initial preparation, theorem selection, and model proofs overlap. The model column measures the direct Lean development and its local checks. The linked workflow uses the project's pinned Lean, Charon, and Aeneas versions, and regenerates the Rust translation for every selected protocol.

| Protocol | Initial preparation to first pushed run | Direct model work | Total measured milestone | Green branch proof workflow |
| --- | ---: | ---: | ---: | ---: |
| Flooding | Unavailable | Unavailable | 55m 24s from first proof commit | [6m 22s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48702098107) |
| Echo | 1m 11s | About 15m | 28m 53s | [5m 29s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48709415213) |
| Two-phase commit | 1m 14s | About 5m 50s | 12m 18s | [3m 24s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48713457988) |
| Hello | 42s | About 2m 25s | 7m 03s | [2m 51s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48714480897) |
| Leader election | 1m 05s | About 2m 50s | 7m 22s | [3m 06s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48715368873) |
| Flood-and-majority | 56s | About 3m 31s | 7m 42s | [2m 37s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48716383069) |
| AODV-style route discovery | 2m 14s | About 3m 11s | 11m 26s | [3m 21s](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48717726258) |

| Protocol | Fresh extraction | Direct Lean check | Fetch Mathlib | Rust-linked check and audit | Mutation |
| --- | ---: | ---: | ---: | ---: | ---: |
| Flooding | 21s | 15s | Included in linked check | 5m 10s | 8s |
| Echo | 18s | 18s | Included in linked check | 3m 59s | 23s |
| Two-phase commit | 24s | 18s | 75s | 11s | 16s |
| Hello | 21s | 19s | 76s | 9s | 11s |
| Leader election | 20s | 18s | 75s | 8s | 7s |
| Flood-and-majority | 21s | 13s | 71s | 9s | 16s |
| AODV-style route discovery | 20s | 24s | 84s | 11s | 25s |

Flooding reached green CI on `main` 1h 02m 04s after its first proof commit. The preceding filesystem and toolchain disruption has no reliable start timestamp in this record. [Flooding main run](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48702969444)

Starting with two-phase commit, the workflow times Mathlib separately and can restore the pinned Aeneas build. The linked-check durations before and after this change include different amounts of dependency preparation. The mutation column includes fresh extraction and an expected proof failure. Echo and the subsequent mutations also check for an expected host-test failure.

The five milestones after Echo took 46m 50s through green AODV CI, including integration and waiting for workflows. Within AODV, the codec proof work took about 6m 10s, and the route guard and cache work about 5m 04s. These ran in parallel with the network proof.

## Fifteen-protocol expansion

The cohort clock started at `2026-12-11T09:03:44.0808207Z`, before repository inspection and setup. The [local clock and direct-check ledger](../docs/cohort/local-proof-timing.jsonl) includes theorem work starts where recorded, native Lean checks, failed attempts, and Rust regression measurements taken on the development host. The Python, C, and [Rust](../docs/cohort/) repositories each preserve host timing receipts alongside their cohort fixtures. Commands that share one setup or run in parallel keep their original boundaries. Where a start, cache state, or hands-on interval was unrecorded, that measurement is unavailable.

The [integration receipts](../docs/cohort/integration-receipts.json) preserve both successful and failed CI attempts. They record UTC times, protocol, commit, GitHub job ID and link, and durations for extraction, direct Lean, Mathlib, Aeneas cache, linked Lean with axiom audit, and the mutation with restoration. The first full attempt exposed extraction limitations in two collection protocols and failures in several Lean correspondence proofs. Later jobs used the same pinned Linux toolchain. Native Windows Lean checks were a faster development check on Lean 4.33.1. The release receipts use pinned Lean 4.36.0 and fresh Charon/Aeneas extraction for the board target.

The [per-protocol verification matrix](../docs/cohort/verification-matrix.json) identifies the successful integration jobs, and the [technical report timing table](../tech-report/cohort-timing.tex) uses their step receipts. Runner time has one-second resolution and does not include other runners' time or measure engineering effort. Firmware build time, host replay time, and virtual protocol time are separate measurements. No physical board runs were performed for this cohort.

The first integration workflow with all 22 proof jobs green passed at `461fbac`. It took 7m 22s from workflow start and finished 54m 22s after the cohort started. All 15 new mutation jobs also passed their expected failures and restored checks. The host suite and all 22 ESP32-C3 firmware configurations passed at the same revision. [Full pinned Lean matrix](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48757943865) · [Host and firmware checks](https://github.com/ANRGUSC/espnow-protocols-rust/actions/runs/48757942419) · [Default-branch proof history](https://github.com/ANRGUSC/espnow-protocols-rust/actions/workflows/lean.yml?query=branch%3Amain)
