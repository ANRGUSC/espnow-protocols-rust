# FTSP-style clock synchronization

Targets identified at Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659`. The implementation fixes a root, takes a bounded window of increasing timestamp samples and computes an affine fit. It uses observed runtime time or a synthetic oscillator model. The source protocol additionally discusses MAC-layer timestamps, jitter compensation and distributed root selection. [Maróti et al., §§3–4](https://doi.org/10.1145/1031495.1031501)

1. **A reported fit has a fresh sample basis.** For each non-root report projected to an unwrapped local tick and its latest accepted sample, the nonnegative sample age is at most the configured holdover, including equality. With no new accepted sample, a later query past the boundary cannot use that basis. `Demo::estimate` computes age and calls `transition::holdover_fresh`. `rust_reporting_basis_fresh` and `rust_no_refresh_expires` cover the extracted age gate in the report history; they assume the runtime passes the latest sample and actual age. The skew and outage fixture observes both availability and expiry. Formalized, with CI evidence recorded by protocol job.
2. **Exact local holdover comparison and sample eligibility.** `rust_holdover_fresh_correct` is exact for all `u32` ages and allowances; the strict inequality mutation incorrectly suppresses reports exactly at the deadline. Proposed local extensions specify `accepts_spacing`, `slope_supported`, `Demo::receive` fit acceptance and preservation of the last good fit. The near-degenerate and wrap fixture rejects invalid samples before relaying. Holdover comparison formalized. Estimator acceptance refinement is proposed.
3. **Conditional conversion error.** For a reported affine conversion in common fixed-point timestamp units, assume fitted anchor and rate errors bounded by `timestampError` and `rateError`, and a conversion rounding error bounded by `roundingError`. `affine_error_bound` proves an absolute bound of `timestampError + rateError * holdover + roundingError`. `rust_report_conditional_error` uses the extracted holdover guard to supply the elapsed-time premise. Deriving the fit-error premises from noisy samples, sample geometry and oscillator rate changes remains separate. A permanent outage or artificially clustered samples invalidates a uniform hardware-precision claim. The synthetic drift run demonstrates one schedule.

Precise radio timestamps, a restarting root and hardware accuracy measurements have separate contracts.

```sh
cargo test --locked -p ftsp-sync
bash scripts/verify-protocol ftsp-sync
```
