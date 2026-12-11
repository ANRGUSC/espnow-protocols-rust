import FtspSync.Local
import FtspSync.Network

open Aeneas Aeneas.Std

namespace FtspSync

-- The adapter supplies increasing, unwrapped local ticks. A fit is a separate
-- prerequisite of a production report; this relation verifies its age gate.
structure RustReport (trace : List Event) (now sample : Nat) (allowance : U32) : Prop where
  latest_sample : latest none trace = some sample
  time_order : sample ≤ now
  checked : ∃ age : U32, age.val = now - sample ∧ Generated.transition.holdover_fresh age allowance = .ok true

theorem rust_reporting_basis_fresh (report : RustReport trace now sample allowance) :
    latest none trace = some sample ∧ sample ≤ now ∧ now - sample ≤ allowance.val := by
  obtain ⟨value, age, approved⟩ := report.checked
  rw [rust_holdover_fresh_correct] at approved
  have fresh : value.val ≤ allowance.val := by simpa [freshAge] using Result.ok_injective approved
  exact ⟨report.latest_sample, report.time_order, age ▸ fresh⟩

theorem rust_no_refresh_expires {trace : List Event} {now sample : Nat} {allowance : U32}
    (late : allowance.val < now - sample) :
    ¬ RustReport trace now sample allowance := by
  intro report
  have bound := (rust_reporting_basis_fresh report).2.2
  omega

theorem rust_report_conditional_error {trace : List Event} {now sample : Nat} {allowance : U32}
    (report : RustReport trace now sample allowance)
    (truthAnchor fitAnchor truthRate fitRate reading timestampError rateError roundingError : Int)
    (rateBound : 0 ≤ rateError)
    (anchor : -timestampError ≤ fitAnchor - truthAnchor ∧ fitAnchor - truthAnchor ≤ timestampError)
    (rate : -rateError ≤ fitRate - truthRate ∧ fitRate - truthRate ≤ rateError)
    (rounding : -roundingError ≤ reading - (fitAnchor + fitRate * Int.ofNat (now - sample)) ∧
      reading - (fitAnchor + fitRate * Int.ofNat (now - sample)) ≤ roundingError) :
    inErrorBudget reading (truthAnchor + truthRate * Int.ofNat (now - sample))
      (timestampError + rateError * Int.ofNat allowance.val + roundingError) := by
  have fresh := (rust_reporting_basis_fresh report).2.2
  exact affine_error_bound _ _ _ _ _ _ _ _ _ _ (Int.natCast_nonneg _)
    (Int.ofNat_le.mpr fresh) rateBound anchor rate rounding

end FtspSync
