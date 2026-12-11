import FtspSync.Spec

namespace FtspSync

inductive Event where
  | accepted (tick : Nat)
  | query (tick : Nat)
  | noSample

def latest : Option Nat → List Event → Option Nat
  | sample, [] => sample
  | _, .accepted tick :: tail => latest (some tick) tail
  | sample, .query _ :: tail => latest sample tail
  | sample, .noSample :: tail => latest sample tail

def queryAfter (trace : List Event) (now allowance : Nat) : Option Nat := basis (latest none trace) now allowance

theorem reporting_basis_fresh (trace : List Event) (now allowance sample : Nat)
    (report : queryAfter trace now allowance = some sample) :
    latest none trace = some sample ∧ sample ≤ now ∧ now - sample ≤ allowance :=
  (basis_exact _ _ _ _).mp report

theorem no_refresh_expires (trace : List Event) (sample now allowance : Nat)
    (last : latest none trace = some sample) (expired : allowance < now - sample) :
    queryAfter trace now allowance = none := by
  simp [queryAfter, last, basis, freshAge] <;> omega

theorem deadline_inclusive : queryAfter [.accepted 100] 120 20 = some 100 := by decide

def inErrorBudget (reading target budget : Int) : Prop :=
  -budget ≤ reading - target ∧ reading - target ≤ budget

-- All values use the same fixed-point timestamp units. Rate is measured
-- in those units per local tick. Converter quantization is a separate term.
theorem affine_error_bound (elapsed budget truthAnchor fitAnchor truthRate fitRate reading
    timestampError rateError roundingError : Int)
    (elapsedNonnegative : 0 ≤ elapsed) (within : elapsed ≤ budget) (rateBound : 0 ≤ rateError)
    (anchor : -timestampError ≤ fitAnchor - truthAnchor ∧ fitAnchor - truthAnchor ≤ timestampError)
    (rate : -rateError ≤ fitRate - truthRate ∧ fitRate - truthRate ≤ rateError)
    (rounding : -roundingError ≤ reading - (fitAnchor + fitRate * elapsed) ∧
      reading - (fitAnchor + fitRate * elapsed) ≤ roundingError) :
    inErrorBudget reading (truthAnchor + truthRate * elapsed)
      (timestampError + rateError * budget + roundingError) := by
  have negativeRate := Int.mul_le_mul_of_nonneg_right rate.1 elapsedNonnegative
  have positiveRate := Int.mul_le_mul_of_nonneg_right rate.2 elapsedNonnegative
  have duration := Int.mul_le_mul_of_nonneg_left within rateBound
  rw [Int.neg_mul, Int.sub_mul] at negativeRate
  rw [Int.sub_mul] at positiveRate
  unfold inErrorBudget
  omega

end FtspSync
