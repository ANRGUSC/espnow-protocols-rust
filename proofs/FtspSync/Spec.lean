import Std

namespace FtspSync

def freshAge (age allowance : Nat) : Bool := decide (age ≤ allowance)

def basis (last : Option Nat) (now allowance : Nat) : Option Nat := do
  let sample ← last
  if sample ≤ now && freshAge (now - sample) allowance then some sample else none

theorem basis_exact (last : Option Nat) (now allowance sample : Nat) :
    basis last now allowance = some sample ↔
      last = some sample ∧ sample ≤ now ∧ now - sample ≤ allowance := by
  cases last with
  | none => simp [basis]
  | some previous =>
    by_cases order : previous ≤ now <;> simp [basis, freshAge, order] <;> omega

end FtspSync
