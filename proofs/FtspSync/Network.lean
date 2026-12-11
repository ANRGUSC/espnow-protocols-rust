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

end FtspSync
