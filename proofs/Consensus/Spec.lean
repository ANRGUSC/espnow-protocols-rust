import Init

namespace Consensus

structure Ballot where
  origin : Nat
  yes : Bool
  deriving DecidableEq, Repr

def Valid (ballot : Ballot) : Prop := 65 ≤ ballot.origin ∧ ballot.origin ≤ 90

def encode (ballot : Ballot) : List Nat := [1, ballot.origin, ballot.yes.toNat]

def decode : List Nat → Option Ballot
  | [tag, origin, value] =>
    if tag = 1 ∧ 65 ≤ origin ∧ origin ≤ 90 ∧ value ≤ 1 then
      some ⟨origin, decide (value = 1)⟩
    else none
  | _ => none

def accepts (already : Bool) : Bool := !already

def majority (ones total : Nat) : Bool := decide (total / 2 < ones)

theorem decode_encode (ballot : Ballot) (valid : Valid ballot) :
    decode (encode ballot) = some ballot := by
  rcases ballot with ⟨origin, _ | _⟩ <;> simp_all [Valid, decode, encode, Bool.toNat]

theorem decode_exact {bytes : List Nat} {ballot : Ballot} :
    decode bytes = some ballot ↔ bytes = encode ballot ∧ Valid ballot := by
  constructor
  · intro decoded
    rcases bytes with _ | ⟨tag, _ | ⟨origin, _ | ⟨value, _ | ⟨extra, tail⟩⟩⟩⟩
    all_goals simp [decode] at decoded
    obtain ⟨⟨rfl, low, high, bit⟩, rfl⟩ := decoded
    have recognized : value = 0 ∨ value = 1 := by omega
    rcases recognized with rfl | rfl <;> simp [encode, Valid, low, high, Bool.toNat]
  · rintro ⟨rfl, valid⟩
    exact decode_encode _ valid

theorem accepts_spec (already : Bool) : accepts already = true ↔ already = false := by
  cases already <;> decide

theorem majority_spec (ones total : Nat) : majority ones total = true ↔ total < ones * 2 := by
  simp only [majority, decide_eq_true_eq]
  omega

theorem tie_decides_false (ones : Nat) : majority ones (ones * 2) = false := by
  simp [majority]

end Consensus
