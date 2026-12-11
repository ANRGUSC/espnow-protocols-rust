import Consensus.Generated.Funs
import Consensus.Spec

open Aeneas Aeneas.Std

namespace Consensus

abbrev RustBallot := Generated.transition.Ballot

def ballotOf (ballot : RustBallot) : Ballot := ⟨ballot.origin.val, ballot.yes⟩

def frameOf (bytes : Slice U8) : List Nat := bytes.val.map (·.val)

def rustDecode (bytes : Slice U8) : Result (Option Ballot) := do
  let ballot ← Generated.transition.decode bytes
  pure (ballot.map ballotOf)

attribute [local simp] Generated.transition.VOTE
attribute [local simp] Slice.index_usize UScalar.eq_equiv UScalar.lt_equiv

theorem rust_decode_correct (bytes : Slice U8) :
    rustDecode bytes = .ok (decode (frameOf bytes)) := by
  unfold rustDecode frameOf
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨origin, _ | ⟨value, _ | ⟨extra, tail⟩⟩⟩⟩
  all_goals simp [Generated.transition.decode, h, bind_ok, Pure.pure, decode]
  by_cases tagOK : tag.val = 1
  · by_cases valid : 65 ≤ origin.val ∧ origin.val ≤ 90 ∧ value.val ≤ 1
    · have originLow : ¬ origin.val < 65 := by omega
      have originHigh : ¬ 90 < origin.val := by omega
      have invalidValue : ¬ 1 < value.val := by omega
      simp [tagOK, valid, originLow, originHigh, invalidValue, ballotOf]
    · have bad : origin.val < 65 ∨ 90 < origin.val ∨ 1 < value.val := by omega
      rcases bad with bad | bad | bad <;> simp [tagOK, valid, bad]
  · simp [tagOK]

theorem rust_accepts_correct (already : Bool) :
    Generated.transition.accepts already = .ok (accepts already) := by
  cases already <;> rfl

theorem rust_majority_correct (ones total : Usize) :
    Generated.transition.majority ones total = .ok (majority ones.val total.val) := by
  first
  | obtain ⟨half, divides, halfValue⟩ := UScalar.div_spec total (y := 2#usize) (by decide)
    change half.val = total.val / 2 at halfValue
    simp [Generated.transition.majority, divides, halfValue, majority]
    done
  | fail "Rust majority rule differs from the Lean specification"

private def encodedFrame (bytes : Aeneas.Std.Array U8 3#usize) : List Nat :=
  bytes.val.map (fun byte : U8 => byte.val)

theorem rust_encode_correct (ballot : RustBallot) :
    (do let bytes ← Generated.transition.encode ballot; pure (encodedFrame bytes)) =
      .ok (encode (ballotOf ballot)) := by
  cases vote : ballot.yes <;>
    simp [Generated.transition.encode, encodedFrame, encode, ballotOf, vote, Bool.toNat, Pure.pure,
      Array.make_val]

end Consensus
