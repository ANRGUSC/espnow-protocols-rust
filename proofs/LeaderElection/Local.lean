import LeaderElection.Generated.Funs
import LeaderElection.Spec

open Aeneas Aeneas.Std

namespace LeaderElection

abbrev RustCandidate := Generated.transition.Candidate

def candidateOf (candidate : RustCandidate) : Candidate :=
  ⟨candidate.origin.val, candidate.priority.val⟩

def frameOf (bytes : Slice U8) : List Nat := bytes.val.map (·.val)

def rustDecode (bytes : Slice U8) : Result (Option Candidate) := do
  let candidate ← Generated.transition.decode bytes
  pure (candidate.map candidateOf)

attribute [local simp] Generated.transition.CANDIDATE
attribute [local simp] Slice.index_usize UScalar.eq_equiv UScalar.lt_equiv

theorem rust_decode_correct (bytes : Slice U8) :
    rustDecode bytes = .ok (decode (frameOf bytes)) := by
  unfold rustDecode frameOf
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨origin, _ | ⟨priority, _ | ⟨extra, tail⟩⟩⟩⟩
  all_goals simp [Generated.transition.decode, h, bind_ok, Pure.pure, decode]
  by_cases tagOK : tag.val = 1
  · by_cases valid : Valid ⟨origin.val, priority.val⟩
    · have bounds : 65 ≤ origin.val ∧ origin.val ≤ 90 ∧ 1 ≤ priority.val ∧ priority.val ≤ 100 := valid
      have originLow : ¬ origin.val < 65 := by omega
      have originHigh : ¬ 90 < origin.val := by omega
      have priorityLow : priority.val ≠ 0 := by omega
      have priorityHigh : ¬ 100 < priority.val := by omega
      simp [tagOK, valid, originLow, originHigh, priorityLow, priorityHigh, candidateOf]
    · have bad : origin.val < 65 ∨ 90 < origin.val ∨ priority.val = 0 ∨ 100 < priority.val := by
        change ¬ (65 ≤ origin.val ∧ origin.val ≤ 90 ∧ 1 ≤ priority.val ∧ priority.val ≤ 100) at valid
        omega
      rcases bad with bad | bad | bad | bad <;> simp [tagOK, valid, bad] <;> simp [Valid]
  · simp [tagOK]

theorem rust_promotes_correct (best incoming : RustCandidate) :
    Generated.transition.promotes best incoming = .ok (promotes (candidateOf best) (candidateOf incoming)) := by
  first
  | by_cases rank : best.priority.val < incoming.priority.val
    · simp [Generated.transition.promotes, candidateOf, promotes, outranks, rank]
    · by_cases equal : incoming.priority.val = best.priority.val
      · by_cases origin : best.origin.val < incoming.origin.val <;>
          simp [Generated.transition.promotes, candidateOf, promotes, outranks, equal, origin]
      · have reverse : best.priority.val ≠ incoming.priority.val := Ne.symm equal
        simp [Generated.transition.promotes, candidateOf, promotes, outranks, rank, equal, reverse]
    done
  | fail "Rust leader ordering differs from the Lean specification"

theorem rust_decide_correct (seen : Bool) (best incoming : RustCandidate) :
    Generated.transition.decide seen best incoming =
      .ok (decide seen (candidateOf best) (candidateOf incoming)) := by
  cases seen <;> simp [Generated.transition.decide, decide, rust_promotes_correct]

private def encodedFrame (bytes : Aeneas.Std.Array U8 3#usize) : List Nat :=
  bytes.val.map (fun byte : U8 => byte.val)

theorem rust_encode_correct (candidate : RustCandidate) :
    (do let bytes ← Generated.transition.encode candidate; pure (encodedFrame bytes)) =
      .ok (encode (candidateOf candidate)) := by
  simp [Generated.transition.encode, encodedFrame, encode, candidateOf, Pure.pure, Array.make_val]

end LeaderElection
