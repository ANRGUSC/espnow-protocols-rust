import LeaderElection.Local
import LeaderElection.Network

open Aeneas Aeneas.Std

namespace LeaderElection

def rustReceive (node : Local) (best incoming : RustCandidate) : Result (Local × List Candidate) := do
  let candidate := candidateOf incoming
  let decision ← Generated.transition.decide (seen node candidate.origin) best incoming
  match decision with
  | none => pure (node, [])
  | some promote =>
    pure (⟨if promote then candidate else node.best, candidate :: node.accepted⟩, [candidate])

theorem rust_receive_correct (node : Local) (best incoming : RustCandidate)
    (sameBest : candidateOf best = node.best) :
    rustReceive node best incoming = .ok (receive node (candidateOf incoming)) := by
  simp only [rustReceive, rust_decide_correct, sameBest, bind_ok, receive]
  cases decide (seen node (candidateOf incoming).origin) node.best (candidateOf incoming) <;> rfl

/-- A local receive history with transitions evaluated by the extracted Rust
decoder and ranking decision. Malformed frames have no transition or request. -/
inductive RustReplay : Local → List Candidate → Local → List Candidate → Prop
  | done (node : Local) : RustReplay node [] node []
  | receipt {node next final : Local} {bytes : Slice U8} {best incoming : RustCandidate}
      {inputs forwards suffix : List Candidate} :
      rustDecode bytes = .ok (some (candidateOf incoming)) →
      candidateOf best = node.best →
      rustReceive node best incoming = .ok (next, forwards) →
      RustReplay next inputs final suffix →
      RustReplay node (candidateOf incoming :: inputs) final (forwards ++ suffix)
  | malformed {node final : Local} {bytes : Slice U8} {inputs forwards : List Candidate} :
      rustDecode bytes = .ok none → RustReplay node inputs final forwards →
      RustReplay node inputs final forwards

theorem rust_replay_correct {node final : Local} {inputs forwards : List Candidate}
    (history : RustReplay node inputs final forwards) :
    replay node inputs = (final, forwards) := by
  induction history with
  | done => rfl
  | receipt _ same ran _ ih =>
    rw [rust_receive_correct _ _ _ same] at ran
    simp [replay, Result.ok_injective ran, ih]
  | malformed _ _ ih => exact ih

theorem rust_replay_maximum (own : Candidate) {final : Local} {inputs forwards : List Candidate}
    (history : RustReplay (initial own) inputs final forwards) : Maximum final := by
  simpa [rust_replay_correct history] using replay_maximum (initial own) inputs (initial_maximum own)

theorem rust_forwards_once_per_origin (own : Candidate) {final : Local} {inputs forwards : List Candidate}
    (history : RustReplay (initial own) inputs final forwards) : (forwards.map Candidate.origin).Nodup := by
  simpa [rust_replay_correct history] using forwards_once_per_origin own inputs

theorem rust_global_maximum_after_delivery (announced : Nat → Candidate) (own maximum : Candidate)
    {final : Local} {inputs forwards : List Candidate}
    (history : RustReplay (initial own) inputs final forwards)
    (ownFixed : own = announced own.origin) (maximumFixed : maximum = announced maximum.origin)
    (authentic : ∀ c ∈ inputs, c = announced c.origin)
    (delivered : maximum.origin ∈ inputs.map Candidate.origin ∨ maximum.origin = own.origin)
    (ownBound : atMost own maximum) (inputBound : ∀ c ∈ inputs, atMost c maximum) :
    final.best = maximum := by
  simpa [rust_replay_correct history] using
    global_maximum_after_delivery announced own maximum inputs ownFixed maximumFixed
      authentic delivered ownBound inputBound

theorem rust_same_authentic_origins_agree (announced : Nat → Candidate) (ownLeft ownRight : Candidate)
    {left right : Local} {leftInputs rightInputs leftForwards rightForwards : List Candidate}
    (leftTrace : RustReplay (initial ownLeft) leftInputs left leftForwards)
    (rightTrace : RustReplay (initial ownRight) rightInputs right rightForwards)
    (ownLeftFixed : ownLeft = announced ownLeft.origin) (ownRightFixed : ownRight = announced ownRight.origin)
    (leftAuthentic : ∀ c ∈ leftInputs, c = announced c.origin)
    (rightAuthentic : ∀ c ∈ rightInputs, c = announced c.origin)
    (same : ∀ origin, origin ∈ origins left ↔ origin ∈ origins right) : left.best = right.best := by
  have seed (own : Candidate) (fixed : own = announced own.origin) : Fixed announced (initial own) := by
    intro c member
    have eq : c = own := by simpa [initial] using member
    simpa [eq] using fixed
  have leftFixed : Fixed announced left := by
    simpa [rust_replay_correct leftTrace] using
      replay_fixed announced (initial ownLeft) leftInputs (seed ownLeft ownLeftFixed) leftAuthentic
  have rightFixed : Fixed announced right := by
    simpa [rust_replay_correct rightTrace] using
      replay_fixed announced (initial ownRight) rightInputs (seed ownRight ownRightFixed) rightAuthentic
  exact same_origins_agree (rust_replay_maximum _ leftTrace) (rust_replay_maximum _ rightTrace)
    leftFixed rightFixed same

end LeaderElection
