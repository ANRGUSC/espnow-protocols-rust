import TwoPhaseCommit.Local
import TwoPhaseCommit.Network

open Aeneas Aeneas.Std

namespace TwoPhaseCommit

/-- Each step is evaluated by the extracted Rust transition. An authentic
delivery bears the sender, recipient and encoded bytes of an earlier request. -/
inductive RustReachable (consent : Nat → Bool) : World → Prop
  | start : RustReachable consent initial
  | timer {w : World} {id token : U8} {out : TwoPhaseCommit.State × TwoPhaseCommit.Plan} :
      RustReachable consent w →
      observe (Generated.transition.on_timer id (rustState (w.nodes id.val)) token) = .ok out →
      RustReachable consent (w.apply id.val out)
  | receipt {w : World} {sender id : U8} {bytes : Slice U8} {frame : TwoPhaseCommit.Frame}
      {out : TwoPhaseCommit.State × TwoPhaseCommit.Plan} :
      RustReachable consent w →
      Message.mk sender.val id.val frame ∈ w.sent →
      bytesOf bytes = encode frame →
      observe (Generated.transition.on_frame id (consent id.val) (rustState (w.nodes id.val)) sender bytes) = .ok out →
      RustReachable consent (w.apply id.val out)

theorem rust_trace_correct {consent : Nat → Bool} {w : World}
    (history : RustReachable consent w) : Reachable consent w := by
  induction history with
  | start => exact .start
  | @timer w id token out _ ran ih =>
    rw [rust_timer_correct, state_roundtrip] at ran
    have result := Result.ok_injective ran
    rw [← result]
    exact Reachable.timer (node := id.val) (token := token.val) ih
  | @receipt w sender id bytes frame out _ sent encoded ran ih =>
    rw [rust_frame_correct, state_roundtrip, encoded, onFrame, decode_encode] at ran
    have result := Result.ok_injective ran
    rw [← result]
    exact Reachable.receipt (message := ⟨sender.val, id.val, frame⟩) ih sent

theorem rust_agreement {consent : Nat → Bool} {w : World} (history : RustReachable consent w)
    {a b : Nat} {left right : Bool} (one : (w.nodes a).decision = some left)
    (two : (w.nodes b).decision = some right) : left = right :=
  agreement (rust_trace_correct history) one two

theorem rust_commit_requires_all_yes {consent : Nat → Bool} {w : World}
    (history : RustReachable consent w) {id : Nat} (commit : (w.nodes id).decision = some true)
    (peer : Nat) (configured : participant peer) :
    voteAt (w.nodes 67) peer = some true ∧ consent peer = true :=
  commit_requires_all_yes (rust_trace_correct history) commit peer configured

theorem rust_serviced_transaction_finishes {consent : Nat → Bool} {w : World}
    (history : RustReachable consent w)
    (votes : ∀ peer, participant peer → VoteArrived consent w peer)
    (decisions : ∀ yes, (w.nodes 67).decision = some yes → ∀ peer,
      participant peer → DecisionArrived consent w peer yes) :
    ∃ yes, (w.nodes 67).decision = some yes ∧
      ∀ peer, participant peer → (w.nodes peer).decision = some yes :=
  serviced_transaction_finishes (rust_trace_correct history) votes decisions

end TwoPhaseCommit
