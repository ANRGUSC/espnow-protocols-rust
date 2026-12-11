import Consensus.Local
import Consensus.Network

open Aeneas Aeneas.Std

namespace Consensus

def rustReceive (node : Local) (incoming : RustBallot) : Result (Local × List Action) := do
  let ballot := ballotOf incoming
  let fresh ← Generated.transition.accepts (seen node ballot.origin)
  if fresh then
    pure ({node with ballots := ballot :: node.ballots}, [.forward ballot])
  else pure (node, [])

theorem rust_receive_correct (node : Local) (incoming : RustBallot) :
    rustReceive node incoming = .ok (receive node (ballotOf incoming)) := by
  simp [rustReceive, rust_accepts_correct, receive, Pure.pure] <;> split <;> rfl

def rustDecide (node : Local) (yesCount total : Usize) : Result (Local × List Action) := do
  let openDecision ← Generated.transition.accepts node.decision.isSome
  if openDecision then
    let vote ← Generated.transition.majority yesCount total
    pure ({node with decision := some vote}, [.report vote])
  else pure (node, [])

theorem rust_decide_correct (node : Local) (yesCount total : Usize)
    (countYes : yesCount.val = ones node.ballots) (countTotal : total.val = node.ballots.length) :
    rustDecide node yesCount total = .ok (decide node) := by
  cases result : node.decision <;>
    simp [rustDecide, rust_accepts_correct, rust_majority_correct, accepts, result, decide,
      tally, countYes, countTotal, Pure.pure]

/-- A receive history and its timer events, with each local choice returned by
the extracted Rust decision. Leaf counts are the counts supplied by the event
wrapper. Invalid frames produce no receive transition. -/
inductive RustReplay : Local → List Event → Local → List Action → Prop
  | done (node : Local) : RustReplay node [] node []
  | receive {node next final : Local} {incoming : RustBallot} {bytes : Slice U8}
      {events : List Event} {actions suffix : List Action} :
      rustDecode bytes = .ok (some (ballotOf incoming)) →
      rustReceive node incoming = .ok (next, actions) →
      RustReplay next events final suffix →
      RustReplay node (Event.receive (ballotOf incoming) :: events) final (actions ++ suffix)
  | decision {node next final : Local} {yesCount total : Usize}
      {events : List Event} {actions suffix : List Action} :
      yesCount.val = ones node.ballots →
      total.val = node.ballots.length →
      rustDecide node yesCount total = .ok (next, actions) →
      RustReplay next events final suffix →
      RustReplay node (Event.decide :: events) final (actions ++ suffix)

theorem rust_replay_correct {node final : Local} {events : List Event} {actions : List Action}
    (history : RustReplay node events final actions) : replay node events = (final, actions) := by
  induction history with
  | done => rfl
  | receive _ ran _ ih =>
    rw [rust_receive_correct] at ran
    simp [replay, step, Result.ok_injective ran, ih]
  | decision yesCount total ran _ ih =>
    rw [rust_decide_correct _ _ _ yesCount total] at ran
    simp [replay, step, Result.ok_injective ran, ih]

theorem rust_latches_decision {node final : Local} {events : List Event} {actions : List Action}
    (history : RustReplay node events final actions) {outcome : Bool}
    (latched : node.decision = some outcome) : final.decision = some outcome := by
  simpa [rust_replay_correct history] using replay_decision_retained node events latched

theorem rust_majority_at_deciding_timer (node : Local) (before after : List Event)
    {final : Local} {actions : List Action} (history : RustReplay node (before ++ Event.decide :: after) final actions)
    (openDecision : (replay node before).1.decision = none) :
    final.decision = some (tally (replay node before).1) := by
  simpa [rust_replay_correct history] using majority_at_deciding_timer node before after openDecision

theorem rust_forwards_once_per_origin (own : Ballot) {final : Local} {events : List Event}
    {actions : List Action} (history : RustReplay (initial own) events final actions) :
    ((forwarded actions).map Ballot.origin).Nodup := by
  simpa [rust_replay_correct history] using forwards_once_per_origin own events

theorem rust_same_authentic_votes_agree (announced : Nat → Bool)
    (leftOwn rightOwn : Ballot) (leftBefore rightBefore leftAfter rightAfter : List Event)
    {left right : Local} {leftActions rightActions : List Action}
    (leftTrace : RustReplay (initial leftOwn) (leftBefore ++ .decide :: leftAfter) left leftActions)
    (rightTrace : RustReplay (initial rightOwn) (rightBefore ++ .decide :: rightAfter) right rightActions)
    (leftOwnFixed : leftOwn.yes = announced leftOwn.origin)
    (rightOwnFixed : rightOwn.yes = announced rightOwn.origin)
    (leftAuthentic : ∀ ballot, Event.receive ballot ∈ leftBefore → ballot.yes = announced ballot.origin)
    (rightAuthentic : ∀ ballot, Event.receive ballot ∈ rightBefore → ballot.yes = announced ballot.origin)
    (leftOpen : (replay (initial leftOwn) leftBefore).1.decision = none)
    (rightOpen : (replay (initial rightOwn) rightBefore).1.decision = none)
    (same : ∀ origin, origin ∈ origins (replay (initial leftOwn) leftBefore).1 ↔
      origin ∈ origins (replay (initial rightOwn) rightBefore).1) :
    left.decision = right.decision := by
  simpa [rust_replay_correct leftTrace, rust_replay_correct rightTrace] using
    histories_with_same_authentic_votes_agree announced leftOwn rightOwn leftBefore rightBefore
      leftAfter rightAfter leftOwnFixed rightOwnFixed leftAuthentic rightAuthentic leftOpen rightOpen same

end Consensus
