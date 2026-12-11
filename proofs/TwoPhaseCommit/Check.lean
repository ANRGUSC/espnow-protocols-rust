import TwoPhaseCommit.RustNetwork
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`TwoPhaseCommit.rust_decode_correct, `TwoPhaseCommit.rust_finish_correct,
      `TwoPhaseCommit.rust_frame_correct, `TwoPhaseCommit.rust_timer_correct,
      `TwoPhaseCommit.rust_prepare_frame_exact, `TwoPhaseCommit.rust_vote_frame_exact,
      `TwoPhaseCommit.rust_decision_frame_exact, `TwoPhaseCommit.record_vote_slots,
      `TwoPhaseCommit.duplicate_vote_ignored, `TwoPhaseCommit.receive_decision_latched,
      `TwoPhaseCommit.rust_trace_correct, `TwoPhaseCommit.rust_agreement,
      `TwoPhaseCommit.rust_commit_requires_all_yes] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
