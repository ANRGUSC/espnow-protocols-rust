import Consensus.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`Consensus.rust_decode_correct, `Consensus.rust_encode_correct,
      `Consensus.rust_accepts_correct, `Consensus.rust_majority_correct, `Consensus.majority_spec,
      `Consensus.tie_decides_false, `Consensus.rust_replay_correct, `Consensus.rust_latches_decision,
      `Consensus.rust_majority_at_deciding_timer, `Consensus.rust_forwards_once_per_origin,
      `Consensus.rust_same_authentic_votes_agree, `Consensus.isolated_nodes_can_disagree,
      `Consensus.recorded_ballot_retained, `Consensus.at_most_one_report,
      `Consensus.late_vote_does_not_change_tie_decision] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
