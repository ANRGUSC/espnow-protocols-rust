import LeaderElection.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`LeaderElection.rust_decode_correct, `LeaderElection.rust_promotes_correct,
      `LeaderElection.rust_decide_correct, `LeaderElection.rust_encode_correct,
      `LeaderElection.decode_encode, `LeaderElection.invalid_frame_ignored,
      `LeaderElection.rust_replay_correct, `LeaderElection.rust_replay_maximum,
      `LeaderElection.rust_forwards_once_per_origin, `LeaderElection.rust_global_maximum_after_delivery,
      `LeaderElection.rust_same_authentic_origins_agree, `LeaderElection.equal_priority_uses_greater_origin,
      `LeaderElection.absent_deliveries_can_disagree] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
