import BeaconEtx.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`BeaconEtx.rust_window_correct, `BeaconEtx.distinct_count_bounded,
      `BeaconEtx.observation_attribution, `BeaconEtx.duplicates_do_not_change_observations,
      `BeaconEtx.ack_cost_is_reciprocal, `BeaconEtx.asymmetric_window_example,
      `BeaconEtx.rust_observed_correct, `BeaconEtx.rust_snapshot_sound] do
    unless (← getEnv).contains result do throwError "missing proof {result}"
    let unexpected := (← collectAxioms result).filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {(← collectAxioms result).toList}"
