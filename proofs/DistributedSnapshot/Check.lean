import DistributedSnapshot.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`DistributedSnapshot.rust_records_crossing_correct,
      `DistributedSnapshot.channel_records_crossing_interval,
      `DistributedSnapshot.closed_retains,
      `DistributedSnapshot.unordered_marker_loses_crossing_message,
      `DistributedSnapshot.rust_history_refines,
      `DistributedSnapshot.rust_channel_records_crossing_interval] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
