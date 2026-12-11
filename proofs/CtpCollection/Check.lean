import CtpCollection.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`CtpCollection.rust_decreasing_correct, `CtpCollection.path_decreases,
      `CtpCollection.fixed_snapshot_has_no_cycle, `CtpCollection.stale_snapshot_requires_repair,
      `CtpCollection.rust_path_correct, `CtpCollection.rust_path_strictly_decreases,
      `CtpCollection.rust_fixed_snapshot_has_no_cycle] do
    unless (← getEnv).contains result do throwError "missing proof {result}"
    let unexpected := (← collectAxioms result).filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {(← collectAxioms result).toList}"
