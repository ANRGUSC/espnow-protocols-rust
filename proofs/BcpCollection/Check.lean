import BcpCollection.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`BcpCollection.rust_improves_correct, `BcpCollection.updates_only_on_strict_improvement,
      `BcpCollection.scan_bounds, `BcpCollection.positive_choice_exists_iff, `BcpCollection.scan_retains_maximal_incumbent,
      `BcpCollection.move_preserves_conservation, `BcpCollection.rust_scan_correct,
      `BcpCollection.rust_eligible_maximum, `BcpCollection.rust_waits_iff_no_positive, `BcpCollection.rust_retains_maximal_incumbent,
      `BcpCollection.rust_modeled_flow_conserved] do
    unless (← getEnv).contains result do throwError "missing proof {result}"
    let unexpected := (← collectAxioms result).filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {(← collectAxioms result).toList}"
