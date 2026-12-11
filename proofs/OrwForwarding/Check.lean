import OrwForwarding.RustNetwork
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`OrwForwarding.rust_forward_eligible_correct,
      `OrwForwarding.path_rank_budget, `OrwForwarding.positive_chain_cannot_return,
      `OrwForwarding.rust_path_refines, `OrwForwarding.rust_path_rank_budget,
      `OrwForwarding.rust_positive_chain_cannot_return] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    unless (axioms.filter (fun axiomName => !allowed.contains axiomName)).isEmpty do
      throwError "{result} uses unexpected axioms {axioms.toList}"
