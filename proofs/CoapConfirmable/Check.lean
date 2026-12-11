import CoapConfirmable.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`CoapConfirmable.rust_first_effect_correct,
      `CoapConfirmable.rust_effect_once,
      `CoapConfirmable.rust_replay_correct,
      `CoapConfirmable.effect_once,
      `CoapConfirmable.retained_entry_blocks_effect,
      `CoapConfirmable.lost_ack_retry_has_effect_once,
      `CoapConfirmable.full_cache_keeps_no_effect] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
