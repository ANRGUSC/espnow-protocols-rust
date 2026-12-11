import Flooding.Encoding
import Flooding.Trace
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [`Flooding.wire_header_exact, `Flooding.rust_newer_correct,
      `Flooding.rust_decode_correct, `Flooding.rust_handle_frame_correct, `Flooding.rustFrame_correct,
      `Flooding.rust_trace_correct, `Flooding.rust_broadcast_bound,
      `Flooding.rust_maximum_version_history, `Flooding.rust_agreement,
      `Flooding.rust_reaches_delivered_version, `Flooding.rust_convergence_after_highest_delivery,
      `Flooding.Wire.decode_encode,
      `Flooding.Wire.frame_refines_advance, `Flooding.maximum_version_history,
      `Flooding.broadcast_bound, `Flooding.agreement, `Flooding.reaches_delivered_version,
      `Flooding.convergence_after_highest_delivery] do
    unless (← getEnv).contains theoremName do
      throwError "missing proof {theoremName}"
    let axioms ← collectAxioms theoremName
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{theoremName} uses unexpected axioms {unexpected}"
    logInfo m!"{theoremName}: {axioms.toList}"
