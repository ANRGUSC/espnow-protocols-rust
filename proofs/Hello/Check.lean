import Hello.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`Hello.rust_start_delay_correct, `Hello.rust_repeat_delay_correct,
      `Hello.rust_wire_exact, `Hello.rust_payload_correct, `Hello.rust_terminator_correct,
      `Hello.rust_visible_correct, `Hello.visible_stops_at_first_nul, `Hello.visible_without_nul,
      `Hello.rust_history_correct, `Hello.rust_schedule_exact, `Hello.rust_receipt_provenance,
      `Hello.first_two_broadcasts, `Hello.serviced_timers_continue,
      `Hello.duplicated_delivery_can_report_twice, `Hello.timer_loss_can_stop_broadcasts] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
