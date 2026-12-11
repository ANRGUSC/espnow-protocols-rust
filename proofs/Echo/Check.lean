import Echo.RustNetwork
import Echo.Examples
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [`Echo.rust_receive_correct, `Echo.rust_starts_correct,
      `Echo.rust_finishes_correct, `Echo.rust_explore_frame_exact, `Echo.rust_echo_frame_exact,
      `Echo.rust_reject_frame_exact, `Echo.rust_reception_step_correct,
      `Echo.rust_parent_explore_ignored, `Echo.rust_replay_correct,
      `Echo.rust_replay_terminal_at_most_once, `Echo.rust_replay_joined_parent,
      `Echo.Trace.consumed_peer_never_pending, `Echo.Trace.trace_completed_is_silent,
      `Echo.Provenance.first_join_provenance, `Echo.Provenance.send_provenance,
      `Echo.Causal.parent_cause, `Echo.Execution.complete_iff, `Echo.Execution.reply_unique,
      `Echo.rust_authentic_refines, `Echo.rust_log_valid, `Echo.rust_network_parent_acyclic,
      `Echo.rust_network_joined_has_root, `Echo.rust_network_recorded_child,
      `Echo.rust_network_child_set_sound, `Echo.Execution.final_child_iff,
      `Echo.rust_network_root_completion_sound, `Echo.rust_network_delivery_completes,
      `Echo.rust_network_report_sound, `Echo.Execution.observed_report_is_root,
      `Echo.rust_network_serviced_completes, `Echo.Delivery.serviced_delivery_closed,
      `Echo.Examples.delivered_pair_completes, `Echo.Examples.lost_reply_waits,
      `Echo.Network.parent_acyclic, `Echo.Network.joined_has_root,
      `Echo.Network.recorded_child_sound, `Echo.Network.completed_parent_records_child,
      `Echo.Network.root_completion_sound, `Echo.Network.delivery_closed_completes_component,
      `Echo.Network.lost_reply_counterexample, `Echo.Network.delivered_reply_positive_example] do
    unless (← getEnv).contains theoremName do
      throwError "missing proof {theoremName}"
    let axioms ← collectAxioms theoremName
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{theoremName} uses unexpected axioms {unexpected}"
    logInfo m!"{theoremName}: {axioms.toList}"
