import DistributedSnapshot.Spec

namespace DistributedSnapshot

def run (initial : Channel) (events : List Event) : Channel := events.foldl apply initial

def receipts (messages : List Nat) : List Event := messages.map .receipt

theorem open_records_exactly (channel : Channel) (messages : List Nat)
    (recording : channel.recording = true) (openChannel : channel.closed = false) :
    run channel (receipts messages) = { channel with recorded := channel.recorded ++ messages } := by
  induction messages generalizing channel with
  | nil => simp [run, receipts]
  | cons message tail ih =>
      simp only [run, receipts, List.map_cons, List.foldl_cons]
      have next := ih (apply channel (.receipt message)) (by simp [apply, recordsCrossing, recording, openChannel])
        (by simp [apply, recordsCrossing, recording, openChannel])
      simpa [run, receipts, apply, recordsCrossing, recording, openChannel, List.append_assoc] using next

theorem closed_retains (channel : Channel) (events : List Event) (closed : channel.closed = true) :
    (run channel events).recorded = channel.recorded := by
  induction events generalizing channel with
  | nil => rfl
  | cons event tail ih =>
      have after : (apply channel event).closed = true := by cases event <;> simp [apply, recordsCrossing, closed]
      have value : (apply channel event).recorded = channel.recorded := by cases event <;> simp [apply, recordsCrossing, closed]
      exact (ih _ after).trans value

theorem channel_records_crossing_interval (before crossing after : List Nat) :
    (run {} (receipts before ++ [.capture] ++ receipts crossing ++ [.marker] ++ receipts after)).recorded = crossing := by
  have idle : ∀ messages, run {} (receipts messages) = {} := by
    intro messages
    induction messages with
    | nil => rfl
    | cons message tail ih => simpa [run, receipts, apply, recordsCrossing] using ih
  have openTrace := open_records_exactly { recording := true } crossing rfl rfl
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
  simp [idle, apply, openTrace]
  exact closed_retains _ _ rfl

theorem unordered_marker_loses_crossing_message :
    (run {} [.capture, .marker, .receipt 77]).recorded = [] := by decide

end DistributedSnapshot
