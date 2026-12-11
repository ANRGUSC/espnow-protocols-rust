import DistributedSnapshot.Local
import DistributedSnapshot.Network

open Aeneas Aeneas.Std

namespace DistributedSnapshot

inductive RustStep : Channel → Event → Channel → Prop where
  | capture (channel : Channel) : RustStep channel .capture { channel with recording := true }
  | marker (channel : Channel) : RustStep channel .marker { channel with recording := true, closed := true }
  | receipt (channel : Channel) (value : Nat) (record : Bool)
      (ok : Generated.transition.records_crossing channel.recording channel.closed = .ok record) :
      RustStep channel (.receipt value)
        (if record then { channel with recorded := channel.recorded ++ [value] } else channel)

theorem rust_step_refines (step : RustStep channel event next) : next = apply channel event := by
  cases step with
  | capture => rfl
  | marker => rfl
  | receipt channel value record ran =>
      rw [rust_records_crossing_correct] at ran
      rw [← Result.ok_injective ran]
      rfl

inductive RustHistory : Channel → List Event → Channel → Prop where
  | nil (initial : Channel) : RustHistory initial [] initial
  | cons : RustStep initial event middle → RustHistory middle tail final → RustHistory initial (event :: tail) final

theorem rust_history_refines (history : RustHistory initial events final) : final = run initial events := by
  induction history with
  | nil => rfl
  | cons step _ ih => simpa [run, rust_step_refines step] using ih

theorem rust_channel_records_crossing_interval (before crossing after : List Nat) {final : Channel}
    (history : RustHistory {} (receipts before ++ [.capture] ++ receipts crossing ++ [.marker] ++ receipts after) final) :
    final.recorded = crossing := by
  rw [rust_history_refines history]
  exact channel_records_crossing_interval before crossing after

end DistributedSnapshot
