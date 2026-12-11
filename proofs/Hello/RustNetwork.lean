import Hello.Local
import Hello.Network

open Aeneas Aeneas.Std

namespace Hello

def rustInitial : Result World := do
  let due ← rustStartDelay 65#u8
  pure ⟨due, [], []⟩

theorem rust_initial_correct : rustInitial = .ok initial := by
  simp [rustInitial, rust_start_delay_correct, initial, Pure.pure]

def rustFire (w : World) (node token : U8) (time : Nat) : Result World := do
  let delay ← rustRepeatDelay node token
  match delay with
  | none => pure w
  | some interval =>
    let bytes ← rustWire
    pure {w with due := some (time + interval), broadcasts := ⟨node.val, time, bytes⟩ :: w.broadcasts}

theorem rust_fire_correct (w : World) (node token : U8) (time : Nat) :
    rustFire w node token time = .ok (w.fire node.val token.val time) := by
  simp only [rustFire, rust_repeat_delay_correct, bind_ok, World.fire]
  cases repeatDelay node.val token.val <;> simp [rust_wire_exact, Pure.pure]

def rustDeliver (w : World) (packet : Broadcast) (recipient time : Nat) (bytes : Slice U8) :
    Result World := do
  let text ← rustVisible bytes
  match text with
  | some message =>
    pure {w with receptions := ⟨packet.sender, recipient, time, message⟩ :: w.receptions}
  | none => pure w

theorem rust_delivery_correct (w : World) (packet : Broadcast) (recipient time : Nat)
    (bytes : Slice U8) (matching : bytesOf bytes = packet.bytes) :
    rustDeliver w packet recipient time bytes = .ok (w.receive packet recipient time) := by
  simp only [rustDeliver, rust_visible_correct, matching, bind_ok, World.receive]
  cases (payload packet.bytes).map visible <;> simp [Pure.pure]

inductive RustReachable (link : Nat → Nat → Prop) : World → Prop
  | start {w : World} : rustInitial = .ok w → RustReachable link w
  | timer {w next : World} {time : Nat} :
      RustReachable link w → w.due = some time →
      rustFire w 65#u8 0#u8 time = .ok next → RustReachable link next
  | delivery {w next : World} {packet : Broadcast} {recipient time : Nat} {bytes : Slice U8} :
      RustReachable link w → packet ∈ w.broadcasts → link packet.sender recipient → packet.time ≤ time →
      bytesOf bytes = packet.bytes →
      rustDeliver w packet recipient time bytes = .ok next → RustReachable link next
  | loss {w : World} : RustReachable link w → RustReachable link w.dropTimer

theorem rust_history_correct {link : Nat → Nat → Prop} {w : World}
    (history : RustReachable link w) : Reachable link w := by
  induction history with
  | start ran =>
    rw [rust_initial_correct] at ran
    rw [← Result.ok_injective ran]
    exact .start
  | timer _ scheduled ran ih =>
    rw [rust_fire_correct] at ran
    rw [← Result.ok_injective ran]
    exact .timer ih scheduled
  | @delivery w next packet recipient time bytes _ sent connected elapsed matching ran ih =>
    rw [rust_delivery_correct w packet recipient time bytes matching] at ran
    rw [← Result.ok_injective ran]
    exact .delivery ih sent connected elapsed
  | loss _ ih => exact .loss ih

theorem rust_schedule_exact {link : Nat → Nat → Prop} {w : World} (history : RustReachable link w) :
    w.broadcasts = planned w.broadcasts.length ∧
      ∀ time, w.due = some time → time = sendTime w.broadcasts.length :=
  schedule_exact (rust_history_correct history)

theorem rust_receipt_provenance {link : Nat → Nat → Prop} {w : World}
    (history : RustReachable link w) {report : Reception} (observed : report ∈ w.receptions) :
    report.sender = 65 ∧ report.text = [104, 105] ∧ link report.sender report.recipient ∧
      ∃ packet ∈ w.broadcasts, packet.sender = report.sender ∧
        packet.bytes = wire ∧ packet.time ≤ report.time :=
  receipt_provenance (rust_history_correct history) observed

end Hello
