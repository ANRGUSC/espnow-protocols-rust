import Hello.Generated.Funs
import Hello.Spec

open Aeneas Aeneas.Std

namespace Hello

open Generated.transition

attribute [local simp] BROADCASTER HELLO SEND
attribute [local simp] Slice.index_usize UScalar.eq_equiv UScalar.lt_equiv

def bytesOf (bytes : Slice U8) : List Nat := bytes.val.map (·.val)

private def delayOf (result : Result (Option U32)) : Result (Option Nat) := do
  let delay ← result
  pure (delay.map fun n => n.val)

def rustStartDelay (id : U8) : Result (Option Nat) :=
  delayOf (Generated.transition.start_delay id)

def rustRepeatDelay (id token : U8) : Result (Option Nat) :=
  delayOf (Generated.transition.repeat_delay id token)

theorem rust_start_delay_correct (id : U8) :
    rustStartDelay id = .ok (startDelay id.val) := by
  by_cases h : id.val = 65 <;>
    simp [rustStartDelay, Generated.transition.start_delay, delayOf, startDelay, h, Pure.pure]

theorem rust_repeat_delay_correct (id token : U8) :
    rustRepeatDelay id token = .ok (repeatDelay id.val token.val) := by
  first
  | by_cases root : id.val = 65 <;> by_cases send : token.val = 0 <;>
      simp [rustRepeatDelay, Generated.transition.repeat_delay, delayOf, repeatDelay, root, send, Pure.pure]
    done
  | fail "Rust Hello timer differs from the Lean specification"

private def bytesOfPacket (bytes : Aeneas.Std.Array U8 17#usize) : List Nat :=
  bytes.val.map (fun n : U8 => n.val)

def rustWire : Result (List Nat) := do
  let packet ← Generated.transition.packet
  pure (bytesOfPacket packet)

theorem rust_wire_exact : rustWire = .ok wire := by
  simp [rustWire, Generated.transition.packet, bytesOfPacket, wire, List.replicate, Pure.pure, Array.make_val]

def rustPayload (bytes : Slice U8) : Result (Option (List Nat)) := do
  let body ← Generated.transition.payload bytes
  pure (body.map bytesOf)

theorem rust_payload_correct (bytes : Slice U8) :
    rustPayload bytes = .ok (payload (bytesOf bytes)) := by
  unfold rustPayload bytesOf
  generalize h : bytes.val = raw
  cases raw with
  | nil => simp [Generated.transition.payload, h, payload, Pure.pure]
  | cons tag body =>
    by_cases size : body.length = 16
    · by_cases kind : tag.val = 1 <;>
        simp [Generated.transition.payload, h, size, kind, payload, Pure.pure,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.drop, lift, bytesOf]
    · have wrong : body.length + 1 ≠ 17 := by omega
      simp [Generated.transition.payload, h, size, wrong, payload, Pure.pure]

theorem rust_terminator_correct (byte : U8) :
    Generated.transition.terminator byte = .ok (terminator byte.val) := by
  cases ends : terminator byte.val with
  | true =>
    simp [Generated.transition.terminator, (terminator_spec _).mp ends]
  | false =>
    have nonzero : byte.val ≠ 0 := by
      intro zero
      have trueEnd := (terminator_spec _).mpr zero
      simp [ends] at trueEnd
    simp [Generated.transition.terminator, nonzero]

def rustVisible (bytes : Slice U8) : Result (Option (List Nat)) := do
  let body ← rustPayload bytes
  pure (body.map visible)

theorem rust_visible_correct (bytes : Slice U8) :
    rustVisible bytes = .ok ((payload (bytesOf bytes)).map visible) := by
  simp [rustVisible, rust_payload_correct, Pure.pure]

end Hello
