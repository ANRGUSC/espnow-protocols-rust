import Flooding.Network
import Flooding.Spec

namespace Flooding.Wire

def Snapshot.toModel (snapshot : Snapshot) : Flooding.Snapshot (List UInt8) :=
  ⟨snapshot.version.toNat, snapshot.value⟩

def applyDecision (current : Option Snapshot) (decision : Option (Snapshot × List UInt8)) :
    Option Snapshot × Option (Snapshot × List UInt8) :=
  match decision with
  | none => (current, none)
  | some accepted => (some accepted.1, some accepted)

def applyFrame (current : Option Snapshot) (frame : List UInt8) :
    Option Snapshot × Option (Snapshot × List UInt8) :=
  applyDecision current (handle (current.map Snapshot.version) frame)

theorem frame_refines_advance (current : Option Snapshot) (frame : List UInt8) :
    ((applyFrame current frame).1.map Snapshot.toModel,
      (applyFrame current frame).2.map (fun accepted => accepted.1.toModel)) =
    Flooding.advance (current.map Snapshot.toModel) ((decode frame).map Snapshot.toModel) := by
  cases hdecode : decode frame with
  | none => simp [applyFrame, applyDecision, handle, hdecode, Flooding.advance]
  | some incoming =>
    cases current with
    | none => simp [applyFrame, applyDecision, handle, hdecode, Flooding.advance, newer]
    | some previous =>
      by_cases hnew : previous.version.toNat < incoming.version.toNat <;>
        simp [applyFrame, applyDecision, handle, hdecode, Flooding.advance, newer,
          Snapshot.toModel, hnew]

end Flooding.Wire
