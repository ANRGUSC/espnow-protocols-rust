import Std

namespace BeaconEtx

def inWindow (offset : Nat) : Bool := decide (offset < 20)

def expected (endSeq : Nat) : Nat := min 20 (endSeq + 1)

def validRatio (received sent : Nat) : Prop := 0 < received ∧ received ≤ sent ∧ sent ≤ 20

instance (received sent : Nat) : Decidable (validRatio received sent) := inferInstanceAs <| Decidable (0 < received ∧ received ≤ sent ∧ sent ≤ 20)

def directionCost (received sent : Nat) : Option Nat :=
  if validRatio received sent then some ((100 * sent + received - 1) / received) else none

def ackCost (receivedIn sentIn receivedOut sentOut : Nat) : Option Nat :=
  if validRatio receivedIn sentIn ∧ validRatio receivedOut sentOut then
    some ((100 * (sentIn * sentOut) + receivedIn * receivedOut - 1) / (receivedIn * receivedOut))
  else none

structure Probe where
  sender : Nat
  epoch : Nat
  sequence : Nat
  deriving DecidableEq, Repr

/-- Each probe in the finite observation log represents an authentic receive;
absence from the log may represent loss, delay, or unserved delivery. -/
def observed (log : List Probe) (sender epoch endSeq : Nat) : List Nat :=
  (List.range (expected endSeq)).filter fun offset =>
    inWindow offset && log.contains ⟨sender, epoch, endSeq - offset⟩

end BeaconEtx
