import Std

namespace BeaconEtx

def inWindow (offset : Nat) : Bool := decide (offset < 20)

def expected (endSeq : Nat) : Nat := min 20 (endSeq + 1)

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
