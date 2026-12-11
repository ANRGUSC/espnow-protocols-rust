import Std

namespace DistributedSnapshot

def recordsCrossing (recording closed : Bool) : Bool := recording && !closed

structure Channel where
  recording : Bool := false
  closed : Bool := false
  recorded : List Nat := []
  deriving DecidableEq

inductive Event where
  | capture
  | marker
  | receipt (value : Nat)

def apply : Channel → Event → Channel
  | channel, .capture => { channel with recording := true }
  | channel, .marker => { channel with recording := true, closed := true }
  | channel, .receipt value =>
    if recordsCrossing channel.recording channel.closed then
      { channel with recorded := channel.recorded ++ [value] }
    else channel

end DistributedSnapshot
