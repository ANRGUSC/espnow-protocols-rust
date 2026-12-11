import Std

namespace CtpCollection

def decreasing (sender receiver : Nat) : Bool := decide (receiver < sender ∧ sender ≤ 60000)

inductive Path (rank : Nat → Nat) : Nat → Nat → Prop
  | edge {start finish : Nat} : decreasing (rank start) (rank finish) = true → Path rank start finish
  | extend {start next finish : Nat} :
      decreasing (rank start) (rank next) = true → Path rank next finish → Path rank start finish

end CtpCollection
