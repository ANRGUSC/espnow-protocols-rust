import Std

namespace PushSum

def split (value : Nat) : Nat × Nat := (value - value / 2, value / 2)

theorem split_conserves (value : Nat) : (split value).1 + (split value).2 = value := by
  simp only [split]
  have bound := Nat.div_le_self value 2
  omega

end PushSum
