import Std

namespace SprayAndWait

def grantHalf (held : Nat) : Nat := held / 2

theorem split_keeps_total (held : Nat) :
    (held - grantHalf held) + grantHalf held = held := by
  have within : grantHalf held ≤ held := Nat.div_le_self _ _
  omega

end SprayAndWait
