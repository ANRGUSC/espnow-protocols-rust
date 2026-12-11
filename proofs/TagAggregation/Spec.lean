import Std

namespace TagAggregation

def admitsChild (openNow current waiting shape : Bool) : Bool :=
  openNow && current && waiting && shape

structure Aggregate where
  sum : Int
  count : Nat
  deriving DecidableEq

namespace Aggregate

def add (left right : Aggregate) : Aggregate := ⟨left.sum + right.sum, left.count + right.count⟩

theorem add_zero (x : Aggregate) : x.add ⟨0, 0⟩ = x := by
  cases x
  simp [add]

theorem add_comm (x y : Aggregate) : x.add y = y.add x := by
  cases x; cases y
  simp only [add]
  congr 1 <;> omega

theorem add_assoc (x y z : Aggregate) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z
  simp only [add]
  congr 1 <;> omega

end Aggregate

end TagAggregation
