import Std

namespace PagedDissemination

def full (mask size : Nat) : Bool :=
  if size = 1 then mask == 1 else if size = 2 then mask == 3
  else if size = 3 then mask == 7 else if size = 4 then mask == 15 else false

def pageReady (present count actual expected : Nat) : Bool := full present count && actual == expected

theorem page_ready_exact (present count actual expected : Nat) :
    pageReady present count actual expected = true ↔ full present count = true ∧ actual = expected := by
  simp [pageReady]

end PagedDissemination
