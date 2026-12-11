import Std

namespace StabilizingRing

def nextRegister (bottom : Bool) (value read modulus : Nat) : Option Nat :=
  if modulus < 2 ∨ 256 < modulus ∨ modulus ≤ value ∨ modulus ≤ read then none
  else if bottom then
    if read = value then some (if value + 1 = modulus then 0 else value + 1) else none
  else if read ≠ value then some read else none

structure Ring where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  deriving DecidableEq

def moves (ring : Ring) : List Ring :=
  (if ring.c = ring.a then [{ ring with a := ring.a + 1 }] else []) ++
  (if ring.a ≠ ring.b then [{ ring with b := ring.a }] else []) ++
  (if ring.b ≠ ring.c then [{ ring with c := ring.b }] else [])

def legitimate (ring : Ring) : Bool := (moves ring).length == 1

def settlesWithin : Nat → Ring → Bool
  | 0, ring => legitimate ring
  | n + 1, ring => legitimate ring || (moves ring).all (settlesWithin n)

end StabilizingRing
