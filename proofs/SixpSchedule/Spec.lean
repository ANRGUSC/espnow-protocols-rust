import Std

namespace SixpSchedule

structure Cell where
  slot : Nat
  channel : Nat
  deriving DecidableEq, Repr

def sameCell (offer confirmed : Cell) : Prop :=
  offer.slot = confirmed.slot ∧ offer.channel = confirmed.channel

def valid (cell : Cell) : Prop := cell.slot < 32 ∧ cell.channel < 16

inductive Exchange : Option Cell → Option Cell → Prop where
  | start : Exchange none none
  | sendConfirmation (offered : Cell) : Exchange (some offered) none
  | receiveConfirmation {offered confirmed : Cell} :
      Exchange (some offered) none → sameCell offered confirmed →
      Exchange (some offered) (some confirmed)

end SixpSchedule
