import Std

namespace OrwForwarding

def eligible (previous rank : Nat) : Prop := rank < previous

inductive Path : Nat → Nat → Nat → Prop where
  | start (rank : Nat) : Path rank rank 0
  | extend {origin previous rank hops : Nat} :
      Path origin previous hops → eligible previous rank → Path origin rank (hops + 1)

end OrwForwarding
