import OrwForwarding.Spec

namespace OrwForwarding

theorem path_rank_budget {origin rank hops : Nat} (path : Path origin rank hops) :
    rank + hops ≤ origin := by
  induction path with
  | start => simp
  | extend path progress ih =>
    unfold eligible at progress
    omega

theorem positive_chain_cannot_return {origin hops : Nat}
    (path : Path origin origin hops) : hops = 0 := by
  have budget := path_rank_budget path
  omega

end OrwForwarding
