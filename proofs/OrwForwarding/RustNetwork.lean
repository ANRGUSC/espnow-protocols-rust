import OrwForwarding.Local
import OrwForwarding.Network

open Aeneas Aeneas.Std

namespace OrwForwarding

inductive RustPath : U16 → U16 → Nat → Prop where
  | start (rank : U16) : RustPath rank rank 0
  | extend {origin previous rank : U16} {hops : Nat} :
      RustPath origin previous hops →
      Generated.transition.forward_eligible previous rank = .ok true →
      RustPath origin rank (hops + 1)

theorem rust_path_refines {origin rank : U16} {hops : Nat}
    (trace : RustPath origin rank hops) : Path origin.val rank.val hops := by
  induction trace with
  | start => exact .start _
  | extend prior result ih =>
    rw [rust_forward_eligible_correct] at result
    exact .extend ih (by simpa [eligible] using result)

theorem rust_path_rank_budget {origin rank : U16} {hops : Nat}
    (trace : RustPath origin rank hops) : rank.val + hops ≤ origin.val :=
  path_rank_budget (rust_path_refines trace)

theorem rust_positive_chain_cannot_return {rank : U16} {hops : Nat}
    (trace : RustPath rank rank hops) : hops = 0 :=
  positive_chain_cannot_return (rust_path_refines trace)

end OrwForwarding
