import Init

namespace Aodv

structure Rank where
  seq : Nat
  hops : Nat
  deriving DecidableEq, Repr

def better (offered old : Rank) : Prop :=
  old.seq < offered.seq ∨ (offered.seq = old.seq ∧ offered.hops < old.hops)

instance (offered old : Rank) : Decidable (better offered old) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

def atLeast (current advertised : Rank) : Prop :=
  current = advertised ∨ better current advertised

def allows (node destination : Nat) (old : Option Rank) (offered : Rank) : Bool :=
  if node = destination then false
  else match old with
    | none => true
    | some current => decide (better offered current)

def extend (rank : Rank) : Rank := {rank with hops := rank.hops + 1}

def requestHops (node origin destination hops : Nat) : Option Nat :=
  if origin = node ∨ origin = destination ∨ 255 ≤ hops then none else some (hops + 1)

def replyHops (node origin destination hops : Nat) : Option Nat :=
  if destination = node ∨ destination = origin ∨ 255 ≤ hops then none else some (hops + 1)

theorem better_irrefl (a : Rank) : ¬ better a a := by
  unfold better
  omega

theorem better_trans {a b c : Rank} (ab : better a b) (bc : better b c) : better a c := by
  unfold better at *
  omega

theorem atLeast_trans {a b c : Rank} (ab : atLeast a b) (bc : atLeast b c) : atLeast a c := by
  rcases ab with rfl | ab
  · exact bc
  rcases bc with rfl | bc
  · exact .inr ab
  · exact .inr (better_trans ab bc)

theorem atLeast_better {a b c : Rank} (ab : atLeast a b) (bc : better b c) : better a c := by
  rcases ab with rfl | ab
  · exact bc
  · exact better_trans ab bc

theorem better_atLeast {a b c : Rank} (ab : better a b) (bc : atLeast b c) : better a c := by
  rcases bc with rfl | bc
  · exact ab
  · exact better_trans ab bc

theorem not_better_atLeast (offered old : Rank) (rejected : ¬ better offered old) :
    atLeast old offered := by
  cases old
  cases offered
  unfold better at rejected
  unfold atLeast better
  simp only [Rank.mk.injEq] at *
  omega

theorem better_extend (a : Rank) : better a (extend a) :=
  .inr ⟨rfl, Nat.lt_succ_self _⟩

theorem no_self_install (node : Nat) (old : Option Rank) (offered : Rank) :
    allows node node old offered = false := by
  simp [allows]

theorem allows_replace {node destination : Nat} {current offered : Rank}
    (accepted : allows node destination (some current) offered = true) : better offered current := by
  by_cases self : node = destination <;> simp_all [allows]

theorem rejects_keeps_better {node destination : Nat} {current offered : Rank}
    (other : node ≠ destination) (rejected : allows node destination (some current) offered = false) :
    atLeast current offered :=
  not_better_atLeast _ _ (by simpa [allows, other] using rejected)

theorem request_hops_exact {node origin destination hops next : Nat} :
    requestHops node origin destination hops = some next ↔
      origin ≠ node ∧ origin ≠ destination ∧ hops < 255 ∧ next = hops + 1 := by
  unfold requestHops
  by_cases guard : origin = node ∨ origin = destination ∨ 255 ≤ hops
  · simp [guard]
    omega
  · simp only [not_or] at guard
    simp [guard.1, guard.2.1, guard.2.2, Nat.not_le.mp guard.2.2, eq_comm]

theorem reply_hops_exact {node origin destination hops next : Nat} :
    replyHops node origin destination hops = some next ↔
      destination ≠ node ∧ destination ≠ origin ∧ hops < 255 ∧ next = hops + 1 := by
  unfold replyHops
  by_cases guard : destination = node ∨ destination = origin ∨ 255 ≤ hops
  · simp [guard]
    omega
  · simp only [not_or] at guard
    simp [guard.1, guard.2.1, guard.2.2, Nat.not_le.mp guard.2.2, eq_comm]

end Aodv
