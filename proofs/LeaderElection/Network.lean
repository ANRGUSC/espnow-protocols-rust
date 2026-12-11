import LeaderElection.Spec

namespace LeaderElection

structure Local where
  best : Candidate
  accepted : List Candidate
  deriving DecidableEq, Repr

def initial (own : Candidate) : Local := ⟨own, [own]⟩

def origins (node : Local) : List Nat :=
  node.accepted.map Candidate.origin

def seen (node : Local) (origin : Nat) : Bool :=
  Decidable.decide (origin ∈ origins node)

def receive (node : Local) (incoming : Candidate) : Local × List Candidate :=
  match decide (seen node incoming.origin) node.best incoming with
  | none => (node, [])
  | some promote =>
    (⟨if promote then incoming else node.best, incoming :: node.accepted⟩, [incoming])

def onFrame (node : Local) (bytes : List Nat) : Local × List Candidate :=
  match decode bytes with
  | some incoming => receive node incoming
  | none => (node, [])

def replay (node : Local) : List Candidate → Local × List Candidate
  | [] => (node, [])
  | incoming :: rest =>
    let first := receive node incoming
    let tail := replay first.1 rest
    (tail.1, first.2 ++ tail.2)

def Maximum (node : Local) : Prop :=
  node.best ∈ node.accepted ∧ ∀ candidate ∈ node.accepted, atMost candidate node.best

theorem initial_maximum (own : Candidate) : Maximum (initial own) := by
  refine ⟨by simp [initial], ?_⟩
  intro c member
  have same : c = own := by simpa [initial] using member
  subst c
  exact atMost_refl own

theorem receive_seen {node : Local} {incoming : Candidate}
    (already : incoming.origin ∈ origins node) : receive node incoming = (node, []) := by
  simp [receive, seen, decide, already]

theorem receive_fresh {node : Local} {incoming : Candidate}
    (fresh : incoming.origin ∉ origins node) :
    receive node incoming =
      (⟨if promotes node.best incoming then incoming else node.best, incoming :: node.accepted⟩,
        [incoming]) := by
  simp [receive, seen, decide, fresh]

theorem invalid_frame_ignored {node : Local} {bytes : List Nat} (malformed : decode bytes = none) :
    onFrame node bytes = (node, []) := by
  simp [onFrame, malformed]

theorem receive_maximum (node : Local) (incoming : Candidate)
    (before : Maximum node) : Maximum (receive node incoming).1 := by
  by_cases already : incoming.origin ∈ origins node
  · simpa [receive_seen already] using before
  · rw [receive_fresh already]
    cases result : promotes node.best incoming
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨List.mem_cons_of_mem _ before.1, ?_⟩
      intro c member
      rcases List.mem_cons.mp member with same | older
      · subst c
        exact no_promote_atMost result
      · exact before.2 c older
    · simp only [↓reduceIte]
      refine ⟨List.mem_cons_self, ?_⟩
      intro c member
      rcases List.mem_cons.mp member with same | older
      · subst c
        exact atMost_refl incoming
      · exact atMost_trans (before.2 c older) (promotes_atMost result)

theorem replay_maximum (node : Local) (inputs : List Candidate) (before : Maximum node) :
    Maximum (replay node inputs).1 := by
  induction inputs generalizing node with
  | nil => exact before
  | cons incoming rest ih =>
    exact ih (receive node incoming).1 (receive_maximum node incoming before)

theorem receive_origins (node : Local) (incoming : Candidate) (origin : Nat) :
    origin ∈ origins (receive node incoming).1 ↔
      origin = incoming.origin ∨ origin ∈ origins node := by
  by_cases already : incoming.origin ∈ origins node
  · rw [receive_seen already]
    constructor
    · exact Or.inr
    · rintro (rfl | prior)
      · exact already
      · exact prior
  · simp [receive_fresh already, origins]

theorem replay_origins (node : Local) (inputs : List Candidate) (origin : Nat) :
    origin ∈ origins (replay node inputs).1 ↔
      origin ∈ inputs.map Candidate.origin ∨ origin ∈ origins node := by
  induction inputs generalizing node with
  | nil => simp [replay]
  | cons incoming rest ih =>
    change origin ∈ origins (replay (receive node incoming).1 rest).1 ↔ _
    simp only [ih, receive_origins, List.map_cons, List.mem_cons]
    constructor <;> intro h
    · rcases h with fromTail | same | prior
      · exact .inl (.inr fromTail)
      · exact .inl (.inl same)
      · exact .inr prior
    · rcases h with ⟨same | fromTail⟩ | prior
      · exact .inr (.inl same)
      · exact .inl fromTail
      · exact .inr (.inr prior)

theorem receive_accepted (node : Local) (incoming : Candidate) :
    (receive node incoming).1.accepted = (receive node incoming).2.reverse ++ node.accepted := by
  by_cases already : incoming.origin ∈ origins node
  · simp [receive_seen already]
  · simp [receive_fresh already]

theorem replay_accepted (node : Local) (inputs : List Candidate) :
    (replay node inputs).1.accepted = (replay node inputs).2.reverse ++ node.accepted := by
  induction inputs generalizing node with
  | nil => simp [replay]
  | cons incoming rest ih =>
    simp only [replay, List.reverse_append]
    rw [ih, receive_accepted, List.append_assoc]

theorem receive_unique (node : Local) (incoming : Candidate) (unique : (origins node).Nodup) :
    (origins (receive node incoming).1).Nodup := by
  by_cases already : incoming.origin ∈ origins node
  · simpa [receive_seen already] using unique
  · rw [receive_fresh already]
    change (incoming.origin :: origins node).Nodup
    exact List.nodup_cons.mpr ⟨already, unique⟩

theorem replay_unique (node : Local) (inputs : List Candidate) (unique : (origins node).Nodup) :
    (origins (replay node inputs).1).Nodup := by
  induction inputs generalizing node with
  | nil => exact unique
  | cons incoming rest ih =>
    exact ih (receive node incoming).1 (receive_unique node incoming unique)

theorem forwards_once_per_origin (own : Candidate) (inputs : List Candidate) :
    ((replay (initial own) inputs).2.map Candidate.origin).Nodup := by
  have unique := replay_unique (initial own) inputs (by simp [origins, initial])
  rw [origins, replay_accepted, List.map_append, List.map_reverse, List.nodup_append] at unique
  exact (List.pairwise_reverse.mp unique.1).imp (fun h => Ne.symm h)

theorem receive_provenance (node : Local) (incoming accepted : Candidate)
    (present : accepted ∈ (receive node incoming).1.accepted) :
    accepted ∈ node.accepted ∨ accepted = incoming := by
  by_cases already : incoming.origin ∈ origins node
  · exact .inl (by simpa [receive_seen already] using present)
  · have acceptedHere : accepted = incoming ∨ accepted ∈ node.accepted := by
      simpa [receive_fresh already] using present
    exact acceptedHere.symm

theorem replay_provenance (node : Local) (inputs : List Candidate) (accepted : Candidate)
    (present : accepted ∈ (replay node inputs).1.accepted) :
    accepted ∈ node.accepted ∨ accepted ∈ inputs := by
  induction inputs generalizing node with
  | nil => exact .inl present
  | cons incoming rest ih =>
    rcases ih (receive node incoming).1 present with observed | tail
    · rcases receive_provenance node incoming accepted observed with first | same
      · exact .inl first
      · exact .inr (List.mem_cons.mpr (.inl same))
    · exact .inr (List.mem_cons_of_mem _ tail)

def Fixed (announced : Nat → Candidate) (node : Local) : Prop :=
  ∀ candidate ∈ node.accepted, candidate = announced candidate.origin

theorem replay_fixed (announced : Nat → Candidate) (node : Local) (inputs : List Candidate)
    (before : Fixed announced node)
    (authentic : ∀ candidate ∈ inputs, candidate = announced candidate.origin) :
    Fixed announced (replay node inputs).1 := by
  intro c accepted
  rcases replay_provenance node inputs c accepted with previous | delivered
  · exact before c previous
  · exact authentic c delivered

theorem same_candidates_agree {left right : Local} (lmax : Maximum left) (rmax : Maximum right)
    (matching : ∀ candidate, candidate ∈ left.accepted ↔ candidate ∈ right.accepted) :
    left.best = right.best :=
  atMost_antisymm (rmax.2 _ ((matching _).mp lmax.1)) (lmax.2 _ ((matching _).mpr rmax.1))

theorem same_origins_agree {announced : Nat → Candidate} {left right : Local}
    (lmax : Maximum left) (rmax : Maximum right)
    (lfix : Fixed announced left) (rfix : Fixed announced right)
    (matching : ∀ origin, origin ∈ origins left ↔ origin ∈ origins right) :
    left.best = right.best := by
  have forwards (a b : Local) (af : Fixed announced a) (bf : Fixed announced b)
      (same : ∀ origin, origin ∈ origins a → origin ∈ origins b) :
      ∀ candidate, candidate ∈ a.accepted → candidate ∈ b.accepted := by
    intro candidate accepted
    have here : candidate.origin ∈ origins a := List.mem_map_of_mem accepted
    obtain ⟨other, observed, sameOrigin⟩ := List.mem_map.mp (same _ here)
    have identical : candidate = other := by
      rw [af candidate accepted, bf other observed, sameOrigin]
    exact identical ▸ observed
  exact same_candidates_agree lmax rmax fun c =>
    ⟨forwards left right lfix rfix (fun origin => (matching origin).mp) c,
      forwards right left rfix lfix (fun origin => (matching origin).mpr) c⟩

theorem accepted_global_maximum {node : Local} {maximum : Candidate} (correct : Maximum node)
    (accepted : maximum ∈ node.accepted) (global : ∀ c ∈ node.accepted, atMost c maximum) :
    node.best = maximum :=
  atMost_antisymm (global _ correct.1) (correct.2 _ accepted)

theorem global_maximum_after_delivery (announced : Nat → Candidate) (own maximum : Candidate)
    (inputs : List Candidate) (ownFixed : own = announced own.origin)
    (maximumFixed : maximum = announced maximum.origin)
    (authentic : ∀ c ∈ inputs, c = announced c.origin)
    (delivered : maximum.origin ∈ inputs.map Candidate.origin ∨ maximum.origin = own.origin)
    (ownBound : atMost own maximum) (inputBound : ∀ c ∈ inputs, atMost c maximum) :
    (replay (initial own) inputs).1.best = maximum := by
  let node := (replay (initial own) inputs).1
  have initialFixed : Fixed announced (initial own) := by
    intro c member
    have same : c = own := by simpa [initial] using member
    subst c
    exact ownFixed
  have known : maximum.origin ∈ origins node :=
    (replay_origins _ _ _).mpr (by simpa [origins, initial] using delivered)
  obtain ⟨candidate, accepted, sameOrigin⟩ := List.mem_map.mp known
  have fixed := replay_fixed announced (initial own) inputs initialFixed authentic candidate accepted
  have same : candidate = maximum := fixed.trans (sameOrigin ▸ maximumFixed.symm)
  have maximumAccepted : maximum ∈ node.accepted := same ▸ accepted
  apply accepted_global_maximum (replay_maximum _ _ (initial_maximum own)) maximumAccepted
  intro c member
  rcases replay_provenance (initial own) inputs c member with fromOwn | fromNetwork
  · have same : c = own := by simpa [initial] using fromOwn
    subst c
    exact ownBound
  · exact inputBound c fromNetwork

theorem equal_priority_uses_greater_origin :
    (replay (initial ⟨65, 7⟩) [⟨66, 7⟩, ⟨65, 7⟩, ⟨66, 7⟩]).1.best = ⟨66, 7⟩ ∧
      (replay (initial ⟨65, 7⟩) [⟨66, 7⟩, ⟨65, 7⟩, ⟨66, 7⟩]).2 = [⟨66, 7⟩] := by
  decide

theorem absent_deliveries_can_disagree :
    (replay (initial ⟨65, 7⟩) []).1.best ≠ (replay (initial ⟨66, 7⟩) []).1.best := by
  decide

end LeaderElection
