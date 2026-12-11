import Consensus.Spec

namespace Consensus

structure Local where
  ballots : List Ballot
  decision : Option Bool
  deriving DecidableEq, Repr

def initial (own : Ballot) : Local := ⟨[own], none⟩

def origins (node : Local) : List Nat := node.ballots.map Ballot.origin

def seen (node : Local) (origin : Nat) : Bool := decide (origin ∈ origins node)

def ones (ballots : List Ballot) : Nat := (ballots.filter Ballot.yes).length

def tally (node : Local) : Bool := majority (ones node.ballots) node.ballots.length

inductive Action where
  | forward (ballot : Ballot)
  | report (yes : Bool)
  deriving DecidableEq, Repr

def receive (node : Local) (ballot : Ballot) : Local × List Action :=
  if accepts (seen node ballot.origin) then
    ({node with ballots := ballot :: node.ballots}, [.forward ballot])
  else (node, [])

def decide (node : Local) : Local × List Action :=
  match node.decision with
  | none => ({node with decision := some (tally node)}, [.report (tally node)])
  | some _ => (node, [])

inductive Event where
  | receive (ballot : Ballot)
  | decide
  deriving DecidableEq, Repr

def step (node : Local) : Event → Local × List Action
  | .receive ballot => receive node ballot
  | .decide => decide node

def replay (node : Local) : List Event → Local × List Action
  | [] => (node, [])
  | event :: rest =>
    let first := step node event
    let tail := replay first.1 rest
    (tail.1, first.2 ++ tail.2)

def forwarded (actions : List Action) : List Ballot :=
  actions.filterMap fun action => match action with
    | .forward ballot => some ballot
    | .report _ => none

def reportValues (actions : List Action) : List Bool :=
  actions.filterMap fun action => match action with
    | .forward _ => none
    | .report yes => some yes

theorem reportValues_append (first last : List Action) :
    reportValues (first ++ last) = reportValues first ++ reportValues last := by
  simp [reportValues, List.filterMap_append]

theorem receive_seen {node : Local} {ballot : Ballot}
    (already : ballot.origin ∈ origins node) : receive node ballot = (node, []) := by
  simp [receive, accepts, seen, already]

theorem receive_fresh {node : Local} {ballot : Ballot}
    (fresh : ballot.origin ∉ origins node) :
    receive node ballot =
      ({node with ballots := ballot :: node.ballots}, [.forward ballot]) := by
  simp [receive, accepts, seen, fresh]

theorem receive_preserves_decision (node : Local) (ballot : Ballot) :
    (receive node ballot).1.decision = node.decision := by
  unfold receive
  split <;> rfl

theorem decide_open (node : Local) (openDecision : node.decision = none) :
    decide node = ({node with decision := some (tally node)}, [.report (tally node)]) := by
  simp [decide, openDecision]

theorem decide_latched (node : Local) (yes : Bool) (latched : node.decision = some yes) :
    decide node = (node, []) := by
  simp [decide, latched]

theorem step_decision_retained (node : Local) (event : Event) {yes : Bool}
    (latched : node.decision = some yes) : (step node event).1.decision = some yes := by
  cases event with
  | receive ballot => exact (receive_preserves_decision node ballot).trans latched
  | decide => simp [step, decide_latched node yes latched, latched]

theorem replay_decision_retained (node : Local) (events : List Event) {yes : Bool}
    (latched : node.decision = some yes) : (replay node events).1.decision = some yes := by
  induction events generalizing node with
  | nil => exact latched
  | cons event rest ih => exact ih _ (step_decision_retained node event latched)

private theorem receive_reports_none (node : Local) (ballot : Ballot) :
    reportValues (receive node ballot).2 = [] := by
  unfold receive
  split <;> rfl

theorem decided_replay_has_no_reports (node : Local) (events : List Event) {yes : Bool}
    (latched : node.decision = some yes) : reportValues (replay node events).2 = [] := by
  induction events generalizing node with
  | nil => rfl
  | cons event rest ih =>
    have tail := ih (step node event).1 (step_decision_retained node event latched)
    have first : reportValues (step node event).2 = [] := by
      cases event with
      | receive ballot => exact receive_reports_none node ballot
      | decide => simp [step, decide_latched node yes latched, reportValues]
    change reportValues ((step node event).2 ++ (replay (step node event).1 rest).2) = []
    simp [reportValues_append, first, tail]

theorem at_most_one_report (node : Local) (events : List Event) :
    (reportValues (replay node events).2).length ≤ 1 := by
  induction events generalizing node with
  | nil => simp [replay, reportValues]
  | cons event rest ih =>
    cases event with
    | receive ballot =>
      have tail := ih (receive node ballot).1
      have first := receive_reports_none node ballot
      change (reportValues ((receive node ballot).2 ++ (replay (receive node ballot).1 rest).2)).length ≤ 1
      simpa [reportValues_append, first] using tail
    | decide =>
      cases already : node.decision with
      | some yes => simp [decided_replay_has_no_reports node (.decide :: rest) already]
      | none =>
        have after := decided_replay_has_no_reports
          {node with decision := some (tally node)} rest rfl
        change (reportValues ((decide node).2 ++ (replay (decide node).1 rest).2)).length ≤ 1
        rw [decide_open node already]
        rw [reportValues_append, after]
        simp [reportValues]

theorem replay_append_state (node : Local) (before after : List Event) :
    (replay node (before ++ after)).1 = (replay (replay node before).1 after).1 := by
  induction before generalizing node with
  | nil => rfl
  | cons event rest ih => exact ih (step node event).1

theorem majority_at_deciding_timer (node : Local) (before after : List Event)
    (openDecision : (replay node before).1.decision = none) :
    (replay node (before ++ Event.decide :: after)).1.decision =
      some (tally (replay node before).1) := by
  rw [replay_append_state]
  change (replay (decide (replay node before).1).1 after).1.decision = _
  apply replay_decision_retained
  rw [decide_open _ openDecision]

theorem decision_origin (node : Local) (events : List Event) (outcome : Bool)
    (openDecision : node.decision = none) (decided : (replay node events).1.decision = some outcome) :
    ∃ before after, events = before ++ Event.decide :: after ∧
      (replay node before).1.decision = none ∧ outcome = tally (replay node before).1 := by
  induction events generalizing node with
  | nil => simp [replay, openDecision] at decided
  | cons event rest ih =>
    cases event with
    | receive ballot =>
      have nextOpen := (receive_preserves_decision node ballot).trans openDecision
      obtain ⟨before, after, shape, openLater, exactTally⟩ :=
        ih (receive node ballot).1 nextOpen decided
      exact ⟨Event.receive ballot :: before, after, by simp [shape], openLater, exactTally⟩
    | decide =>
      have exactTally := majority_at_deciding_timer node [] rest openDecision
      exact ⟨[], rest, rfl, openDecision, Option.some.inj (decided.symm.trans exactTally)⟩

private theorem step_ballots (node : Local) (event : Event) :
    (step node event).1.ballots = (forwarded (step node event).2).reverse ++ node.ballots := by
  cases event with
  | decide => simp only [step, decide]; split <;> rfl
  | receive ballot =>
    by_cases already : ballot.origin ∈ origins node
    · simp [step, receive_seen already, forwarded]
    · simp [step, receive_fresh already, forwarded]

theorem replay_ballots (node : Local) (events : List Event) :
    (replay node events).1.ballots = (forwarded (replay node events).2).reverse ++ node.ballots := by
  induction events generalizing node with
  | nil => rfl
  | cons event rest ih =>
    simp only [replay, forwarded, List.filterMap_append, List.reverse_append]
    exact (ih (step node event).1).trans (by simp [step_ballots, forwarded, List.append_assoc])

private theorem step_unique_origins (node : Local) (event : Event) (unique : (origins node).Nodup) :
    (origins (step node event).1).Nodup := by
  cases event with
  | decide => cases decision : node.decision <;> simpa [step, decide, decision, origins] using unique
  | receive ballot =>
    by_cases already : ballot.origin ∈ origins node
    · simpa [step, receive_seen already] using unique
    · simp [step, receive_fresh already, origins, origins] at already ⊢
      exact ⟨already, unique⟩

theorem replay_unique_origins (node : Local) (events : List Event) (unique : (origins node).Nodup) :
    (origins (replay node events).1).Nodup := by
  induction events generalizing node with
  | nil => exact unique
  | cons event rest ih => exact ih _ (step_unique_origins node event unique)

private theorem same_origin_in_unique_list {ballots : List Ballot} {a b : Ballot}
    (unique : (ballots.map Ballot.origin).Nodup)
    (presentA : a ∈ ballots) (presentB : b ∈ ballots) (same : a.origin = b.origin) : a = b := by
  induction ballots with
  | nil => simp at presentA
  | cons ballot rest ih =>
    have ⟨first, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp presentA with rfl | inA <;>
      rcases List.mem_cons.mp presentB with rfl | inB
    · rfl
    · exact False.elim (first (same ▸ List.mem_map_of_mem inB))
    · exact False.elim (first (same ▸ List.mem_map_of_mem inA))
    · exact ih tail inA inB

theorem recorded_ballot_retained (node : Local) (events : List Event) {before after : Ballot}
    (unique : (origins node).Nodup) (recorded : before ∈ node.ballots)
    (observed : after ∈ (replay node events).1.ballots) (same : before.origin = after.origin) :
    before = after := by
  have persists : before ∈ (replay node events).1.ballots := by
    rw [replay_ballots]
    exact List.mem_append_right _ recorded
  exact same_origin_in_unique_list (replay_unique_origins node events unique) persists observed same

theorem forwards_once_per_origin (own : Ballot) (events : List Event) :
    ((forwarded (replay (initial own) events).2).map Ballot.origin).Nodup := by
  have unique := replay_unique_origins (initial own) events (by simp [origins, initial])
  rw [origins, replay_ballots, List.map_append, List.map_reverse, List.nodup_append] at unique
  exact (List.pairwise_reverse.mp unique.1).imp (fun h => Ne.symm h)

def Fixed (announced : Nat → Bool) (node : Local) : Prop :=
  ∀ ballot ∈ node.ballots, ballot.yes = announced ballot.origin

private theorem step_fixed (announced : Nat → Bool) (node : Local) (event : Event)
    (before : Fixed announced node)
    (authentic : ∀ ballot, event = .receive ballot → ballot.yes = announced ballot.origin) :
    Fixed announced (step node event).1 := by
  cases event with
  | decide => cases decision : node.decision <;> simpa [step, decide, decision, Fixed] using before
  | receive incoming =>
    by_cases already : incoming.origin ∈ origins node
    · simpa [step, receive_seen already] using before
    · simp only [step, receive_fresh already, Fixed, List.mem_cons]
      rintro ballot (rfl | member)
      · exact authentic _ rfl
      · exact before ballot member

theorem replay_fixed (announced : Nat → Bool) (node : Local) (events : List Event)
    (before : Fixed announced node)
    (authentic : ∀ ballot, Event.receive ballot ∈ events → ballot.yes = announced ballot.origin) :
    Fixed announced (replay node events).1 := by
  induction events generalizing node with
  | nil => exact before
  | cons event rest ih =>
    apply ih
    · exact step_fixed _ _ _ before (fun ballot same => authentic ballot (same ▸ List.mem_cons_self))
    · exact fun ballot member => authentic ballot (List.mem_cons_of_mem _ member)

private theorem ballot_nodup (node : Local) (unique : (origins node).Nodup) :
    node.ballots.Nodup := by
  rw [origins, List.Nodup, List.pairwise_map] at unique
  exact unique.imp (fun different same => different (congrArg Ballot.origin same))

theorem same_authentic_origins_tally {announced : Nat → Bool} {left right : Local}
    (leftFixed : Fixed announced left) (rightFixed : Fixed announced right)
    (leftUnique : (origins left).Nodup) (rightUnique : (origins right).Nodup)
    (same : ∀ origin, origin ∈ origins left ↔ origin ∈ origins right) :
    tally left = tally right := by
  have transfers (a b : Local) (aFixed : Fixed announced a) (bFixed : Fixed announced b)
      (originsIncluded : ∀ origin, origin ∈ origins a → origin ∈ origins b) :
      ∀ ballot ∈ a.ballots, ballot ∈ b.ballots := by
    intro ballot member
    obtain ⟨other, observed, sameOrigin⟩ :=
      List.mem_map.mp (originsIncluded _ (List.mem_map_of_mem member))
    have sameValue := (bFixed other observed).trans
      ((congrArg announced sameOrigin).trans (aFixed ballot member).symm)
    cases ballot
    cases other
    simp_all
  have ballotsPerm : left.ballots.Perm right.ballots :=
    (List.perm_ext_iff_of_nodup (ballot_nodup left leftUnique) (ballot_nodup right rightUnique)).mpr
      fun ballot => ⟨transfers left right leftFixed rightFixed (fun origin => (same origin).mp) ballot,
        transfers right left rightFixed leftFixed (fun origin => (same origin).mpr) ballot⟩
  simp only [tally, ones, ballotsPerm.length_eq, (ballotsPerm.filter _).length_eq]

theorem same_authentic_origins_decide_agree {announced : Nat → Bool} {left right : Local}
    (leftFixed : Fixed announced left) (rightFixed : Fixed announced right)
    (leftUnique : (origins left).Nodup) (rightUnique : (origins right).Nodup)
    (same : ∀ origin, origin ∈ origins left ↔ origin ∈ origins right)
    (leftOpen : left.decision = none) (rightOpen : right.decision = none)
    (leftAfter rightAfter : List Event) :
    (replay left (.decide :: leftAfter)).1.decision = (replay right (.decide :: rightAfter)).1.decision := by
  rw [show Event.decide :: leftAfter = [] ++ Event.decide :: leftAfter from rfl,
    show Event.decide :: rightAfter = [] ++ Event.decide :: rightAfter from rfl,
    majority_at_deciding_timer left [] leftAfter leftOpen,
    majority_at_deciding_timer right [] rightAfter rightOpen]
  exact congrArg some (same_authentic_origins_tally leftFixed rightFixed leftUnique rightUnique same)

theorem histories_with_same_authentic_votes_agree (announced : Nat → Bool)
    (leftOwn rightOwn : Ballot) (leftBefore rightBefore leftAfter rightAfter : List Event)
    (leftOwnFixed : leftOwn.yes = announced leftOwn.origin)
    (rightOwnFixed : rightOwn.yes = announced rightOwn.origin)
    (leftAuthentic : ∀ ballot, Event.receive ballot ∈ leftBefore → ballot.yes = announced ballot.origin)
    (rightAuthentic : ∀ ballot, Event.receive ballot ∈ rightBefore → ballot.yes = announced ballot.origin)
    (leftOpen : (replay (initial leftOwn) leftBefore).1.decision = none)
    (rightOpen : (replay (initial rightOwn) rightBefore).1.decision = none)
    (same : ∀ origin, origin ∈ origins (replay (initial leftOwn) leftBefore).1 ↔
      origin ∈ origins (replay (initial rightOwn) rightBefore).1) :
    (replay (initial leftOwn) (leftBefore ++ .decide :: leftAfter)).1.decision =
      (replay (initial rightOwn) (rightBefore ++ .decide :: rightAfter)).1.decision := by
  rw [replay_append_state, replay_append_state]
  have seed (own : Ballot) (authentic : own.yes = announced own.origin) : Fixed announced (initial own) := by
    intro ballot member
    have same : ballot = own := by simpa [initial] using member
    simpa [same] using authentic
  exact same_authentic_origins_decide_agree
    (replay_fixed announced (initial leftOwn) leftBefore (seed leftOwn leftOwnFixed) leftAuthentic)
    (replay_fixed announced (initial rightOwn) rightBefore (seed rightOwn rightOwnFixed) rightAuthentic)
    (replay_unique_origins (initial leftOwn) leftBefore (by simp [initial, origins]))
    (replay_unique_origins (initial rightOwn) rightBefore (by simp [initial, origins]))
    same leftOpen rightOpen leftAfter rightAfter

theorem isolated_nodes_can_disagree :
    (replay (initial ⟨65, true⟩) [.decide]).1.decision = some true ∧
      (replay (initial ⟨66, false⟩) [.decide]).1.decision = some false := by
  decide

theorem late_vote_does_not_change_tie_decision :
    let result := replay (initial ⟨65, false⟩) [.receive ⟨66, true⟩, .decide, .receive ⟨67, true⟩]
    result.1.decision = some false ∧ tally result.1 = true := by
  decide

end Consensus
