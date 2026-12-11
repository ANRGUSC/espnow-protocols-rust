import Aodv.Spec

namespace Aodv

structure Route where
  next : Nat
  rank : Rank
  deriving DecidableEq, Repr

/-- The rank refers to the request's origin or the reply's destination. -/
structure Advertisement where
  sender : Nat
  destination : Nat
  rank : Rank
  deriving DecidableEq, Repr

structure World where
  route : Nat → Nat → Option Route
  sent : List Advertisement

def initial : World := ⟨fun _ _ => none, []⟩

def Advertisement.route (message : Advertisement) : Route :=
  ⟨message.sender, extend message.rank⟩

def Advertisement.relay (message : Advertisement) (node : Nat) : Advertisement :=
  ⟨node, message.destination, extend message.rank⟩

def World.write (w : World) (node destination : Nat) (route : Route) : World :=
  {w with route := fun a b => if a = node ∧ b = destination then some route else w.route a b}

def World.learn (w : World) (node : Nat) (message : Advertisement) : World :=
  if allows node message.destination ((w.route node message.destination).map Route.rank) message.route.rank
  then w.write node message.destination message.route
  else w

def World.publish (w : World) (message : Advertisement) : World :=
  {w with sent := message :: w.sent}

/-- Each delivery names an earlier send; retaining the history allows repeated
and out-of-order deliveries. The model permits any subset of the sends to be
delivered and abstracts away topology and the finite request cache. -/
inductive Reachable : World → Prop
  | start : Reachable initial
  | receive {w : World} {node : Nat} {message : Advertisement} :
      Reachable w → message ∈ w.sent → node ≠ message.sender →
      Reachable (w.learn node message)
  | originate {w : World} {node seq : Nat} :
      Reachable w → Reachable (w.publish ⟨node, node, ⟨seq, 0⟩⟩)
  | cached {w : World} {node destination : Nat} {route : Route} :
      Reachable w → w.route node destination = some route →
      Reachable (w.publish ⟨node, destination, route.rank⟩)
  | relay {w : World} {node : Nat} {message : Advertisement} :
      Reachable w → message ∈ w.sent → node ≠ message.sender → node ≠ message.destination →
      Reachable ((w.learn node message).publish (message.relay node))

def Backed (w : World) (message : Advertisement) : Prop :=
  (message.sender = message.destination ∧ message.rank.hops = 0) ∨
    ∃ route, w.route message.sender message.destination = some route ∧ atLeast route.rank message.rank

def Ranked (w : World) : Prop :=
  ∀ {node destination route}, w.route node destination = some route →
    node ≠ destination ∧ node ≠ route.next ∧
      (route.next = destination ∨
        ∃ nextRoute, w.route route.next destination = some nextRoute ∧ better nextRoute.rank route.rank)

def Sound (w : World) : Prop :=
  Ranked w ∧ ∀ message ∈ w.sent, Backed w message

private theorem write_route_here (w : World) (node dest : Nat) (route : Route) :
    (w.write node dest route).route node dest = some route := by
  simp [World.write]

private theorem write_route_else (w : World) (node dest a b : Nat) (route : Route)
    (elsewhere : ¬ (a = node ∧ b = dest)) :
    (w.write node dest route).route a b = w.route a b := by
  simp [World.write, elsewhere]

theorem learn_retains_rank (w : World) (node : Nat) (message : Advertisement)
    {a b : Nat} {old : Route} (previous : w.route a b = some old) :
    ∃ new, (w.learn node message).route a b = some new ∧ atLeast new.rank old.rank := by
  unfold World.learn
  split
  · rename_i installed
    by_cases here : a = node ∧ b = message.destination
    · rcases here with ⟨rfl, rfl⟩
      refine ⟨message.route, write_route_here _ _ _ _, .inr ?_⟩
      exact allows_replace (by simpa [previous] using installed)
    · exact ⟨old, (write_route_else _ _ _ _ _ _ here).trans previous, .inl rfl⟩
  · exact ⟨old, previous, .inl rfl⟩

/-- Even if the incoming rank loses the installation comparison, the receiver's
retained rank is good enough to back its forwarded advertisement. -/
theorem learned_rank_backs_relay (w : World) (node : Nat) (message : Advertisement)
    (notRoot : node ≠ message.destination) :
    Backed (w.learn node message) (message.relay node) := by
  unfold Backed World.learn
  apply Or.inr
  split
  · exact ⟨message.route, write_route_here _ _ _ _, .inl rfl⟩
  · rename_i rejected
    cases before : w.route node message.destination with
    | none => simp [allows, notRoot, before] at rejected
    | some old =>
      refine ⟨old, before, rejects_keeps_better notRoot ?_⟩
      have denied : allows node message.destination (some old.rank) (extend message.rank) ≠ true := by
        simpa [before, Advertisement.route] using rejected
      cases allowed : allows node message.destination (some old.rank) (extend message.rank)
      · exact allowed
      · exact (denied allowed).elim

private theorem learn_retains_backing (w : World) (node : Nat) (message other : Advertisement)
    (backing : Backed w other) : Backed (w.learn node message) other := by
  rcases backing with root | ⟨route, present, rank⟩
  · exact .inl root
  · obtain ⟨new, updated, improvement⟩ := learn_retains_rank w node message present
    exact .inr ⟨new, updated, atLeast_trans improvement rank⟩

private theorem learns_ranked (w : World) (node : Nat) (message : Advertisement)
    (ranked : Ranked w) (authentic : Backed w message) (neighbor : node ≠ message.sender) :
    Ranked (w.learn node message) := by
  unfold Ranked
  intro a b route current
  by_cases here : a = node ∧ b = message.destination
  · obtain ⟨sameNode, sameDestination⟩ := here
    subst a
    subst b
    unfold World.learn at current
    split at current
    · rename_i installed
      have notRoot : node ≠ message.destination := by
        intro self
        simp [self, no_self_install] at installed
      have routeEq : route = message.route := by simpa [World.write, eq_comm] using current
      subst route
      refine ⟨notRoot, neighbor, ?_⟩
      rcases authentic with root | ⟨senderRoute, present, backing⟩
      · exact .inl root.1
      · refine .inr ⟨senderRoute, ?_, atLeast_better backing (better_extend _)⟩
        change (w.learn node message).route message.sender message.destination = some senderRoute
        have senior : message.sender ≠ node := Ne.symm neighbor
        simpa [World.learn, installed, World.write, senior] using present
    · rename_i rejected
      obtain ⟨notRoot, notSelf, root | ⟨next, present, improvement⟩⟩ := ranked current
      · exact ⟨notRoot, notSelf, .inl root⟩
      · exact ⟨notRoot, notSelf, .inr ⟨next, by simpa [World.learn, rejected] using present, improvement⟩⟩
  · have previous : w.route a b = some route := by
      unfold World.learn at current
      split at current
      · simpa [World.write, here] using current
      · exact current
    obtain ⟨notRoot, notSelf, root | ⟨next, present, improvement⟩⟩ := ranked previous
    · exact ⟨notRoot, notSelf, .inl root⟩
    · obtain ⟨new, updated, newer⟩ := learn_retains_rank w node message present
      exact ⟨notRoot, notSelf, .inr ⟨new, updated, atLeast_better newer improvement⟩⟩

private theorem sound_learn {w : World} (sound : Sound w) {node : Nat} {message : Advertisement}
    (received : message ∈ w.sent) (neighbor : node ≠ message.sender) :
    Sound (w.learn node message) := by
  refine ⟨learns_ranked w node message sound.1 (sound.2 message received) neighbor, ?_⟩
  intro other sent
  have before : other ∈ w.sent := by
    unfold World.learn at sent
    split at sent <;> exact sent
  exact learn_retains_backing w node message other (sound.2 other before)

private theorem sound_publish {w : World} (sound : Sound w) {message : Advertisement}
    (backed : Backed w message) : Sound (w.publish message) := by
  refine ⟨sound.1, ?_⟩
  intro other sent
  simp only [World.publish, List.mem_cons] at sent
  rcases sent with rfl | prior
  · exact backed
  · exact sound.2 other prior

theorem reachable_sound {w : World} (history : Reachable w) : Sound w := by
  induction history with
  | start =>
    constructor
    · intro node destination route impossible
      contradiction
    · intro message impossible
      contradiction
  | receive _ received neighbor ih => exact sound_learn ih received neighbor
  | originate _ ih => exact sound_publish ih (.inl ⟨rfl, rfl⟩)
  | cached _ present ih => exact sound_publish ih (.inr ⟨_, present, .inl rfl⟩)
  | relay _ received neighbor notRoot ih =>
    exact sound_publish (sound_learn ih received neighbor) (learned_rank_backs_relay _ _ _ notRoot)

theorem reachable_ranked {w : World} (history : Reachable w) : Ranked w :=
  (reachable_sound history).1

theorem reachable_advertisement_backed {w : World} (history : Reachable w)
    {message : Advertisement} (sent : message ∈ w.sent) : Backed w message :=
  (reachable_sound history).2 message sent

/-- One or more next-hop edges for a single destination in one table snapshot. -/
inductive Path (w : World) (destination : Nat) : Nat → Nat → Prop
  | edge {a : Nat} {route : Route} : w.route a destination = some route →
      Path w destination a route.next
  | step {a b : Nat} {route : Route} : w.route a destination = some route →
      Path w destination route.next b → Path w destination a b

theorem path_starts_with_route {w : World} {destination a b : Nat} (path : Path w destination a b) :
    ∃ route, w.route a destination = some route := by
  cases path with
  | edge present | step present _ => exact ⟨_, present⟩

theorem ranked_path_improves {w : World} (ranked : Ranked w) {destination a b : Nat}
    (path : Path w destination a b) {first last : Route}
    (fromRoute : w.route a destination = some first) (toRoute : w.route b destination = some last) :
    better last.rank first.rank := by
  induction path generalizing first last with
  | edge present =>
    have same := Option.some.inj (present.symm.trans fromRoute)
    cases same
    rcases (ranked present).2.2 with root | ⟨candidate, existing, strictly⟩
    · have selfRoute := root ▸ toRoute
      exact ((ranked selfRoute).1 rfl).elim
    · have same := Option.some.inj (existing.symm.trans toRoute)
      cases same
      exact strictly
  | step present suffix ih =>
    have same := Option.some.inj (present.symm.trans fromRoute)
    cases same
    obtain ⟨middle, presentMiddle⟩ := path_starts_with_route suffix
    rcases (ranked present).2.2 with root | ⟨candidate, existing, strictly⟩
    · have selfRoute := root ▸ presentMiddle
      exact ((ranked selfRoute).1 rfl).elim
    · have same := Option.some.inj (existing.symm.trans presentMiddle)
      cases same
      exact better_trans (ih existing toRoute) strictly

theorem reachable_loop_free {w : World} (history : Reachable w) (destination node : Nat) :
    ¬ Path w destination node node := by
  intro cycle
  obtain ⟨route, installed⟩ := path_starts_with_route cycle
  exact better_irrefl route.rank (ranked_path_improves (reachable_ranked history) cycle installed installed)

private def lineRoot : Advertisement := ⟨68, 68, ⟨1, 0⟩⟩
private def lineSent : World := initial.publish lineRoot
private def lineRelayed : World := (lineSent.learn 66 lineRoot).publish (lineRoot.relay 66)
private def lineDelivered : World := lineRelayed.learn 65 (lineRoot.relay 66)

theorem line_delivers_a_two_hop_route :
    ∃ w, Reachable w ∧ w.route 65 68 = some ⟨66, ⟨1, 2⟩⟩ ∧
      w.route 66 68 = some ⟨68, ⟨1, 1⟩⟩ ∧ Path w 68 65 68 := by
  have sent : Reachable lineSent := .originate .start
  have relayed : Reachable lineRelayed := .relay sent (by decide) (by decide) (by decide)
  have arrived : Reachable lineDelivered := .receive relayed (by decide) (by decide)
  have first : lineDelivered.route 65 68 = some ⟨66, ⟨1, 2⟩⟩ := rfl
  have last : lineDelivered.route 66 68 = some ⟨68, ⟨1, 1⟩⟩ := rfl
  exact ⟨lineDelivered, arrived, first, last, .step first (.edge last)⟩

theorem loss_can_leave_route_absent :
    ∃ w, Reachable w ∧ Advertisement.mk 68 68 ⟨1, 0⟩ ∈ w.sent ∧ w.route 65 68 = none :=
  ⟨lineSent, .originate .start, by decide, rfl⟩

end Aodv
