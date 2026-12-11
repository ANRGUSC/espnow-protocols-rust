import Hello.Spec

namespace Hello

structure Broadcast where
  sender : Nat
  time : Nat
  bytes : List Nat
  deriving DecidableEq, Repr

structure Reception where
  sender : Nat
  recipient : Nat
  time : Nat
  text : List Nat
  deriving DecidableEq, Repr

/-- Histories are stored newest first. A pending timer is A's current one-shot timer. -/
structure World where
  due : Option Nat
  broadcasts : List Broadcast
  receptions : List Reception
  deriving DecidableEq, Repr

def initial : World := ⟨startDelay 65, [], []⟩

def World.fire (w : World) (node token time : Nat) : World :=
  match repeatDelay node token with
  | some interval =>
    {w with due := some (time + interval), broadcasts := ⟨node, time, wire⟩ :: w.broadcasts}
  | none => w

def World.receive (w : World) (broadcast : Broadcast) (recipient time : Nat) : World :=
  match (payload broadcast.bytes).map visible with
  | some text =>
    {w with receptions := ⟨broadcast.sender, recipient, time, text⟩ :: w.receptions}
  | none => w

def World.dropTimer (w : World) : World := {w with due := none}

/-- Only the scheduled timer can fire in this model, at its due time. Deliveries
may select any prior broadcast, at any time after the send, across a configured
link. A send may be selected many times or never. -/
inductive Reachable (link : Nat → Nat → Prop) : World → Prop
  | start : Reachable link initial
  | timer {w : World} {time : Nat} (history : Reachable link w) (scheduled : w.due = some time) :
      Reachable link (w.fire 65 0 time)
  | delivery {w : World} {broadcast : Broadcast} {recipient time : Nat}
      (history : Reachable link w) (prior : broadcast ∈ w.broadcasts)
      (connected : link broadcast.sender recipient) (elapsed : broadcast.time ≤ time) :
      Reachable link (w.receive broadcast recipient time)
  | loss {w : World} (history : Reachable link w) : Reachable link w.dropTimer

def sendTime (index : Nat) : Nat := 1000 + index * 2000

def sendAt (index : Nat) : Broadcast := ⟨65, sendTime index, wire⟩

def planned : Nat → List Broadcast
  | 0 => []
  | n + 1 => sendAt n :: planned n

theorem send_time_next (index : Nat) : sendTime (index + 1) = sendTime index + 2000 := by
  simp [sendTime, Nat.add_mul, Nat.add_assoc]

theorem schedule_exact {link : Nat → Nat → Prop} {w : World} (history : Reachable link w) :
    w.broadcasts = planned w.broadcasts.length ∧
      ∀ time, w.due = some time → time = sendTime w.broadcasts.length := by
  induction history with
  | start => simp [initial, startDelay, planned, sendTime]
  | @timer before time _ scheduled ih =>
    obtain ⟨ordered, byDeadline⟩ := ih
    have exactTime := byDeadline time scheduled
    constructor
    · change Broadcast.mk 65 time wire :: before.broadcasts = planned (before.broadcasts.length + 1)
      rw [planned, ← ordered, exactTime]
      rfl
    · intro next newDue
      have nextTime : time + 2000 = next := by
        simpa [World.fire, repeatDelay] using newDue
      change next = sendTime (before.broadcasts.length + 1)
      rw [send_time_next, ← exactTime, nextTime]
  | @delivery before broadcast recipient time _ _ _ _ ih =>
    unfold World.receive
    split <;> exact ih
  | @loss before _ ih => exact ⟨ih.1, fun _ impossible => by contradiction⟩

private theorem planned_member {n : Nat} {packet : Broadcast} (present : packet ∈ planned n) :
    ∃ index < n, packet = sendAt index := by
  induction n with
  | zero => simp [planned] at present
  | succ n ih =>
    simp only [planned, List.mem_cons] at present
    rcases present with head | tail
    · exact ⟨n, Nat.lt_succ_self _, head⟩
    · obtain ⟨index, inRange, sent⟩ := ih tail
      exact ⟨index, Nat.lt_succ_of_lt inRange, sent⟩

theorem broadcast_authentic {link : Nat → Nat → Prop} {w : World} (history : Reachable link w)
    {packet : Broadcast} (sent : packet ∈ w.broadcasts) :
    packet.sender = 65 ∧ packet.bytes = wire ∧
      ∃ index < w.broadcasts.length, packet.time = sendTime index := by
  have built := (schedule_exact history).1
  have observed : packet ∈ planned w.broadcasts.length := built ▸ sent
  obtain ⟨index, counted, atIndex⟩ := planned_member observed
  subst packet
  exact ⟨rfl, rfl, index, counted, rfl⟩

theorem receipt_provenance {link : Nat → Nat → Prop} {w : World} (history : Reachable link w)
    {report : Reception} (observed : report ∈ w.receptions) :
    report.sender = 65 ∧ report.text = [104, 105] ∧ link report.sender report.recipient ∧
      ∃ packet ∈ w.broadcasts, packet.sender = report.sender ∧
        packet.bytes = wire ∧ packet.time ≤ report.time := by
  induction history with
  | start => simp [initial] at observed
  | @timer before time _ _ ih =>
    have earlier : report ∈ before.receptions := observed
    obtain ⟨source, data, linkOK, packet, sent, sameSender, bytes, causal⟩ := ih earlier
    exact ⟨source, data, linkOK, packet, List.mem_cons_of_mem _ sent, sameSender, bytes, causal⟩
  | @delivery before broadcast recipient time reachable sent connected elapsed ih =>
    obtain ⟨source, bytes, _⟩ := broadcast_authentic reachable sent
    have reports : (payload broadcast.bytes).map visible = some [104, 105] := by
      rw [bytes, wire_visible]
    simp only [World.receive, reports, List.mem_cons] at observed
    rcases observed with first | earlier
    · subst report
      simpa [World.receive, reports] using
        (show broadcast.sender = 65 ∧ [104, 105] = [104, 105] ∧ link broadcast.sender recipient ∧
          ∃ packet ∈ before.broadcasts, packet.sender = broadcast.sender ∧
            packet.bytes = wire ∧ packet.time ≤ time from
          ⟨source, rfl, connected, broadcast, sent, rfl, bytes, elapsed⟩)
    · simpa [World.receive, reports] using ih earlier
  | loss before ih => exact ih observed

theorem authentic_delivery_reports_hi {link : Nat → Nat → Prop} {w : World}
    (history : Reachable link w) {packet : Broadcast} (prior : packet ∈ w.broadcasts)
    (recipient time : Nat) :
    (w.receive packet recipient time).receptions =
      ⟨65, recipient, time, [104, 105]⟩ :: w.receptions := by
  have ⟨source, bytes, _⟩ := broadcast_authentic history prior
  simp [World.receive, source, bytes, wire_visible]

def serviceTimers : Nat → World
  | 0 => initial
  | n + 1 => (serviceTimers n).fire 65 0 (sendTime n)

/-- Any finite number of on-time timer services produces that many broadcasts
and leaves the next periodic timer pending, independently of packet delivery. -/
theorem serviced_timers_continue (link : Nat → Nat → Prop) (n : Nat) :
    Reachable link (serviceTimers n) ∧
      (serviceTimers n).broadcasts = planned n ∧
      (serviceTimers n).due = some (sendTime n) := by
  induction n with
  | zero => exact ⟨.start, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨reached, history, scheduled⟩ := ih
    exact ⟨.timer reached scheduled, by simp [serviceTimers, World.fire, repeatDelay, planned, sendAt, history],
      by simp [serviceTimers, World.fire, repeatDelay, send_time_next]⟩

theorem first_two_broadcasts (link : Nat → Nat → Prop) :
    let w := (initial.fire 65 0 1000).fire 65 0 3000
    Reachable link w ∧ w.broadcasts = [sendAt 1, sendAt 0] ∧ w.due = some 5000 := by
  exact ⟨.timer (.timer .start rfl) rfl, rfl, rfl⟩

theorem duplicated_delivery_can_report_twice :
    ∃ w : World, Reachable (fun a b => a = 65 ∧ b = 66) w ∧
      w.broadcasts = [sendAt 0] ∧
        w.receptions = [⟨65, 66, 1002, [104, 105]⟩, ⟨65, 66, 1001, [104, 105]⟩] := by
  let fired := initial.fire 65 0 1000
  let first := fired.receive (sendAt 0) 66 1001
  let second := first.receive (sendAt 0) 66 1002
  have oneBroadcast : Reachable (fun a b => a = 65 ∧ b = 66) fired := .timer .start rfl
  have deliveredOnce : Reachable (fun a b => a = 65 ∧ b = 66) first :=
    .delivery oneBroadcast (by decide) ⟨rfl, rfl⟩ (by decide)
  have deliveredTwice : Reachable (fun a b => a = 65 ∧ b = 66) second :=
    .delivery deliveredOnce (by decide) ⟨rfl, rfl⟩ (by decide)
  exact ⟨second, deliveredTwice, rfl, rfl⟩

theorem timer_loss_can_stop_broadcasts (link : Nat → Nat → Prop) :
    ∃ w : World, Reachable link w ∧ w.due = none ∧ w.broadcasts = [] :=
  ⟨initial.dropTimer, .loss .start, rfl, rfl⟩

end Hello
