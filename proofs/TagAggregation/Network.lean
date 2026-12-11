import TagAggregation.Spec

namespace TagAggregation

structure Report where
  child : Nat
  value : Aggregate
  deriving DecidableEq

structure Arrival where
  report : Report
  current : Bool
  shape : Bool

structure Ledger where
  collected : Aggregate
  pending : List Report

def remove (target : Report) : List Report → List Report
  | [] => []
  | head :: tail => if head = target then tail else head :: remove target tail

def total : List Report → Aggregate
  | [] => ⟨0, 0⟩
  | head :: tail => head.value.add (total tail)

theorem remove_conserves (report : Report) {pending : List Report}
    (member : report ∈ pending) :
    report.value.add (total (remove report pending)) = total pending := by
  induction pending with
  | nil => cases member
  | cons head tail ih =>
      by_cases same : head = report
      · subst head
        simp [remove, total]
      · have tailMember : report ∈ tail := by
          rcases List.mem_cons.mp member with first | rest
          · exact False.elim (same first.symm)
          · exact rest
        rw [remove, if_neg same]
        simp only [total]
        calc
          report.value.add (head.value.add (total (remove report tail))) =
              head.value.add (report.value.add (total (remove report tail))) := by
                rw [← Aggregate.add_assoc, Aggregate.add_comm report.value head.value,
                    Aggregate.add_assoc]
          _ = _ := by rw [ih tailMember]

/-- A report claim is a pending authentic child report for this epoch.
The configured list has distinct children and each value is the complete subtree total. -/
def admit (state : Ledger) (arrival : Arrival) : Bool :=
  admitsChild true arrival.current (decide (arrival.report ∈ state.pending)) arrival.shape

def applyReport (state : Ledger) (report : Report) : Ledger :=
  ⟨state.collected.add report.value, remove report state.pending⟩

def step (state : Ledger) (arrival : Arrival) : Ledger :=
  if admit state arrival then applyReport state arrival.report else state

def replay (state : Ledger) : List Arrival → Ledger
  | [] => state
  | arrival :: rest => replay (step state arrival) rest

def accounted (state : Ledger) : Aggregate := state.collected.add (total state.pending)

theorem step_preserves (state : Ledger) (arrival : Arrival) :
    accounted (step state arrival) = accounted state := by
  by_cases h : admit state arrival = true
  · have member : arrival.report ∈ state.pending := by
      simp [admit, admitsChild] at h
      exact h.1.2
    simp only [step, h, if_true, accounted, applyReport]
    rw [Aggregate.add_assoc, remove_conserves _ member]
  · simp [step, h]

theorem replay_preserves (initial : Ledger) (arrivals : List Arrival) :
    accounted (replay initial arrivals) = accounted initial := by
  induction arrivals generalizing initial with
  | nil => rfl
  | cons arrival rest ih =>
      simp only [replay, ih, step_preserves]

theorem complete_epoch_exact (sample : Int) (expected : List Report) (arrivals : List Arrival)
    (complete : (replay ⟨⟨sample, 1⟩, expected⟩ arrivals).pending = []) :
    (replay ⟨⟨sample, 1⟩, expected⟩ arrivals).collected = (⟨sample, 1⟩ : Aggregate).add (total expected) := by
  have conserved := replay_preserves ⟨⟨sample, 1⟩, expected⟩ arrivals
  simpa only [accounted, complete, total, Aggregate.add_zero] using conserved

theorem stale_report_leaves_child_pending :
    (replay ⟨⟨3, 1⟩, [⟨1, ⟨5, 1⟩⟩]⟩ [⟨⟨1, ⟨5, 1⟩⟩, false, true⟩]).pending
      = [⟨1, ⟨5, 1⟩⟩] := by decide

theorem repeated_child_contributes_once :
    (replay ⟨⟨3, 1⟩, [⟨1, ⟨5, 1⟩⟩]⟩
      [⟨⟨1, ⟨5, 1⟩⟩, true, true⟩, ⟨⟨1, ⟨5, 1⟩⟩, true, true⟩]).collected = ⟨8, 2⟩ := by decide

end TagAggregation
