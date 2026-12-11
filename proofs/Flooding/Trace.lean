import Flooding.Local

open Aeneas Aeneas.Std

namespace Flooding

variable {n : Nat}

structure FrameEvent (n : Nat) where
  node : Fin n
  frame : Slice U8

abbrev FrameNetwork (n : Nat) := Fin n → Option Wire.Snapshot

def FrameEvent.toModel (event : FrameEvent n) : Event n (List UInt8) :=
  ⟨event.node, (Wire.decode (modelBytes event.frame)).map Wire.Snapshot.toModel⟩

def FrameNetwork.toModel (state : FrameNetwork n) : Network n (List UInt8) :=
  fun node => (state node).map Wire.Snapshot.toModel

private def replaceNode (state : FrameNetwork n) (node : Fin n) (value : Option Wire.Snapshot) :
    FrameNetwork n := fun i => if i = node then value else state i

private def addSender (version : Nat) (node : Fin n) (sent : Option (Snapshot (List UInt8)))
    (rest : List (Fin n)) : List (Fin n) :=
  match sent with
  | none => rest
  | some snapshot => if snapshot.version = version then node :: rest else rest

/-- Execute a finite sequence of raw frames with the extracted production handler.
Keep one sender for every broadcast request carrying the chosen version. -/
def rustTrace (version : Nat) (state : FrameNetwork n) :
    List (FrameEvent n) → Result (FrameNetwork n × List (Fin n))
  | [] => .ok (state, [])
  | event :: rest => do
      let (updated, request) ← rustFrame (state event.node) event.frame
      let (final, tail) ← rustTrace version (replaceNode state event.node updated) rest
      pure (final, addSender version event.node (request.map (·.1.toModel)) tail)

private theorem replaceNode_toModel (state : FrameNetwork n) (event : FrameEvent n) :
    (replaceNode state event.node (Wire.applyFrame (state event.node) (modelBytes event.frame)).1).toModel =
      next advance state.toModel event.toModel := by
  funext node
  have h := congrArg Prod.fst
    (Wire.frame_refines_advance (state event.node) (modelBytes event.frame))
  by_cases heq : node = event.node
  · subst node
    simpa [replaceNode, FrameNetwork.toModel, next, FrameEvent.toModel] using h
  · simp [replaceNode, FrameNetwork.toModel, next, FrameEvent.toModel, heq]

theorem rust_trace_correct (version : Nat) (state : FrameNetwork n) (events : List (FrameEvent n)) :
    (do let (final, requests) ← rustTrace version state events
        pure (final.toModel, requests)) =
      .ok (finish advance state.toModel (events.map FrameEvent.toModel),
        senders advance version state.toModel (events.map FrameEvent.toModel)) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih =>
    let result := Wire.applyFrame (state event.node) (modelBytes event.frame)
    let updated := replaceNode state event.node result.1
    have hnext : updated.toModel = next advance state.toModel event.toModel :=
      replaceNode_toModel state event
    have hrequest : result.2.map (·.1.toModel) = (advance (state.toModel event.node)
        event.toModel.input).2 := congrArg Prod.snd
      (Wire.frame_refines_advance (state event.node) (modelBytes event.frame))
    have hrest := ih updated
    simp only [rustTrace, rustFrame_correct, Bind.bind, Pure.pure]
    change (do let (s, xs) ← (do
                  let (s, xs) ← rustTrace version updated rest
                  pure (s, addSender version event.node
                    (result.2.map (fun accepted : Wire.Snapshot × List UInt8 => accepted.1.toModel)) xs))
               pure (s.toModel, xs)) = _
    cases htrace : rustTrace version updated rest with
    | ret run =>
      rcases run with ⟨final, tail⟩
      have heq : (final.toModel, tail) =
          (finish advance updated.toModel (rest.map FrameEvent.toModel),
            senders advance version updated.toModel (rest.map FrameEvent.toModel)) := by
        simpa [htrace, Bind.bind, Pure.pure] using hrest
      rw [hnext] at heq
      have hfinal : final.toModel =
          finish advance (next advance state.toModel event.toModel) (rest.map FrameEvent.toModel) :=
        congrArg Prod.fst heq
      have htail : tail = senders advance version (next advance state.toModel event.toModel)
          (rest.map FrameEvent.toModel) := congrArg Prod.snd heq
      simp [Bind.bind, Pure.pure, finish, senders, hfinal, htail, addSender, hrequest,
        FrameEvent.toModel]
    | vis effect continuation => simp only [htrace, Bind.bind, bind_vis, vis_not_ok] at hrest
    | div => simp only [htrace, Bind.bind, bind_div, div_not_ok] at hrest

theorem rust_broadcast_bound (version : Nat) (state : FrameNetwork n)
    (events : List (FrameEvent n)) :
    ∃ final requests, rustTrace version state events = .ok (final, requests) ∧ requests.length ≤ n := by
  have h := rust_trace_correct version state events
  cases htrace : rustTrace version state events with
  | ret run =>
    rcases run with ⟨final, requests⟩
    have heq : (final.toModel, requests) =
        (finish advance state.toModel (events.map FrameEvent.toModel),
          senders advance version state.toModel (events.map FrameEvent.toModel)) := by
      simpa [htrace, Bind.bind, Pure.pure] using h
    have hrequests : requests =
        senders advance version state.toModel (events.map FrameEvent.toModel) :=
      congrArg Prod.snd heq
    refine ⟨final, requests, rfl, ?_⟩
    rw [hrequests]
    exact broadcast_bound advance (fun _ _ => rfl) version state.toModel
      (events.map FrameEvent.toModel)
  | vis effect continuation => simp only [htrace, Bind.bind, bind_vis, vis_not_ok] at h
  | div => simp only [htrace, Bind.bind, bind_div, div_not_ok] at h

end Flooding
