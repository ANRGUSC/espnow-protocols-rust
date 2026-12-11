import Echo.Generated.Funs
import Echo.Spec

open Aeneas Aeneas.Std

namespace Echo

open Generated.core_1

private def receptionOf : Generated.core_1.Reception → Echo.Reception
  | .Ignore => .ignore
  | .Join => .join
  | .Reject => .reject
  | .AcceptEcho => .acceptEcho
  | .AcceptReject => .acceptReject

def frameOf (bytes : Slice U8) : Frame := bytes.val.map (·.val)

private def encodedFrame (bytes : Aeneas.Std.Array U8 2#usize) : Frame :=
  bytes.val.map (fun byte : U8 => byte.val)

attribute [local simp] ROOT START EXPLORE ECHO REJECT
attribute [local simp] Slice.index_usize UScalar.lt_equiv UScalar.eq_equiv

theorem rust_receive_correct (id : U8) (joined fromParent configured awaiting : Bool)
    (peer : U8) (bytes : Slice U8) :
    (do
      let decision ← Generated.core_1.receive id joined fromParent configured awaiting peer bytes
      pure (receptionOf decision)) =
    .ok (reception id.val joined fromParent configured awaiting peer.val (frameOf bytes)) := by
  first
  | unfold frameOf
    generalize h : bytes.val = raw
    rcases raw with _ | ⟨kind, _ | ⟨value, _ | ⟨extra, tail⟩⟩⟩
    all_goals simp [Generated.core_1.receive, h, Bind.bind, Pure.pure, reception, receptionOf]
    all_goals
      cases configured <;> cases awaiting <;> cases joined <;> cases fromParent <;>
        by_cases hRoot : id.val = 65 <;> by_cases hExplore : kind.val = 1 <;>
        by_cases hEcho : kind.val = 2 <;> by_cases hReject : kind.val = 3 <;>
        by_cases hZero : value.val = 0 <;> by_cases hPeer : value.val = peer.val <;>
        simp_all
    done
  | fail "Rust Echo reception differs from the Lean specification"

theorem rust_starts_correct (id token : U8) (joined : Bool) :
    Generated.core_1.starts id joined token =
      .ok (decide (id.val = 65 ∧ joined = false ∧ token.val = 0)) := by
  cases joined <;> by_cases h : id.val = 65 <;>
    simp [Generated.core_1.starts, h]

theorem rust_finishes_correct (empty done : Bool) :
    Generated.core_1.finishes empty done = .ok (empty && !done) := by
  cases empty <;> cases done <;> rfl

theorem rust_explore_frame_exact :
    (do let bytes ← Generated.core_1.explore_frame; pure (encodedFrame bytes)) = .ok [1, 0] := by
  simp [Generated.core_1.explore_frame, bind_ok, Pure.pure, encodedFrame, Array.make_val]

theorem rust_echo_frame_exact (id : U8) :
    (do let bytes ← Generated.core_1.echo_frame id; pure (encodedFrame bytes)) = .ok [2, id.val] := by
  simp [Generated.core_1.echo_frame, bind_ok, Pure.pure, encodedFrame, Array.make_val]

theorem rust_reject_frame_exact (id : U8) :
    (do let bytes ← Generated.core_1.reject_frame id; pure (encodedFrame bytes)) = .ok [3, id.val] := by
  simp [Generated.core_1.reject_frame, bind_ok, Pure.pure, encodedFrame, Array.make_val]

def rustReception (s : State) (id peer : U8) (bytes : Slice U8) : Result (State × List Action) := do
  let decision ← Generated.core_1.receive id s.joined (s.parent == some peer.val)
    (s.neighbors.contains peer.val) (s.pending.contains peer.val) peer bytes
  pure (applyReception s peer.val (receptionOf decision))

theorem rust_reception_step_correct (s : State) (id peer : U8) (bytes : Slice U8)
    (id_eq : id.val = s.id) :
    rustReception s id peer bytes = .ok (receive s peer.val (frameOf bytes)) := by
  have h := rust_receive_correct id s.joined (s.parent == some peer.val)
    (s.neighbors.contains peer.val) (s.pending.contains peer.val) peer bytes
  unfold rustReception
  generalize he : Generated.core_1.receive id s.joined (s.parent == some peer.val)
    (s.neighbors.contains peer.val) (s.pending.contains peer.val) peer bytes = res
  rw [he] at h
  cases res with
  | ret decision =>
    simp only [Bind.bind, Pure.pure, bind_ok] at h ⊢
    unfold receive
    rw [← id_eq]
    have hdecision : receptionOf decision =
        reception id.val s.joined (s.parent == some peer.val)
          (s.neighbors.contains peer.val) (s.pending.contains peer.val) peer.val (frameOf bytes) := by
      simpa using h
    rw [hdecision]
  | vis effect continuation => simp only [Bind.bind, bind_vis, vis_not_ok] at h
  | div => simp only [Bind.bind, bind_div, div_not_ok] at h

theorem rust_parent_explore_ignored (s : State) (id peer : U8) (bytes : Slice U8)
    (id_eq : id.val = s.id) (frame : frameOf bytes = [1, 0]) (joined : s.joined = true)
    (parent : s.parent = some peer.val) :
    rustReception s id peer bytes = .ok (s, []) := by
  rw [rust_reception_step_correct s id peer bytes id_eq, frame,
    parent_explore_ignored s peer.val joined parent]

end Echo
