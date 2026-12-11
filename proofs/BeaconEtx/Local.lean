import BeaconEtx.Generated.Funs
import BeaconEtx.Spec

open Aeneas Aeneas.Std

namespace BeaconEtx

theorem rust_window_correct (offset : U16) :
    Generated.window.in_window offset = .ok (inWindow offset.val) := by
  first
  | simp [Generated.window.in_window, inWindow, UScalar.lt_equiv]
    done
  | fail "Rust beacon window differs from the Lean specification"

end BeaconEtx
