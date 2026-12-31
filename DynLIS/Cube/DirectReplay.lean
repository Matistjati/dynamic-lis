module

public import DynLIS.Cube.DirectUniform

/-!
# Tape-dependent choices of certified historical frames

A part of a larger file of the development: only what the theorems and tests of this project use, `head_history`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open DynLIS Shared

variable {σ : Type} {T M c R n : ℕ} {a : Arr} {A : Finset Arr} {F : Frame (Scale M)}
    {ω : Tape (Scale M) R}

theorem head_history (adv : Adversary) (a : Arr) (h : List ℕ) (s : ℕ) :
    a ∈ history adv a h s := by
  cases s <;> simp [history]

end DirectLIS.Fixed
