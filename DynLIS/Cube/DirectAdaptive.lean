module

public import DynLIS.Cube.DirectFrame

/-!
# Finite-horizon correctness against an answer-adaptive policy

A part of a larger file of the development: only what the theorems and tests of this project use, `Adversary`, `apply`,
`truth`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS

variable {κ σ : Type} {T c R : ℕ} {P : κ → ℕ} {ω : Tape κ R} {a : Arr}

abbrev Adversary := List ℕ → Op

def apply (a : Arr) (o : Op) : Arr := assign a o.1 o.2

def truth (adv : Adversary) (a : Arr) (h : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let b := apply a (adv h)
    let y := lis (vals b)
    y :: truth adv b (y::h) n

end DirectLIS
