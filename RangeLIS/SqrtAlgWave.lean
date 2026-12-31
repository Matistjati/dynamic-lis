module

public import RangeLIS.SqrtAlgWin

/-!
# The √N structure, counted: the wave and the changes it makes

A part of a larger file of the development: only what the theorems and tests of this project use, `changeS_sim`.
-/

@[expose] public section

namespace RangeLIS.SqrtAlg

open Steps DynLIS

variable {cM : ℕ}

/-! ### Applying the pairs -/

theorem changeS_sim (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) :
    Sim 3 (changeS del α β t) (changeTreeC del α β t) := by
  cases del <;> cases β with
  | top =>
    first
    | (have h := insertC_pos α t
       simp only [Sim, changeS, changeTreeC, Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, cost_tick,
         val_pure, cost_pure, insertS_eq, val_ofPair, cost_ofPair]
       exact ⟨trivial, by omega⟩)
    | (obtain ⟨h1, h2⟩ := eraseS_sim α t
       have h := eraseC_pos α t
       simp only [Sim, changeS, changeTreeC, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1]
       exact ⟨trivial, by omega⟩)
  | coe u =>
    first
    | (obtain ⟨h1, h2⟩ := eraseS_sim u t
       have h := eraseC_pos u t
       simp only [Sim, changeS, changeTreeC, Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, cost_tick,
         insertS_eq, val_ofPair, cost_ofPair, h1]
       exact ⟨trivial, by omega⟩)
    | (obtain ⟨h1, h2⟩ := eraseS_sim α t
       have h := eraseC_pos α t
       simp only [Sim, changeS, changeTreeC, ↓reduceIte, val_bind, cost_bind, cost_tick,
         insertS_eq, val_ofPair, cost_ofPair, h1]
       exact ⟨trivial, by omega⟩)

end RangeLIS.SqrtAlg
