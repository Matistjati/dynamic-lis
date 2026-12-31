import RangeLIS.Short.LegMain

/-!
# Short proof, leg calculations, 14: larger bounds for a desk and for parts

**Paper:** "all bounds grow with the constants" (sec:sizes).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth)

theorem Picks.larger {pick : ℤ → ℤ → Steps (ℤ × ℤ)} {G : ℤ → ℤ} {c c' : ℕ} {l r : ℤ} (h : Picks pick G c l r) (k : c ≤ c') : Picks pick G c' l r := fun u v h1 h2 h3 => ⟨(h u v h1 h2 h3).1, (h u v h1 h2 h3).2.trans k⟩

theorem desk_larger {τ : Type} {K : Desk τ} {C : Calc} {W : Truth} {u ω ω' : ℕ} {G : ℕ → GView} (h : K.Good C W u ω G) (l : ω ≤ ω') : K.Good C W u ω' G where
  prof f hf z x q := ((h.prof f hf) z x q).imp id fun p => p.trans l
  terms f h1 h2 h3 j τ e := by
    have := h.terms f h1 h2 h3 j τ e
    unfold Desk.TermOk at this ⊢
    split <;> rename_i eq <;> rw [eq] at this
    · obtain ⟨I, g⟩ := this
      exact ⟨I, g.mono l⟩
    · intro q y e' s
      obtain ⟨⟨I, a⟩, ⟨J, b⟩, c⟩ := this q y e' s
      exact ⟨⟨I, a.mono l⟩, ⟨J, b.mono l⟩, fun x hx => ⟨(c x hx).1.larger l, (c x hx).2.larger l⟩⟩

theorem parts_larger {X : Parts} {C : Calc} {W : Truth} {u D ω ω' κ cφ cρ : ℕ} {fin : Prop} {src : ℕ → List PaperText.Below.Pt} (h : X.Good C W u D ω κ cφ cρ fin src) (l : ω ≤ ω') : X.Good C W u D ω' κ cφ cρ fin src where
  group f a b := (h.group f a b).larger l le_rfl le_rfl le_rfl
  enter f a := (h.enter f a).larger l le_rfl le_rfl le_rfl

end RangeLIS.Short
