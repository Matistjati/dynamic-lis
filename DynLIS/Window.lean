module

public import DynLIS.Basic

/-!
# Window layer: the block window matrix and the composition identity

A part of a larger file of the development: only what the theorems and tests of this project use, `winZ`, `Dom`,
`IsChain`, `coord`, `dom_iff`, `pairwise_total`, `dom_of_lt`, `sublist_of_subset_sorted`.
-/

@[expose] public section

namespace DynLIS

/-- `win` as an integer-valued matrix, for the abstract layer. -/
def winZ (B : List ℤ) (u v : ℤ) : ℤ := (win B u v : ℤ)

/-! ### Uncrossing -/

/-- Strict dominance `(i,a) ≺ (j,b) ⟺ i < j ∧ a < b` on points (position, value). -/
def Dom (p q : ℤ × ℤ) : Prop := p.1 < q.1 ∧ p.2 < q.2

/-- A chain: a list of points, each strictly dominated by every later one. -/
def IsChain (c : List (ℤ × ℤ)) : Prop := c.Pairwise Dom

/-- Coordinate `c` of a point: `true` is the position (`fst`), `false` the value (`snd`). -/
def coord (c : Bool) (p : ℤ × ℤ) : ℤ := if c then p.1 else p.2

theorem dom_iff (c : Bool) (p q : ℤ × ℤ) :
    Dom p q ↔ coord c p < coord c q ∧ coord (!c) p < coord (!c) q := by
  cases c <;> simp [Dom, coord, and_comm]

theorem pairwise_total {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y ∨ R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with hxa | hx' <;> rcases List.mem_cons.1 hy with hya | hy'
    · exact Or.inl (hxa.trans hya.symm)
    · subst hxa
      exact Or.inr (Or.inl (h.1 y hy'))
    · subst hya
      exact Or.inr (Or.inr (h.1 x hx'))
    · exact ih h.2 hx' hy'

/-- In a chain, a smaller coordinate means dominated. -/
theorem dom_of_lt (c : Bool) {W : List (ℤ × ℤ)} (hW : IsChain W) {x y : ℤ × ℤ} (hx : x ∈ W)
    (hy : y ∈ W) (h : coord c x < coord c y) : Dom x y := by
  rcases pairwise_total hW hx hy with rfl | h' | h'
  · exact absurd h (lt_irrefl _)
  · exact h'
  · exact absurd ((dom_iff c y x).1 h').1 (not_lt.2 h.le)

/-! ### The bridge: increasing sublists of a block are chains of its points -/

/-- A strictly sorted list contained in a strictly sorted list is a sublist of it. -/
theorem sublist_of_subset_sorted {C l : List (ℤ × ℤ)}
    (hl : l.Pairwise (fun p q => p.1 < q.1)) (hC : C.Pairwise (fun p q => p.1 < q.1))
    (hsub : ∀ x ∈ C, x ∈ l) : C.Sublist l := by
  induction l generalizing C with
  | nil =>
    cases C with
    | nil => exact List.Sublist.slnil
    | cons x C => exact absurd (hsub x (by simp)) (by simp)
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases C with
    | nil => exact List.nil_sublist _
    | cons x C =>
      rw [List.pairwise_cons] at hC
      by_cases hxa : x = a
      · subst hxa
        refine List.Sublist.cons_cons _ (ih hl.2 hC.2 (fun y hy => ?_))
        rcases List.mem_cons.1 (hsub y (by simp [hy])) with rfl | h
        · exact absurd (hC.1 _ hy) (lt_irrefl _)
        · exact h
      · refine List.Sublist.cons _ (ih hl.2 (List.pairwise_cons.2 hC) (fun y hy => ?_))
        rcases List.mem_cons.1 (hsub y hy) with rfl | h
        · exfalso
          have hx := hsub x (by simp)
          rcases List.mem_cons.1 hx with h' | h'
          · exact hxa h'
          · have h1 := hl.1 x h'
            rcases List.mem_cons.1 hy with h'' | h''
            · exact hxa h''.symm
            · have h2 := hC.1 _ h''
              omega
        · exact h

end DynLIS
