import RangeLIS.Short.LeafAccGood

/-!
# Leaf units, part 5: a patch is a sum of disjoint signed rectangles

**Paper (short proof):** `lem:small`, `lem:signed`.

The patch of an event on an ordinary term is the union of the products of the event.  Between two neighbours of the sorted list of their column ends it is one interval of sites, the same for each column.  **`slots_spec`**: so `slotsT` gives at most one signed rectangle for each slot, and their sum is the sign on the patch.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.BelowHalf.Store (Mask)

/-- What the products cover. -/
def Cov (rs : List BelowHalf.Store.Rect) (x j : ℤ) : Prop := ∃ r ∈ rs, r.Has x j

theorem rectSum_one (x : Rect) (X : List Rect) (i j : ℤ) : rectSum (x :: X) i j = (if (x.1.r₁ ≤ i ∧ i ≤ x.1.r₂) ∧ x.1.c₁ ≤ j ∧ j ≤ x.1.c₂ then x.2 else 0) + rectSum X i j := by
  unfold rectSum; rw [List.map_cons, List.sum_cons]

open Classical in
theorem slots_spec {D : Mask} {e : ℤ} {rs : List BelowHalf.Store.Rect} {lo hi : ℤ → ℤ} {v w : ℤ} {κ : ℕ} (hD : ∀ j, v ≤ j → j ≤ w → (D.cols.ends j).val = (lo j, hi j) ∧ (D.cols.ends j).cost ≤ κ)
    (hC : ∀ x j, Cov rs x j ↔ lo j ≤ x ∧ x < hi j) : ∀ (s : List ℤ), s.Pairwise (· ≤ ·) → (∀ c ∈ s, v ≤ c ∧ c ≤ w + 1) → (∀ r ∈ rs, (r.u ≤ s.headD (w + 1) ∨ r.u ∈ s) ∧ (r.v ≤ s.headD (w + 1) ∨ r.v ∈ s)) →
    let R := slotsT D e s
    Nice R.val ∧ R.val.length ≤ s.length ∧ R.cost ≤ (κ + 1) * (s.length + 1) ∧
      ∀ x j, rectSum R.val x j = if (s.headD (w + 1) ≤ j ∧ j < s.getLastD (w + 1)) ∧ Cov rs x j then e else 0
  | [], _, _, _ => by
    refine ⟨fun x hx => absurd hx List.not_mem_nil, le_rfl, by simp [slotsT], fun x j => ?_⟩
    rw [if_neg (by simp only [List.headD_nil, List.getLastD_nil]; omega)]; simp [slotsT, rectSum]
  | [c], _, _, _ => by
    refine ⟨fun x hx => absurd hx List.not_mem_nil, by simp [slotsT], ?_, fun x j => ?_⟩
    · simp only [slotsT, cost_bind, cost_tick, cost_pure, List.length_singleton]; omega
    · rw [if_neg (by simp only [List.headD_cons, List.getLastD_cons, List.getLastD_nil]; omega)]; simp [slotsT, rectSum]
  | c :: c' :: l, hs, hv, hr => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    have cc : c ≤ c' := s1 c' List.mem_cons_self
    have tail : ∀ y ∈ c' :: l, c' ≤ y := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact (List.pairwise_cons.1 s2).1 y hy
    have side : ∀ y : ℤ, (y ≤ c ∨ y ∈ c :: c' :: l) → y ≤ c ∨ y ∈ c' :: l := fun y hy => by
      rcases hy with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl le_rfl
        · exact Or.inr h
    simp only [List.headD_cons] at hr
    obtain ⟨i1, i2, i3, i4⟩ := slots_spec hD hC (c' :: l) s2 (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (fun r hrs => by
      obtain ⟨a, b⟩ := hr r hrs
      simp only [List.headD_cons]
      exact ⟨(side _ a).imp_left fun h => h.trans cc, (side _ b).imp_left fun h => h.trans cc⟩)
    simp only [List.headD_cons, List.getLastD_cons] at i4 ⊢
    set R := slotsT D e (c' :: l) with hR
    have last : c' ≤ l.getLastD c' := tail _ List.getLastD_mem_cons
    have cst : ∀ x j, c ≤ j → j < c' → (Cov rs x j ↔ Cov rs x c) := fun x j h1 h2 => by
      refine exists_congr fun r => and_congr_right fun hrs => and_congr_right fun _ => ?_
      obtain ⟨a, b⟩ := hr r hrs
      have a := side _ a; have b := side _ b
      have a' : r.u ≤ c ∨ c' ≤ r.u := a.imp_right (tail _)
      have b' : r.v ≤ c ∨ c' ≤ r.v := b.imp_right (tail _)
      constructor <;> intro h <;> constructor <;> omega
    have len : (c :: c' :: l).length = (c' :: l).length + 1 := rfl
    by_cases h : c < c'
    · obtain ⟨d1, d2⟩ := hD c (hv c List.mem_cons_self).1 (by have := (hv c' (List.mem_cons_of_mem _ List.mem_cons_self)).2; omega)
      have ev : slotsT D e (c :: c' :: l) = (do tick; let r ← R; let x ← D.cols.ends c; if x.1 < x.2 then return (⟨x.1, x.2 - 1, c, c' - 1⟩, e) :: r else return r) := by
        rw [hR]; simp only [slotsT, if_pos h]
      by_cases g : lo c < hi c
      · have v1 : (slotsT D e (c :: c' :: l)).val = (⟨lo c, hi c - 1, c, c' - 1⟩, e) :: R.val := by rw [ev]; simp [d1, g]
        have v2 : (slotsT D e (c :: c' :: l)).cost = 1 + (R.cost + (D.cols.ends c).cost) := by rw [ev]; simp [d1, g]
        rw [v1, v2]
        refine ⟨fun x hx => ?_, by rw [List.length_cons, len]; omega, by rw [len]; nlinarith, fun x j => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
          · exact i1 x hx
        · rw [rectSum_one, i4]
          dsimp only
          by_cases j1 : c ≤ j ∧ j < c'
          · have e1 := cst x j j1.1 j1.2
            rw [hC x c] at e1
            rw [if_neg (show ¬ ((c' ≤ j ∧ j < l.getLastD c') ∧ Cov rs x j) by omega), add_zero]
            refine if_congr ?_ rfl rfl
            rw [e1]; constructor
            · rintro ⟨a, b⟩; exact ⟨⟨j1.1, by omega⟩, by omega, by omega⟩
            · rintro ⟨a, b⟩; exact ⟨by omega, by omega⟩
          · rw [if_neg (by omega), zero_add]
            refine if_congr (and_congr_left fun _ => ?_) rfl rfl
            constructor <;> intro <;> omega
      · have v1 : (slotsT D e (c :: c' :: l)).val = R.val := by rw [ev]; simp [d1, g]
        have v2 : (slotsT D e (c :: c' :: l)).cost = 1 + (R.cost + (D.cols.ends c).cost) := by rw [ev]; simp [d1, g]
        rw [v1, v2]
        refine ⟨i1, by rw [len]; omega, by rw [len]; nlinarith, fun x j => ?_⟩
        rw [i4]
        refine if_congr ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨⟨?_, q.1.2⟩, q.2⟩⟩ rfl rfl
        by_contra n
        have := (cst x j q.1.1 (by omega)).1 q.2
        rw [hC x c] at this; omega
    · have ec : c = c' := by omega
      have ev : slotsT D e (c :: c' :: l) = (do tick; R) := by rw [hR]; simp only [slotsT, if_neg h]; rfl
      have v1 : (slotsT D e (c :: c' :: l)).val = R.val := by rw [ev]; simp
      have v2 : (slotsT D e (c :: c' :: l)).cost = 1 + R.cost := by rw [ev]; simp
      rw [v1, v2, ec]
      exact ⟨i1, by rw [List.length_cons]; omega, by rw [List.length_cons (a := c')]; nlinarith, i4⟩

end RangeLIS.Short.Leaf
