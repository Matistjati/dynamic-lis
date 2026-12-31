import RangeLIS.Curve.RSweep

/-!
# Mixed differences

**Paper:** `lem:signed`, `lem:history`.

`mass N i j`: the sum of the values at the places `(a, b)` with `a ≤ i`, `b ≤ j`: "The sum over a prefix gives the point value".
* `mass_corners`: the four corners of the rectangles have the sum `rectSum`;
* `mixedT_spec`: after sorting and cancelling the sum is the same, the places are different and no value is zero;
* `flat_iff`: "Necessity follows by subtraction and sufficiency by summation".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open DynLIS.CubeOuter (Price lg)

abbrev Place := ℤ × ℤ × ℤ

def mass (N : List Place) (i j : ℤ) : ℤ := (N.map fun x => if x.1 ≤ i ∧ x.2.1 ≤ j then x.2.2 else 0).sum

theorem mass_cons (x : Place) (N : List Place) (i j : ℤ) : mass (x :: N) i j = (if x.1 ≤ i ∧ x.2.1 ≤ j then x.2.2 else 0) + mass N i j := by
  simp only [mass, List.map_cons, List.sum_cons]

theorem mass_perm {N N' : List Place} (h : N.Perm N') (i j : ℤ) : mass N i j = mass N' i j := (h.map _).sum_eq

/-- How many of the places are in the rectangle that begins after `(a, b)`. -/
def inside (N : List Place) (a a' b b' : ℤ) : ℕ := N.countP fun x => decide ((a < x.1 ∧ x.1 ≤ a') ∧ b < x.2.1 ∧ x.2.1 ≤ b')

/-! ### Sorting and cancelling -/

theorem cornersT_spec : ∀ rs : List Rect, (∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) →
    (∀ i j, mass (cornersT rs).val i j = rectSum rs i j) ∧ (cornersT rs).val.length = 4 * rs.length ∧ (cornersT rs).cost = rs.length + 1
  | [], _ => ⟨fun _ _ => rfl, rfl, rfl⟩
  | x :: rs, h => by
    obtain ⟨h1, h2, h3⟩ := cornersT_spec rs fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨x1, x2⟩ := h x List.mem_cons_self
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have := h1 i j
      simp only [cornersT, val_bind, val_pure, mass_cons, this, rectSum, List.map_cons, List.sum_cons]
      split_ifs <;> first | omega | (exfalso; omega)
    · simp only [cornersT, val_bind, val_pure, List.length_cons, h2]; omega
    · simp only [cornersT, cost_bind, cost_tick, cost_pure, h3, List.length_cons]; omega

/-- The strict order of the places. -/
def Less (x y : Place) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2.1 < y.2.1

theorem cancelT_spec : ∀ (m : ℕ) (L : List Place), L.length ≤ m → L.Pairwise (fun x y => before x y = true) →
    (∀ i j, mass (cancelT L).val i j = mass L i j) ∧ (cancelT L).val.Pairwise Less ∧ (∀ x ∈ (cancelT L).val, x.2.2 ≠ 0) ∧
      (∀ y : Place, (∀ x ∈ L, before y x = true) → ∀ x ∈ (cancelT L).val, before y x = true) ∧ (cancelT L).val.length ≤ L.length ∧ (cancelT L).cost ≤ L.length + 1
  | m, [], _, _ => by simp [cancelT]
  | m, [x], _, _ => by
    by_cases h : x.2.2 = 0
    · refine ⟨fun i j => ?_, ?_⟩
      · simp only [cancelT, val_bind, h, ↓reduceIte, val_pure, mass_cons]; split_ifs <;> simp [mass]
      · simp [cancelT, h]
    · refine ⟨fun i j => ?_, ?_⟩
      · simp only [cancelT, val_bind, h, ↓reduceIte, val_pure]
      · simp [cancelT, h]
  | 0, _ :: _ :: _, hm, _ => by simp at hm
  | m + 1, x :: y :: L, hm, hs => by
    rw [List.pairwise_cons, List.pairwise_cons] at hs
    obtain ⟨sx, sy, sL⟩ := hs
    have bxy := sx y List.mem_cons_self
    simp only [List.length_cons] at hm
    by_cases e : x.1 = y.1 ∧ x.2.1 = y.2.1
    · have hs' : ((x.1, x.2.1, x.2.2 + y.2.2) :: L).Pairwise (fun x y => before x y = true) :=
        List.pairwise_cons.2 ⟨fun z hz => by have := sx z (List.mem_cons_of_mem _ hz); simpa only [before] using this, sL⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cancelT_spec m ((x.1, x.2.1, x.2.2 + y.2.2) :: L) (by simp only [List.length_cons]; omega) hs'
      have ev : (cancelT (x :: y :: L)).val = (cancelT ((x.1, x.2.1, x.2.2 + y.2.2) :: L)).val := by rw [cancelT]; simp only [val_bind, if_pos e]
      have ec : (cancelT (x :: y :: L)).cost = 1 + (cancelT ((x.1, x.2.1, x.2.2 + y.2.2) :: L)).cost := by rw [cancelT]; simp only [cost_bind, cost_tick, if_pos e]
      rw [ev, ec]
      simp only [List.length_cons] at h5 h6 ⊢
      refine ⟨fun i j => ?_, h2, h3, fun z hz => h4 z fun w hw => ?_, by omega, by omega⟩
      · rw [h1, mass_cons, mass_cons, mass_cons]; simp only [e.1, e.2]; split_ifs <;> ring
      · rcases List.mem_cons.1 hw with rfl | hw
        · have := hz x List.mem_cons_self; simpa only [before] using this
        · exact hz w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cancelT_spec m (y :: L) (by simp only [List.length_cons]; omega) (List.pairwise_cons.2 ⟨sy, sL⟩)
      have ev : (cancelT (x :: y :: L)).val = if x.2.2 = 0 then (cancelT (y :: L)).val else x :: (cancelT (y :: L)).val := by
        rw [cancelT]; simp only [val_bind, if_neg e]; split_ifs <;> rfl
      have ec : (cancelT (x :: y :: L)).cost = 1 + (cancelT (y :: L)).cost := by
        rw [cancelT]; simp only [cost_bind, cost_tick, if_neg e]; split_ifs <;> rfl
      have less : ∀ z ∈ (cancelT (y :: L)).val, Less x z := by
        intro z hz
        have b := h4 y (fun w hw => by
          rcases List.mem_cons.1 hw with rfl | hw
          · exact decide_eq_true (Or.inr ⟨rfl, le_rfl⟩)
          · exact sy w hw) z hz
        simp only [before, decide_eq_true_eq] at b bxy
        unfold Less; omega
      rw [ev, ec]
      simp only [List.length_cons] at h5 h6 ⊢
      by_cases z : x.2.2 = 0
      · simp only [if_pos z]
        refine ⟨fun i j => ?_, h2, h3, fun w hw => h4 w fun u hu => hw u (List.mem_cons_of_mem _ hu), by omega, by omega⟩
        rw [h1, mass_cons x, z]; split_ifs <;> ring
      · simp only [if_neg z]
        refine ⟨fun i j => by rw [mass_cons, h1, mass_cons x], List.pairwise_cons.2 ⟨less, h2⟩, fun w hw => ?_, fun w hw u hu => ?_, by simp only [List.length_cons]; omega, by omega⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact z
          · exact h3 w hw
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact hw _ List.mem_cons_self
          · exact h4 w (fun t ht => hw t (List.mem_cons_of_mem _ ht)) u hu

/-- **"Sort and cancel equal coordinates."** -/
theorem mixedT_spec (rs : List Rect) (h : ∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) : (∀ i j, mass (mixedT rs).val i j = rectSum rs i j) ∧
    (mixedT rs).val.Pairwise Less ∧ (∀ x ∈ (mixedT rs).val, x.2.2 ≠ 0) ∧ (mixedT rs).val.length ≤ 4 * rs.length ∧ (mixedT rs).cost ≤ (12 * lg (4 * rs.length) + 14) * (5 * rs.length + 3) := by
  obtain ⟨a1, a2, a3⟩ := cornersT_spec rs h
  obtain ⟨b1, b2, b3⟩ := sortT_spec before (cornersT rs).val
  have b2 := b2 (fun a b c h h' => by simp only [before, decide_eq_true_eq] at *; omega) fun a b => by simp only [before, Bool.or_eq_true, decide_eq_true_eq]; omega
  have b3 := b3 _ (le_of_eq a2)
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := cancelT_spec _ _ le_rfl b2
  rw [b1.length_eq, a2] at c5 c6
  rw [a2] at b3
  refine ⟨fun i j => ?_, c2, c3, c5, ?_⟩
  · simp only [mixedT, val_bind]; rw [c1, mass_perm b1, a1]
  · simp only [mixedT, cost_bind, a3]
    have : (12 * lg (4 * rs.length) + 14) * (5 * rs.length + 3) = (12 * lg (4 * rs.length) + 13) * (4 * rs.length + 1) + (12 * lg (4 * rs.length) + 13) * (rs.length + 2) + (5 * rs.length + 3) := by ring
    rw [this]
    have : 13 * (rs.length + 2) ≤ (12 * lg (4 * rs.length) + 13) * (rs.length + 2) := Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### The test -/

theorem mass_split : ∀ (N : List Place) {a a' b b' : ℤ}, a ≤ a' → b ≤ b' → inside N a a' b b' = 0 → mass N a' b' + mass N a b = mass N a b' + mass N a' b
  | [], _, _, _, _, _, _, _ => rfl
  | x :: N, a, a', b, b', ha, hb, h => by
    rw [inside, List.countP_cons] at h
    have h1 := mass_split N ha hb (by unfold inside; omega)
    have h2 : ¬ ((a < x.1 ∧ x.1 ≤ a') ∧ b < x.2.1 ∧ x.2.1 ≤ b') := fun c => by rw [if_pos (by simpa using c)] at h; omega
    simp only [mass_cons]
    split_ifs <;> first | omega | (exfalso; omega)

/-- The mixed difference at the place `(a, b)`. -/
theorem mass_at : ∀ (N : List Place) (a b : ℤ), (∀ x ∈ N, ¬ (x.1 = a ∧ x.2.1 = b)) → mass N a b + mass N (a - 1) (b - 1) = mass N (a - 1) b + mass N a (b - 1)
  | [], _, _, _ => rfl
  | x :: N, a, b, h => by
    have h1 := mass_at N a b fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := h x List.mem_cons_self
    simp only [mass_cons]
    split_ifs <;> first | omega | (exfalso; omega)

theorem mass_here : ∀ (N : List Place), N.Pairwise Less → ∀ x ∈ N, mass N x.1 x.2.1 + mass N (x.1 - 1) (x.2.1 - 1) = mass N (x.1 - 1) x.2.1 + mass N x.1 (x.2.1 - 1) + x.2.2
  | [], _, _, hx => absurd hx List.not_mem_nil
  | y :: N, hN, x, hx => by
    obtain ⟨hy, hN⟩ := List.pairwise_cons.1 hN
    simp only [mass_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have := mass_at N x.1 x.2.1 fun z hz => by have := hy z hz; unfold Less at this; omega
      split_ifs <;> first | omega | (exfalso; omega)
    · have h1 := mass_here N hN x hx
      have h2 := hy x hx
      unfold Less at h2
      split_ifs <;> first | omega | (exfalso; omega)

/-- **"Test that the first row and first column have no internal jump, and that `(l, r] × (s, t]` contains no nonzero mixed difference. Necessity follows by subtraction and sufficiency by summation."** -/
theorem flat_iff {N : List Place} (hN : N.Pairwise Less) (h0 : ∀ x ∈ N, x.2.2 ≠ 0) {b : Box} (h1 : b.r₁ ≤ b.r₂) (h2 : b.c₁ ≤ b.c₂) (c : ℤ) :
    (∀ p j, b.Has p j → mass N p j = c) ↔ ((∀ j, b.c₁ ≤ j → j ≤ b.c₂ → mass N b.r₁ j = mass N b.r₁ b.c₁) ∧ (∀ p, b.r₁ ≤ p → p ≤ b.r₂ → mass N p b.c₁ = mass N b.r₁ b.c₁) ∧
      inside N b.r₁ b.r₂ b.c₁ b.c₂ = 0) ∧ mass N b.r₁ b.c₁ = c := by
  constructor
  · intro h
    have h' := h b.r₁ b.c₁ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩
    refine ⟨⟨fun j j1 j2 => (h _ _ ⟨⟨le_rfl, h1⟩, j1, j2⟩).trans h'.symm, fun p p1 p2 => (h _ _ ⟨⟨p1, p2⟩, le_rfl, h2⟩).trans h'.symm, List.countP_eq_zero.2 fun x hx => ?_⟩, h'⟩
    simp only [decide_eq_true_eq]
    intro hb
    have e := mass_here N hN x hx
    rw [h _ _ ⟨⟨by omega, by omega⟩, by omega, by omega⟩, h _ _ ⟨⟨by omega, by omega⟩, by omega, by omega⟩, h _ _ ⟨⟨by omega, by omega⟩, by omega, by omega⟩,
      h _ _ ⟨⟨by omega, by omega⟩, by omega, by omega⟩] at e
    exact h0 x hx (by omega)
  · rintro ⟨⟨g1, g2, g3⟩, g4⟩ p j ⟨⟨p1, p2⟩, j1, j2⟩
    have : inside N b.r₁ p b.c₁ j = 0 := by
      unfold inside at g3 ⊢
      rw [List.countP_eq_zero] at g3 ⊢
      intro x hx
      have := g3 x hx
      simp only [decide_eq_true_eq] at this ⊢
      omega
    have := mass_split N p1 j1 this
    have := g1 j j1 j2
    have := g2 p p1 p2
    omega

end RangeLIS.Curve
