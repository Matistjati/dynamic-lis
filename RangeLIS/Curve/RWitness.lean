import RangeLIS.Curve.RView

/-!
# R4, the new witnesses

**Paper:** `lem:renew`.

"let `u'(p)` be the projection of `u(p)` onto the interval of minima of `f'_p`. … Therefore `u'` is nondecreasing."  `clamp u x y` is the projection onto `x ≤ j < y`.

* `sits_wins`: the minima of `f_p = G - M p ·` are the winners of the transpose at `p`.
* `moved_card`: "On changed rows there are `O(k)` distinct new witness values. For a strict movement to the right, with `z = u'(p) > u(p)`, we have `f_p(z - 1) ≤ f_p(z)` and `f'_p(z - 1) > f'_p(z)` … Thus the difference has a jump on that adjacent pair. Choose one row for each distinct such `z`. The segments … are ordered …
  Each mask accounts for at most two partial segments. For a strict movement left use `[z, z + 1]`."
* `new_witnesses`: the same for a sequence of `k` steps of the matrix and `h` of the weights, at most `8 (k + h)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits SitEnds Up clamp ends_up ends_ne witness_up witness_sits rises falls)

variable {r₀ r₁ c₀ c₁ : ℤ} {M M' : Mat} {b b' G G' H H' : ℤ → ℤ} {K : ℕ} {u x y : ℤ → ℤ}

/-- The minima of `G - M p ·` are the winners of the transpose at `p`. -/
theorem sits_wins (hH : Top (full c₀ c₁ r₀ r₁) (fun j => -G j) (flip M) H) {p j : ℤ} (hp : r₀ ≤ p ∧ p ≤ r₁) :
    Wins (full c₀ c₁ r₀ r₁) (fun j => -G j) (flip M) H j p ↔ Sits (full r₀ r₁ c₀ c₁) M G p j := by
  have le : ∀ i, c₀ ≤ i ∧ i ≤ c₁ → -G i + M p i ≤ H p := fun i hi => hH.le i p (feas_full.2 ⟨hi, hp⟩)
  constructor
  · rintro ⟨f, e⟩
    refine ⟨feas_full.2 ⟨hp, (feas_full.1 f).1⟩, fun i f' => ?_⟩
    have := le i (feas_full.1 f').2
    simp only [flip] at e; omega
  · rintro ⟨f, h⟩
    have f' := (feas_full.1 f).2
    refine ⟨feas_full.2 ⟨f', hp⟩, ?_⟩
    obtain ⟨i, fi, e⟩ := hH.hit p (col_full.2 hp)
    have a1 := h i (feas_full.2 ⟨hp, (feas_full.1 fi).1⟩)
    have a2 := le j f'
    simp only [flip] at e ⊢; omega

/-- As many numbers as ordered boxes that are not constant. -/
theorem card_nonflat {S : Shape} {D : Mat} (hD : Masks S K D) {V : Finset ℤ} (f : ℤ → Box) (hin : ∀ z ∈ V, (f z).In S)
    (hord : ∀ z ∈ V, ∀ z' ∈ V, z < z' → (f z).r₂ ≤ (f z').r₁ ∧ (f z).c₂ ≤ (f z').c₁) (hn : ∀ z ∈ V, ¬ Flat D (f z)) : V.card ≤ 2 * K := by
  classical
  have mem : ∀ z ∈ V.sort (· ≤ ·), z ∈ V := fun z hz => (Finset.mem_sort _).1 hz
  have lt : (V.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort V).pairwise
  have := hD.nonflat (L := (V.sort (· ≤ ·)).map f) (List.pairwise_map.2 (lt.imp_of_mem fun {z z'} h h' l => hord z (mem z h) z' (mem z' h') l))
    fun b hb => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb; exact hin z (mem z hz)
  rw [List.countP_eq_length.2 fun b hb => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb; simpa using hn z (mem z hz), List.length_map, Finset.length_sort] at this
  exact this

/-- **The number of distinct new witnesses** that differ from the old ones. -/
theorem moved_card (hc : c₀ ≤ c₁) (hM : Rising (full r₀ r₁ c₀ c₁) M) (hM' : Rising (full r₀ r₁ c₀ c₁) M') (hG : Top (full r₀ r₁ c₀ c₁) b M G)
    (hD : Masks (full c₀ c₁ r₀ r₁) K (change (fun j => -G j) (fun j => -G' j) (flip M) (flip M'))) (hu : ∀ p, r₀ ≤ p → p ≤ r₁ → Sits (full r₀ r₁ c₀ c₁) M G p (u p))
    (mono : Up (full r₀ r₁ c₀ c₁) u) (hI : SitEnds (full r₀ r₁ c₀ c₁) M' G' x y) :
    (((Finset.Icc r₀ r₁).filter fun p => clamp (u p) (x p) (y p) ≠ u p).image fun p => clamp (u p) (x p) (y p)).card ≤ 4 * K := by
  classical
  have hS := full_good (r₀ := r₀) (r₁ := r₁) hc
  have up := witness_up mono (ends_up hS hM' hI).1 (ends_up hS hM' hI).2
  have order : ∀ p q, r₀ ≤ p ∧ p ≤ r₁ → r₀ ≤ q ∧ q ≤ r₁ → clamp (u p) (x p) (y p) < clamp (u q) (x q) (y q) → p ≤ q := fun p q hp hq h => by
    by_contra c
    have := up q p (row_full.2 hq) (row_full.2 hp) (by omega)
    simp only at this; omega
  have facts : ∀ p, r₀ ≤ p ∧ p ≤ r₁ → Sits (full r₀ r₁ c₀ c₁) M' G' p (clamp (u p) (x p) (y p)) ∧ x p < y p := fun p hp =>
    ⟨witness_sits hS hI (row_full.2 hp) _, ends_ne hS hI (row_full.2 hp)⟩
  have col : ∀ p j, r₀ ≤ p ∧ p ≤ r₁ → Sits (full r₀ r₁ c₀ c₁) M' G' p j → c₀ ≤ j ∧ j ≤ c₁ := fun p j _ h => (feas_full.1 h.1).2
  -- the two directions
  set right := (Finset.Icc r₀ r₁).filter fun p => u p < clamp (u p) (x p) (y p) with hright
  set left := (Finset.Icc r₀ r₁).filter fun p => clamp (u p) (x p) (y p) < u p with hleft
  have cover : ((Finset.Icc r₀ r₁).filter fun p => clamp (u p) (x p) (y p) ≠ u p).image (fun p => clamp (u p) (x p) (y p)) ⊆
      right.image (fun p => clamp (u p) (x p) (y p)) ∪ left.image fun p => clamp (u p) (x p) (y p) := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union, hright, hleft] at hz ⊢
    obtain ⟨p, ⟨h1, h2⟩, h3⟩ := hz
    rcases lt_or_gt_of_ne h2 with h | h
    · exact Or.inr ⟨p, ⟨h1, h⟩, h3⟩
    · exact Or.inl ⟨p, ⟨h1, h⟩, h3⟩
  have pick : ∀ A : Finset ℤ, ∃ q : ℤ → ℤ, ∀ z ∈ A.image fun p => clamp (u p) (x p) (y p), q z ∈ A ∧ clamp (u (q z)) (x (q z)) (y (q z)) = z := fun A => by
    have : ∀ z, ∃ q, z ∈ A.image (fun p => clamp (u p) (x p) (y p)) → q ∈ A ∧ clamp (u q) (x q) (y q) = z := fun z => by
      by_cases hz : z ∈ A.image fun p => clamp (u p) (x p) (y p)
      · obtain ⟨q, h1, h2⟩ := Finset.mem_image.1 hz; exact ⟨q, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose q hq using this
    exact ⟨q, hq⟩
  have r : (right.image fun p => clamp (u p) (x p) (y p)).card ≤ 2 * K := by
    obtain ⟨q, hq⟩ := pick right
    have info : ∀ z ∈ right.image fun p => clamp (u p) (x p) (y p), (r₀ ≤ q z ∧ q z ≤ r₁) ∧ u (q z) < z ∧ clamp (u (q z)) (x (q z)) (y (q z)) = z := fun z hz => by
      obtain ⟨h1, h2⟩ := hq z hz
      simp only [hright, Finset.mem_filter, Finset.mem_Icc, h2] at h1
      exact ⟨h1.1, h1.2, h2⟩
    refine card_nonflat hD (fun z => ⟨z - 1, z, q z, q z⟩) (fun z hz => ?_) (fun z hz z' hz' lt => ?_) fun z hz => ?_
    · obtain ⟨h1, h2, h3⟩ := info z hz
      have a1 := col _ _ h1 (facts _ h1).1
      have a2 := (feas_full.1 (hu _ h1.1 h1.2).1).2
      refine box_full.2 ⟨⟨by simp only; omega, le_rfl⟩, ⟨by simp only; omega, by simp only; omega⟩, h1.1, h1.2⟩
    · obtain ⟨h1, -, h3⟩ := info z hz
      obtain ⟨h1', -, h3'⟩ := info z' hz'
      exact ⟨by simp only; omega, order (q z) (q z') h1 h1' (by omega)⟩
    · rintro ⟨c, hc'⟩
      obtain ⟨h1, h2, h3⟩ := info z hz
      obtain ⟨s1, s2⟩ := facts _ h1
      have a2 := (feas_full.1 (hu _ h1.1 h1.2).1).2
      rw [h3] at s1
      have a1 := col _ _ h1 s1
      have e : z = x (q z) := by unfold clamp at h3; omega
      have f : (full r₀ r₁ c₀ c₁).Feas (q z) (z - 1) := feas_full.2 ⟨h1, by omega⟩
      have n : ¬ Sits (full r₀ r₁ c₀ c₁) M' G' (q z) (z - 1) := fun h => by have := ((hI _ (row_full.2 h1) _).1 h).1; omega
      have old := rises hS hM hG (hu _ h1.1 h1.2) (s1.1) (by omega : u (q z) ≤ z - 1) (by omega)
      have new : G' z - M' (q z) z < G' (z - 1) - M' (q z) (z - 1) := lt_of_le_of_ne (s1.2 _ f) fun e' => n ⟨f, fun i fi => by have := s1.2 i fi; omega⟩
      have b1 := hc' (z - 1) (q z) (by simp only [Box.Has]; omega)
      have b2 := hc' z (q z) (by simp only [Box.Has]; omega)
      simp only [change, flip] at b1 b2
      omega
  have l : (left.image fun p => clamp (u p) (x p) (y p)).card ≤ 2 * K := by
    obtain ⟨q, hq⟩ := pick left
    have info : ∀ z ∈ left.image fun p => clamp (u p) (x p) (y p), (r₀ ≤ q z ∧ q z ≤ r₁) ∧ z < u (q z) ∧ clamp (u (q z)) (x (q z)) (y (q z)) = z := fun z hz => by
      obtain ⟨h1, h2⟩ := hq z hz
      simp only [hleft, Finset.mem_filter, Finset.mem_Icc, h2] at h1
      exact ⟨h1.1, h1.2, h2⟩
    refine card_nonflat hD (fun z => ⟨z, z + 1, q z, q z⟩) (fun z hz => ?_) (fun z hz z' hz' lt => ?_) fun z hz => ?_
    · obtain ⟨h1, h2, h3⟩ := info z hz
      have a1 := col _ _ h1 (facts _ h1).1
      have a2 := (feas_full.1 (hu _ h1.1 h1.2).1).2
      refine box_full.2 ⟨⟨by simp only; omega, le_rfl⟩, ⟨by simp only; omega, by simp only; omega⟩, h1.1, h1.2⟩
    · obtain ⟨h1, -, h3⟩ := info z hz
      obtain ⟨h1', -, h3'⟩ := info z' hz'
      exact ⟨by simp only; omega, order (q z) (q z') h1 h1' (by omega)⟩
    · rintro ⟨c, hc'⟩
      obtain ⟨h1, h2, h3⟩ := info z hz
      obtain ⟨s1, s2⟩ := facts _ h1
      have a2 := (feas_full.1 (hu _ h1.1 h1.2).1).2
      rw [h3] at s1
      have a1 := col _ _ h1 s1
      have e : z = y (q z) - 1 := by unfold clamp at h3; omega
      have f : (full r₀ r₁ c₀ c₁).Feas (q z) (z + 1) := feas_full.2 ⟨h1, by omega⟩
      have n : ¬ Sits (full r₀ r₁ c₀ c₁) M' G' (q z) (z + 1) := fun h => by have := ((hI _ (row_full.2 h1) _).1 h).2; omega
      have old := falls hS hM hG (hu _ h1.1 h1.2) (s1.1) (by omega : z ≤ z + 1) (by omega)
      have new : G' z - M' (q z) z < G' (z + 1) - M' (q z) (z + 1) := lt_of_le_of_ne (s1.2 _ f) fun e' => n ⟨f, fun i fi => by have := s1.2 i fi; omega⟩
      have b1 := hc' (z + 1) (q z) (by simp only [Box.Has]; omega)
      have b2 := hc' z (q z) (by simp only [Box.Has]; omega)
      simp only [change, flip] at b1 b2
      omega
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

/-- The change of the weighted entries of the transpose is a sum of masks, for any new maximum. -/
theorem turned_masks (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) {k : ℕ} (h : Path (full r₀ r₁ c₀ c₁) k M M') (ws : List (Bool × ℤ × ℤ)) (hG : Top (full r₀ r₁ c₀ c₁) b M G)
    (hG' : Top (full r₀ r₁ c₀ c₁) (fun p => b p + total ws p) M' G') :
    ∃ K, K ≤ 2 * (k + ws.length) ∧ Masks (full c₀ c₁ r₀ r₁) K (change (fun j => -G j) (fun j => -G' j) (flip M) (flip M')) := by
  obtain ⟨G₁, h1, h2⟩ := exists_top_off hr hc (fun p => b p + total ws p) M' G
  obtain ⟨K, hK, hP⟩ := turned_path hr hc h ws hG h1 h2
  refine ⟨K, hK, hP.masks.congr fun j p f => ?_⟩
  have hj := (feas_full.1 f).1
  have e : G' j = G₁ j := by
    obtain ⟨q, f1, e1⟩ := hG'.hit j (col_full.2 hj)
    obtain ⟨q', f2, e2⟩ := h1.hit j (col_full.2 hj)
    have := hG'.le q' j f2
    have := h1.le q j f1
    omega
  simp only [change, weighted, e]; ring

/-- **"On changed rows there are `O(k)` distinct new witness values."** -/
theorem new_witnesses (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) {k : ℕ} (ws : List (Bool × ℤ × ℤ)) (hM : Path (full r₀ r₁ c₀ c₁) k M M') (hG : Top (full r₀ r₁ c₀ c₁) b M G)
    (hG' : Top (full r₀ r₁ c₀ c₁) (fun p => b p + total ws p) M' G') (hu : ∀ p, r₀ ≤ p → p ≤ r₁ → Sits (full r₀ r₁ c₀ c₁) M G p (u p))
    (mono : Up (full r₀ r₁ c₀ c₁) u) (hI : SitEnds (full r₀ r₁ c₀ c₁) M' G' x y) :
    (((Finset.Icc r₀ r₁).filter fun p => clamp (u p) (x p) (y p) ≠ u p).image fun p => clamp (u p) (x p) (y p)).card ≤ 8 * (k + ws.length) := by
  obtain ⟨K, hK, hD⟩ := turned_masks hr hc hM ws hG hG'
  have := moved_card hc hM.rising.1 hM.rising.2 hG hD hu mono hI
  omega

end RangeLIS.Curve
