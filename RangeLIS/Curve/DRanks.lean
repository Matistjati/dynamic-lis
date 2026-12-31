import RangeLIS.Curve.DDefs

/-!
# Letter D: ranks and layers of B2, equation (23), and "at most `5δΛ` ranks miss" (B3)

**Paper:** `lem:cells`, `lem:terms`, `lem:dense`.

The argument is that of Lemma "Bad ranks" of paper 2 (`PaperText/FRanks.lean`), with any number `M` instead of 256.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open Finset RangeLIS.PaperText.Below

variable {P₀ : Finset Pt} {a b x₁ z₂ x j : ℤ} {M : ℕ}

/-- The ranks of the points of a chain are different. -/
theorem ranks_inj {C : Finset Pt} (h : C ⊆ span P₀ a b x₁ z₂) (hc : IsCh C) : (C.image (rank P₀ a b x₁ z₂)).card = C.card := by
  refine card_image_of_injOn fun p hp q hq hpq => ?_
  by_contra hne
  rcases hc p hp q hq hne with k | k
  · exact (rank_lt (h hp) (h hq) k).ne hpq
  · exact (rank_lt (h hq) (h hp) k).ne' hpq

theorem ranks_sub {C : Finset Pt} (h : C ⊆ span P₀ a b x₁ z₂) : C.image (rank P₀ a b x₁ z₂) ⊆ Icc 1 (tr P₀ a b x₁ z₂) := by
  intro ρ hρ
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hρ
  exact mem_Icc.2 (rank_bounds (h hp))

/-- "Their ranks run from 1 through `Λ`": every rank occurs, and no other one. -/
theorem ranks_all : (span P₀ a b x₁ z₂).image (rank P₀ a b x₁ z₂) = Icc 1 (tr P₀ a b x₁ z₂) := by
  refine Subset.antisymm (ranks_sub Subset.rfl) ?_
  obtain ⟨C, hC, hc, e⟩ := exists_len (span P₀ a b x₁ z₂)
  have : C.image (rank P₀ a b x₁ z₂) = Icc 1 (tr P₀ a b x₁ z₂) := eq_of_subset_of_card_le (ranks_sub hC) (by
    rw [ranks_inj hC hc, e, Nat.card_Icc]; exact le_of_eq rfl)
  rw [← this]
  exact image_subset_image hC

theorem mem_layer {ρ : ℕ} {p : Pt} (h : p ∈ layerAt M P₀ a b x₁ z₂ ρ) : p ∈ span P₀ a b x₁ z₂ ∧ rank P₀ a b x₁ z₂ p = ρ := by
  unfold layerAt at h
  simp only at h
  split_ifs at h
  · exact mem_filter.1 h
  · simp at h

/-- **(23)**, `r ≤ M m_C / Λ`, and "points of equal rank are an antichain". -/
theorem layer_small (χ : ℕ) :
    (drawn M P₀ a b x₁ z₂ χ).card * tr P₀ a b x₁ z₂ ≤ M * (span P₀ a b x₁ z₂).card ∧ ∀ p ∈ drawn M P₀ a b x₁ z₂ χ, ∀ q ∈ drawn M P₀ a b x₁ z₂ χ, ¬ p ≺ q := by
  unfold drawn
  constructor
  · unfold layerAt
    simp only
    split_ifs with h
    · exact h
    · simp
  · intro p hp q hq h
    have h1 := mem_layer hp
    have h2 := mem_layer hq
    have := rank_lt h1.1 h2.1 h
    omega

/-- "Fewer than `δΛ` ranks were discarded for size." -/
theorem ranks_discarded (hΛ : 1 ≤ tr P₀ a b x₁ z₂) :
    M * ((Icc 1 (tr P₀ a b x₁ z₂)).filter fun ρ => M * (span P₀ a b x₁ z₂).card < ((span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * tr P₀ a b x₁ z₂).card < tr P₀ a b x₁ z₂ := by
  set Λ := tr P₀ a b x₁ z₂
  set A := span P₀ a b x₁ z₂
  set D := (Icc 1 Λ).filter fun ρ => M * A.card < (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ
  have h1 : ∑ ρ ∈ D, (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card ≤ A.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    · intro r _ r' _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      rw [mem_filter] at hp hp'
      exact hne (hp.2.symm.trans hp'.2)
  have h2 : D.card * (M * A.card + 1) ≤ A.card * Λ := by
    calc D.card * (M * A.card + 1) = ∑ _ρ ∈ D, (M * A.card + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ρ ∈ D, (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ := sum_le_sum fun ρ hρ => (mem_filter.1 hρ).2
      _ = (∑ ρ ∈ D, (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card) * Λ := by rw [sum_mul]
      _ ≤ A.card * Λ := Nat.mul_le_mul_right _ h1
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · rw [h0]; omega
  by_contra h3
  have h4 : A.card * Λ ≤ A.card * (M * D.card) := Nat.mul_le_mul_left _ (not_lt.1 h3)
  have h5 : A.card * (M * D.card) = D.card * (M * A.card) := by ring
  have h6 : D.card * (M * A.card + 1) = D.card * (M * A.card) + D.card := by ring
  omega

/-- "Thus at most `5δΛ` ranks miss." The proof gives 4: new and erased points together are at most `δΛ`. -/
theorem ranks_miss (hM : 1 ≤ M) (es : List Ev) (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ : 1 ≤ tr P₀ a b x₁ z₂)
    (hes : M * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂) (h1 : x₁ ≤ x) (h3 : j ≤ z₂)
    (loss : M * tr P₀ a b x₁ z₂ ≤ M * tr P₀ a b x j + 2 * tr P₀ a b x₁ z₂) :
    M * ((Icc 1 (tr P₀ a b x₁ z₂)).filter fun ρ => ¬ Hits (runEv P₀ es) a b (layerAt M P₀ a b x₁ z₂ ρ) x j).card ≤ 5 * tr P₀ a b x₁ z₂ := by
  have _ := hM
  have hd := diff_card es P₀ a b x₁ z₂
  set P := runEv P₀ es
  set Λ := tr P₀ a b x₁ z₂
  have hP : OneEach P := hr.one h0
  have s1 : ((a, x₁) : Pt) ≤ (a, x) := ⟨le_rfl, h1⟩
  have s2 : ((b, j) : Pt) ≤ (b, z₂) := ⟨le_rfl, h3⟩
  have t1 : tr P₀ a b x j ≤ tr P a b x j + (btw (P₀ \ P) (a, x₁) (b, z₂)).card :=
    (ch_le_add_card (A := P) (B := P₀) _ _).trans (Nat.add_le_add_left (card_le_card (btw_subset_btw s1 s2)) _)
  -- "take a longest chain of the pair at the later date", and its old points
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw P (a, x) (b, j))
  set O := C ∩ P₀
  have o1 : C.card ≤ O.card + (btw (P \ P₀) (a, x₁) (b, z₂)).card := by
    have k1 : C \ P₀ ⊆ btw (P \ P₀) (a, x₁) (b, z₂) := fun d hd => by
      rw [mem_sdiff] at hd
      have := mem_btw.1 (hC hd.1)
      exact btw_subset_btw s1 s2 (mem_btw.2 ⟨mem_sdiff.2 ⟨this.1, hd.2⟩, this.2⟩)
    have := card_le_card k1
    have : O.card + (C \ P₀).card = C.card := card_inter_add_card_sdiff C P₀
    omega
  have hO : O ⊆ span P₀ a b x₁ z₂ := fun p hp => by
    rw [mem_inter] at hp
    have := mem_btw.1 (hC hp.1)
    exact btw_subset_btw s1 s2 (mem_btw.2 ⟨hp.2, this.2⟩)
  have inj := ranks_inj hO (hc.subset inter_subset_left)
  set D := (Icc 1 Λ).filter fun ρ => M * (span P₀ a b x₁ z₂).card < ((span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ
  have hD : M * D.card < Λ := ranks_discarded hΛ
  have sub : ((Icc 1 Λ).filter fun ρ => ¬ Hits P a b (layerAt M P₀ a b x₁ z₂ ρ) x j) ⊆ (Icc 1 Λ \ O.image (rank P₀ a b x₁ z₂)) ∪ D := by
    intro ρ hρ
    rw [mem_filter] at hρ
    by_contra hn
    rw [mem_union, not_or] at hn
    have g1 : ρ ∈ O.image (rank P₀ a b x₁ z₂) := by
      by_contra h; exact hn.1 (mem_sdiff.2 ⟨hρ.1, h⟩)
    have g2 : ((span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ ≤ M * (span P₀ a b x₁ z₂).card := by
      by_contra h; exact hn.2 (mem_filter.2 ⟨hρ.1, not_le.1 h⟩)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 g1
    refine hρ.2 ⟨p, ?_, offer_of_chain hP.slotInj hC hc e (mem_inter.1 hp).1⟩
    unfold layerAt
    simp only
    rw [ite_eq_left g2]
    exact mem_filter.2 ⟨hO hp, rfl⟩
  have c1 := (card_le_card sub).trans (card_union_le _ _)
  have c2 : (Icc 1 Λ \ O.image (rank P₀ a b x₁ z₂)).card + O.card = Λ := by
    have : (Icc 1 Λ \ O.image (rank P₀ a b x₁ z₂)).card + (O.image (rank P₀ a b x₁ z₂)).card = (Icc 1 Λ).card := card_sdiff_add_card_eq_card (ranks_sub hO)
    rwa [inj, Nat.card_Icc, Nat.add_sub_cancel] at this
  have e' : C.card = tr P a b x j := e
  -- the numbers
  set B := ((Icc 1 Λ).filter fun ρ => ¬ Hits P a b (layerAt M P₀ a b x₁ z₂ ρ) x j).card
  set E := (es.filter fun e => decide (e.InBox a b x₁ z₂)).length
  have fin : B + tr P₀ a b x j ≤ Λ + E + D.card := by omega
  have fin' := Nat.mul_le_mul_left M fin
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at fin'
  omega

end RangeLIS.Curve.Sample
