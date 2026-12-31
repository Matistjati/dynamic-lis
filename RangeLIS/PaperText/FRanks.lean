import RangeLIS.PaperText.FHigh

/-!
# Lemma "Bad ranks" (a section of an earlier version of the text)

Only events that lie **in the slab** and have a height in `(x₁,z₂]` are counted, as the text says now.  The bound is
`256·#bad < 5Λ`; the proof even gives `4Λ`, since new and erased points together are at most `Λ/256`.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P₀ P : Finset Pt} {a b x₁ z₂ x z : ℤ}

/-- A point that is there at only one of two dates is the point of an event between them. -/
theorem runEv_diff : ∀ (es : List Ev) (P : Finset Pt) (c : Pt), (c ∈ runEv P es ↔ c ∉ P) → ∃ e ∈ es, e.c = c
  | [], P, c, h => by simp [runEv] at h
  | e :: es, P, c, h => by
    by_cases he : e.c = c
    · exact ⟨e, by simp, he⟩
    have h1 : c ∈ e.app P ↔ c ∈ P := by
      unfold Ev.app
      split_ifs
      · simp [Ne.symm he]
      · simp [Ne.symm he]
    obtain ⟨f, hf, e'⟩ := runEv_diff es (e.app P) c (by rw [h1]; exact h)
    exact ⟨f, List.mem_cons_of_mem _ hf, e'⟩

/-- New and erased points in the box, together, are at most as many as events in the box. -/
theorem diff_card (es : List Ev) (P : Finset Pt) (a b x₁ z₂ : ℤ) :
    (btw (runEv P es \ P) (a, x₁) (b, z₂)).card + (btw (P \ runEv P es) (a, x₁) (b, z₂)).card ≤
      (es.filter fun e => decide (e.InBox a b x₁ z₂)).length := by
  classical
  rw [← card_union_of_disjoint]
  · have : btw (runEv P es \ P) (a, x₁) (b, z₂) ∪ btw (P \ runEv P es) (a, x₁) (b, z₂) ⊆
        ((es.filter fun e => decide (e.InBox a b x₁ z₂)).map Ev.c).toFinset := by
      intro c hc
      have h1 : (c ∈ runEv P es ↔ c ∉ P) ∧ ((a, x₁) : Pt) ≺ c ∧ c ≤ (b, z₂) := by
        rw [mem_union, mem_btw, mem_btw, mem_sdiff, mem_sdiff] at hc
        tauto
      obtain ⟨e, he, rfl⟩ := runEv_diff es P c h1.1
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ?_⟩, rfl⟩
      exact ⟨h1.2.1.1, h1.2.2.1, h1.2.1.2, h1.2.2.2⟩
    refine (card_le_card this).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map]
  · rw [disjoint_left]
    intro c h1 h2
    rw [mem_btw, mem_sdiff] at h1 h2
    exact h1.1.2 h2.1.1

theorem btw_subset_btw {A : Finset Pt} {u v u' v' : Pt} (h1 : u' ≤ u) (h2 : v ≤ v') : btw A u v ⊆ btw A u' v' := by
  intro c hc
  rw [mem_btw] at *
  exact ⟨hc.1, ⟨lt_of_le_of_lt h1.1 hc.2.1.1, lt_of_le_of_lt h1.2 hc.2.1.2⟩, hc.2.2.trans h2⟩

/-- "fewer than `Λ/256` ranks have more than `256 m_*/Λ` points and are dropped". -/
theorem dropped_card (hΛ : 1 ≤ tr P₀ a b x₁ z₂) :
    256 * ((Icc 1 (tr P₀ a b x₁ z₂)).filter fun ρ => 256 * (span P₀ a b x₁ z₂).card <
      ((span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * tr P₀ a b x₁ z₂).card
      < tr P₀ a b x₁ z₂ := by
  set Λ := tr P₀ a b x₁ z₂
  set A := span P₀ a b x₁ z₂
  set D := (Icc 1 Λ).filter fun ρ => 256 * A.card < (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ
  have h1 : ∑ ρ ∈ D, (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card ≤ A.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    · intro r _ r' _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      rw [mem_filter] at hp hp'
      exact hne (hp.2.symm.trans hp'.2)
  have h2 : D.card * (256 * A.card + 1) ≤ A.card * Λ := by
    calc D.card * (256 * A.card + 1) = ∑ _ρ ∈ D, (256 * A.card + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ρ ∈ D, (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ :=
          sum_le_sum fun ρ hρ => (mem_filter.1 hρ).2
      _ = (∑ ρ ∈ D, (A.filter fun p => rank P₀ a b x₁ z₂ p = ρ).card) * Λ := by rw [sum_mul]
      _ ≤ A.card * Λ := Nat.mul_le_mul_right _ h1
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · rw [h0]; omega
  by_contra h3
  have h4 : A.card * Λ ≤ A.card * (256 * D.card) := Nat.mul_le_mul_left _ (not_lt.1 h3)
  have h5 : A.card * (256 * D.card) = D.card * (256 * A.card) := by ring
  have h6 : D.card * (256 * A.card + 1) = D.card * (256 * A.card) + D.card := by ring
  omega

/-- The count in whole numbers, with the sharper constant `4`. -/
theorem bad_ranks_nat (hab : a ≤ b) (hx : x₁ < z₂) (es : List Ev)
    (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ1 : 1 ≤ tr P₀ a b x₁ z₂)
    (hes : 256 * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂)
    (h1 : x₁ ≤ x) (h2 : x ≤ z) (h3 : z ≤ z₂)
    (hloss : 254 * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z) :
    256 * ((Icc 1 (tr P₀ a b x₁ z₂)).filter fun ρ =>
      ¬ Hits (runEv P₀ es) a b (layerAt P₀ a b x₁ z₂ ρ) x z).card < 4 * tr P₀ a b x₁ z₂ := by
  have _ := hx; have _ := hab; have _ := h2
  have hd := diff_card es P₀ a b x₁ z₂
  set P := runEv P₀ es
  set Λ := tr P₀ a b x₁ z₂
  have hP : OneEach P := hr.one h0
  have s1 : ((a, x₁) : Pt) ≤ (a, x) := ⟨le_rfl, h1⟩
  have s2 : ((b, z) : Pt) ≤ (b, z₂) := ⟨le_rfl, h3⟩
  -- the score at the second date
  have t1 : tr P₀ a b x z ≤ tr P a b x z + (btw (P₀ \ P) (a, x₁) (b, z₂)).card :=
    (ch_le_add_card (A := P) (B := P₀) _ _).trans
      (Nat.add_le_add_left (card_le_card (btw_subset_btw s1 s2)) _)
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw P (a, x) (b, z))
  -- the old points of a longest chain
  set O := C ∩ P₀
  have o1 : C.card ≤ O.card + (btw (P \ P₀) (a, x₁) (b, z₂)).card := by
    have k1 : C \ P₀ ⊆ btw (P \ P₀) (a, x₁) (b, z₂) := fun d hd => by
      rw [mem_sdiff] at hd
      have := mem_btw.1 (hC hd.1)
      exact btw_subset_btw s1 s2 (mem_btw.2 ⟨mem_sdiff.2 ⟨this.1, hd.2⟩, this.2⟩)
    have := card_le_card k1
    have : O.card + (C \ P₀).card = C.card := card_inter_add_card_sdiff C P₀
    omega
  have hO : ∀ p ∈ O, p ∈ span P₀ a b x₁ z₂ := fun p hp => by
    rw [mem_inter] at hp
    have := mem_btw.1 (hC hp.1)
    exact btw_subset_btw s1 s2 (mem_btw.2 ⟨hp.2, this.2⟩)
  -- they have different ranks
  have inj : (O.image (rank P₀ a b x₁ z₂)).card = O.card := by
    refine card_image_of_injOn fun p hp q hq hpq => ?_
    by_contra hne
    rcases hc p (mem_inter.1 hp).1 q (mem_inter.1 hq).1 hne with k | k
    · exact (rank_lt (hO p hp) (hO q hq) k).ne hpq
    · exact (rank_lt (hO q hq) (hO p hp) k).ne' hpq
  set D := (Icc 1 Λ).filter fun ρ => 256 * (span P₀ a b x₁ z₂).card <
      ((span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ
  have hD : 256 * D.card < Λ := dropped_card hΛ1
  have sub : ((Icc 1 Λ).filter fun ρ => ¬ Hits P a b (layerAt P₀ a b x₁ z₂ ρ) x z) ⊆
      (Icc 1 Λ \ O.image (rank P₀ a b x₁ z₂)) ∪ D := by
    intro ρ hρ
    rw [mem_filter] at hρ
    by_contra hn
    rw [mem_union, not_or] at hn
    have g1 : ρ ∈ O.image (rank P₀ a b x₁ z₂) := by
      by_contra h; exact hn.1 (mem_sdiff.2 ⟨hρ.1, h⟩)
    have g2 : ((span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ).card * Λ ≤
        256 * (span P₀ a b x₁ z₂).card := by
      by_contra h; exact hn.2 (mem_filter.2 ⟨hρ.1, not_le.1 h⟩)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 g1
    refine hρ.2 ⟨p, ?_, offer_of_chain hP.slotInj hC hc e (mem_inter.1 hp).1⟩
    unfold layerAt
    simp only
    rw [ite_eq_left g2]
    exact mem_filter.2 ⟨hO p hp, rfl⟩
  have c1 := (card_le_card sub).trans (card_union_le _ _)
  have c2 : (Icc 1 Λ \ O.image (rank P₀ a b x₁ z₂)).card + O.card = Λ := by
    have hs : O.image (rank P₀ a b x₁ z₂) ⊆ Icc 1 Λ := by
      intro ρ hρ
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hρ
      exact mem_Icc.2 (rank_bounds (hO p hp))
    have := card_sdiff_add_card_eq_card hs
    rw [inj, Nat.card_Icc] at this
    omega
  have e' : C.card = tr P a b x z := e
  omega

/-- **Lemma "Bad ranks".**  "Let a slab and heights `x₁ < z₂` be given.  Let `T₀` and `T` be the transfers of the slab at
two dates, let `Λ = T₀(x₁,z₂) ≥ 1`, and let there be at most `Λ/256` events between the two dates that lie *in the
slab* and have a height in `(x₁,z₂]`.  Take a pair with `x₁ ≤ x ≤ z ≤ z₂` and `T₀(x,z) ≥ Λ - (2/256)Λ`.  Then for
fewer than `(5/256)Λ` of the ranks `1,…,Λ`, the layer of this rank does not hit `(x,z)` at the second date."
Difference: none.  (`es` is the sequence of the events between the dates; each is possible when it comes.) -/
theorem lem_bad_ranks (a b x₁ z₂ : ℤ) (hab : a ≤ b) (hx : x₁ < z₂) (P₀ : Finset Pt) (es : List Ev)
    (h0 : OneEach P₀) (hr : OkRun P₀ es) (Λ : ℕ) (hΛ : Λ = tr P₀ a b x₁ z₂) (hΛ1 : 1 ≤ Λ)
    (hes : ((es.filter fun e => decide (e.InBox a b x₁ z₂)).length : ℝ) ≤ (Λ : ℝ) / 256)
    (x z : ℤ) (h1 : x₁ ≤ x) (h2 : x ≤ z) (h3 : z ≤ z₂)
    (hloss : (Λ : ℝ) - 2 / 256 * Λ ≤ tr P₀ a b x z) :
    (((Icc 1 Λ).filter fun ρ => ¬ Hits (runEv P₀ es) a b (layerAt P₀ a b x₁ z₂ ρ) x z).card : ℝ)
      < 5 / 256 * Λ := by
  subst hΛ
  have e1 : 256 * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂ := by
    have : (256 : ℝ) * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂ := by linarith
    exact_mod_cast this
  have e2 : 254 * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z := by
    have : (254 : ℝ) * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z := by linarith
    exact_mod_cast this
  have := bad_ranks_nat hab hx es h0 hr hΛ1 e1 h1 h2 h3 e2
  have h4 : (256 : ℝ) * ((Icc 1 (tr P₀ a b x₁ z₂)).filter fun ρ =>
      ¬ Hits (runEv P₀ es) a b (layerAt P₀ a b x₁ z₂ ρ) x z).card < 4 * tr P₀ a b x₁ z₂ := by exact_mod_cast this
  have h5 : (1 : ℝ) ≤ tr P₀ a b x₁ z₂ := by exact_mod_cast hΛ1
  linarith

end RangeLIS.PaperText.Below
