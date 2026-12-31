import RangeLIS.PaperText.FTerms

/-!
# High rectangles: loss, ranks, offers

`high_loss`: Lemma "Terms"(b), `Λ ≥ 256V` and equation (loss).  `offer_le`: equation (offer), no pivot offers too
much.  `rank_lt`: ranks grow along a chain, so points of one rank form an antichain (`layer_anti`).  `layer_card`:
a layer has at most `256 m_*/Λ` pivots.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P₀ P : Finset Pt} {a b x₁ z₂ x z : ℤ} {Pm V : ℕ}

theorem termsAux_high : ∀ (k : ℕ) (α β : ℤ) (η : Term), η ∈ termsAux P₀ a b Pm V k α β → η.isHigh →
    ∃ α' β', α ≤ α' ∧ β' ≤ β ∧ α' < β' ∧ η ∈ highs P₀ a b V α' β'
  | 0, α, β, η, h, hh => by
    simp only [termsAux, mem_singleton] at h; subst h; simp [Term.isHigh] at hh
  | k + 1, α, β, η, h, hh => by
    unfold termsAux at h
    split_ifs at h with hc
    · simp only [mem_singleton] at h; subst h; simp [Term.isHigh] at hh
    have hm := mid_bounds (split_lt hc)
    simp only [mem_union, mem_insert] at h
    rcases h with (rfl | h) | h | h
    · simp [Term.isHigh] at hh
    · exact ⟨α, β, le_rfl, le_rfl, split_lt hc, h⟩
    · obtain ⟨α', β', h1, h2, h3, h4⟩ := termsAux_high k _ _ η h hh
      exact ⟨α', β', by omega, by omega, h3, h4⟩
    · obtain ⟨α', β', h1, h2, h3, h4⟩ := termsAux_high k _ _ η h hh
      exact ⟨α', β', by omega, by omega, h3, h4⟩

/-- Lemma "Terms"(b) for a high rectangle: `Λ = T₀(x₁,z₂) ≥ 256V`, and `T₀(x,z) ≥ Λ - (2/256)Λ` for its pairs. -/
theorem high_loss (hP : SlotInj P₀) (hab : a ≤ b) (hV : 1 ≤ V) {xm xp : ℤ} {η : Term}
    (hη : η ∈ terms P₀ a b Pm V xm xp) (hh : η.isHigh) (hm : η.Mem P₀ a b V x z) :
    256 * V ≤ tr P₀ a b (η.x₁ P₀ a b V) (η.z₂ P₀ a b V) ∧
    254 * tr P₀ a b (η.x₁ P₀ a b V) (η.z₂ P₀ a b V) ≤ 256 * tr P₀ a b x z ∧
    η.x₁ P₀ a b V < η.z₂ P₀ a b V := by
  obtain ⟨α, β, -, -, hlt, hi⟩ := termsAux_high _ _ _ η hη hh
  obtain ⟨x', z', -, -, -, -, big, rfl⟩ := mem_highs.1 hi
  set η : Term := .high α β (cls V (tr P₀ a b x' (mid α β))) (cls V (tr P₀ a b (mid α β) z')) with hηd
  set μ := mid α β
  have m1 : lo (η.rows P₀ a b V) ∈ η.rows P₀ a b V := lo_mem ⟨x, hm.1⟩
  have m2 : Below.hi (η.ends P₀ a b V) ∈ η.ends P₀ a b V := hi_mem ⟨z, hm.2.1⟩
  have l1 := lo_le hm.1
  have l2 := le_hi hm.2.1
  change 256 * V ≤ tr P₀ a b (lo (η.rows P₀ a b V)) (Below.hi (η.ends P₀ a b V)) ∧
    254 * tr P₀ a b (lo (η.rows P₀ a b V)) (Below.hi (η.ends P₀ a b V)) ≤ 256 * tr P₀ a b x z ∧
    lo (η.rows P₀ a b V) < Below.hi (η.ends P₀ a b V)
  set X₁ := lo (η.rows P₀ a b V)
  set Z₂ := Below.hi (η.ends P₀ a b V)
  obtain ⟨hx, hz, -⟩ := hm
  simp only [hηd, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc] at hx hz m1 m2
  have hX : tr P₀ a b X₁ μ ≤ tr P₀ a b X₁ Z₂ := tr_mono_end m2.1.1
  have hZ : tr P₀ a b μ Z₂ ≤ tr P₀ a b X₁ Z₂ := tr_mono_start m1.1.2.le
  have hbig : 256 * V ≤ tr P₀ a b X₁ Z₂ := by
    by_contra hs
    refine big ⟨?_, ?_⟩
    · rw [← cls_lt_iff hV, ← m1.2, cls_lt_iff hV]; exact hX.trans_lt (not_le.1 hs)
    · rw [← cls_lt_iff hV, ← m2.2, cls_lt_iff hV]; exact hZ.trans_lt (not_le.1 hs)
  have c1 := cls_close hV (show cls V (tr P₀ a b x μ) = cls V (tr P₀ a b X₁ μ) by rw [hx.2, m1.2])
    (tr_mono_start l1)
  have c2 := cls_close hV (show cls V (tr P₀ a b μ z) = cls V (tr P₀ a b μ Z₂) by rw [hz.2, m2.2])
    (tr_mono_end l2)
  have k1 := tr_cross (a := a) (b := b) (x := X₁) (x' := x) (z := μ) (z' := Z₂) hP hab l1 hx.1.2.le m2.1.1
  have k2 := tr_cross (a := a) (b := b) (x := x) (x' := μ) (z := z) (z' := Z₂) hP hab hx.1.2.le hz.1.1 l2
  have n1 : tr P₀ a b x μ ≤ tr P₀ a b X₁ μ := tr_mono_start l1
  have n2 : tr P₀ a b μ z ≤ tr P₀ a b μ Z₂ := tr_mono_end l2
  exact ⟨hbig, by omega, by omega⟩

/-! ### Offers -/

/-- Equation (offer): `ch((a,x),p) + ch(p,(b,z)) ≤ T(x,z)` for a pivot of the slab with `x ≤ p₂ ≤ z`. -/
theorem offer_le (hP : SlotInj P) {p : Pt} (h1 : a ≤ p.1) (h2 : p.1 ≤ b) (h3 : x ≤ p.2) (h4 : p.2 ≤ z) :
    offer P a b x z p ≤ tr P a b x z := ch_join hP ⟨h1, h3⟩ ⟨h2, h4⟩

/-- A point on a longest chain offers the whole score. -/
theorem offer_of_chain (hP : SlotInj P) {C : Finset Pt} (hC : C ⊆ btw P (a, x) (b, z)) (hc : IsCh C)
    (e : C.card = tr P a b x z) {p : Pt} (hp : p ∈ C) :
    x ≤ p.2 ∧ p.2 ≤ z ∧ offer P a b x z p = tr P a b x z := by
  have hp' := mem_btw.1 (hC hp)
  refine ⟨hp'.2.1.2.le, hp'.2.2.2, le_antisymm (offer_le hP hp'.2.1.1.le hp'.2.2.1 hp'.2.1.2.le hp'.2.2.2) ?_⟩
  have h1 : C.filter (fun c => c ≤ p) ⊆ btw P (a, x) p := fun d hd => by
    rw [mem_filter] at hd
    have := mem_btw.1 (hC hd.1)
    exact mem_btw.2 ⟨this.1, this.2.1, hd.2⟩
  have h2 : C.filter (fun c => ¬ c ≤ p) ⊆ btw P p (b, z) := fun d hd => by
    rw [mem_filter] at hd
    have := mem_btw.1 (hC hd.1)
    refine mem_btw.2 ⟨this.1, ?_, this.2.2⟩
    rcases hc d hd.1 p hp (fun h => hd.2 (h ▸ le_rfl)) with k | k
    · exact absurd ⟨k.1.le, k.2.le⟩ hd.2
    · exact k
  have h3 := le_len h1 (hc.subset (filter_subset _ _))
  have h4 := le_len h2 (hc.subset (filter_subset _ _))
  have h5 := card_filter_add_card_filter_not (s := C) (fun c => c ≤ p)
  unfold offer ch at *
  omega

/-! ### Ranks and layers -/

theorem exists_rank {p : Pt} (hp : p ∈ span P₀ a b x₁ z₂) : ∃ C ⊆ span P₀ a b x₁ z₂, IsCh C ∧ p ∈ C ∧
    (∀ c ∈ C, c ≤ p) ∧ C.card = rank P₀ a b x₁ z₂ p := by
  have hne : ((span P₀ a b x₁ z₂).powerset.filter fun C => IsCh C ∧ p ∈ C ∧ ∀ c ∈ C, c ≤ p).Nonempty := by
    refine ⟨{p}, ?_⟩
    simp only [mem_filter, mem_powerset, singleton_subset_iff, mem_singleton, forall_eq, le_refl, and_true]
    exact ⟨hp, by intro c hc d hd h; simp_all⟩
  obtain ⟨C, hC, e⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_powerset] at hC
  exact ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, e.symm⟩

theorem le_rank {p : Pt} {C : Finset Pt} (h1 : C ⊆ span P₀ a b x₁ z₂) (h2 : IsCh C) (h3 : p ∈ C)
    (h4 : ∀ c ∈ C, c ≤ p) : C.card ≤ rank P₀ a b x₁ z₂ p :=
  Finset.le_sup (f := Finset.card) (by simp only [mem_filter, mem_powerset]; exact ⟨h1, h2, h3, h4⟩)

/-- "The ranks are between `1` and `Λ`". -/
theorem rank_bounds {p : Pt} (hp : p ∈ span P₀ a b x₁ z₂) :
    1 ≤ rank P₀ a b x₁ z₂ p ∧ rank P₀ a b x₁ z₂ p ≤ tr P₀ a b x₁ z₂ := by
  obtain ⟨C, h1, h2, h3, -, h5⟩ := exists_rank hp
  exact ⟨h5 ▸ card_pos.2 ⟨p, h3⟩, h5 ▸ le_len h1 h2⟩

/-- Along a chain the rank grows. -/
theorem rank_lt {p q : Pt} (hp : p ∈ span P₀ a b x₁ z₂) (hq : q ∈ span P₀ a b x₁ z₂) (h : p ≺ q) :
    rank P₀ a b x₁ z₂ p < rank P₀ a b x₁ z₂ q := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_rank hp
  have lt : ∀ c ∈ C, c ≺ q := fun c hc => ⟨(h4 c hc).1.trans_lt h.1, (h4 c hc).2.trans_lt h.2⟩
  have hn : q ∉ C := fun hc => lt_irrefl _ (lt q hc).1
  have := le_rank (p := q) (C := insert q C) (insert_subset hq h1) (by
    intro c hc d hd hne
    rw [mem_insert] at hc hd
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · exact absurd rfl hne
    · exact .inr (lt d hd)
    · exact .inl (lt c hc)
    · exact h2 c hc d hd hne) (mem_insert_self _ _) (by
    intro c hc
    rw [mem_insert] at hc
    rcases hc with rfl | hc
    · exact le_rfl
    · exact ⟨(lt c hc).1.le, (lt c hc).2.le⟩)
  rw [card_insert_of_notMem hn] at this
  omega

theorem mem_layerAt {ρ : ℕ} {p : Pt} (h : p ∈ layerAt P₀ a b x₁ z₂ ρ) :
    p ∈ span P₀ a b x₁ z₂ ∧ rank P₀ a b x₁ z₂ p = ρ := by
  unfold layerAt at h
  simp only at h
  split_ifs at h
  · exact mem_filter.1 h
  · simp at h

/-- "points of equal rank form an antichain". -/
theorem layer_anti {ρ : ℕ} {p q : Pt} (hp : p ∈ layerAt P₀ a b x₁ z₂ ρ) (hq : q ∈ layerAt P₀ a b x₁ z₂ ρ) :
    ¬ p ≺ q := fun h => by
  have h1 := mem_layerAt hp
  have h2 := mem_layerAt hq
  have := rank_lt h1.1 h2.1 h
  omega

/-- A layer has at most `256 m_* / Λ` pivots. -/
theorem layer_card (ρ : ℕ) :
    (layerAt P₀ a b x₁ z₂ ρ).card * tr P₀ a b x₁ z₂ ≤ 256 * (span P₀ a b x₁ z₂).card := by
  unfold layerAt
  simp only
  split_ifs with h
  · exact h
  · simp

/-- Equation (high-query) in general: if one of the layers hits the pair, the best offer of all pivots of all layers
is `T(x,z)`. -/
theorem best_offer {Q : ℕ} (hP : SlotInj P) (L : Fin Q → Finset Pt) (hL : ∀ q, ∀ p ∈ L q, a ≤ p.1 ∧ p.1 ≤ b)
    (h : ∃ q, Hits P a b (L q) x z) :
    IsGreatest {o : ℕ | ∃ q, ∃ p ∈ L q, x ≤ p.2 ∧ p.2 ≤ z ∧ o = ch P (a, x) p + ch P p (b, z)}
      (tr P a b x z) := by
  constructor
  · obtain ⟨q, p, h1, h2, h3, h4⟩ := h
    exact ⟨q, p, h1, h2, h3, h4.symm⟩
  · rintro _ ⟨q, p, h1, h2, h3, rfl⟩
    exact offer_le hP (hL q p h1).1 (hL q p h1).2 h2 h3

end RangeLIS.PaperText.Below
