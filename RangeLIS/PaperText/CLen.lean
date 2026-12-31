import RangeLIS.PaperText.CDefs

/-! # Basic facts about longest chains and about `ch` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

theorem SLt.trans {a b c : ℕ × ℕ} (h : SLt a b) (h' : SLt b c) : SLt a c := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem SLt.irrefl (a : ℕ × ℕ) : ¬ SLt a a := fun h => lt_irrefl _ h.1
theorem SLt.le {a b : ℕ × ℕ} (h : SLt a b) : a ≤ b := ⟨h.1.le, h.2.le⟩
theorem SLt.trans_le {a b c : ℕ × ℕ} (h : SLt a b) (h' : b ≤ c) : SLt a c := ⟨h.1.trans_le h'.1, h.2.trans_le h'.2⟩
theorem SLt.of_le {a b c : ℕ × ℕ} (h : a ≤ b) (h' : SLt b c) : SLt a c := ⟨h.1.trans_lt h'.1, h.2.trans_lt h'.2⟩

theorem IsCh.mono {A B : Finset (ℕ × ℕ)} (h : IsCh B) (hA : A ⊆ B) : IsCh A := fun a ha b hb hab => h a (hA ha) b (hA hb) hab

theorem IsPts.mono {M Y : ℕ} {P P' : Finset (ℕ × ℕ)} (h : IsPts M Y P) (hA : P' ⊆ P) : IsPts M Y P' :=
  ⟨fun c hc => h.pos c (hA hc), fun c hc => h.key c (hA hc), fun c hc c' hc' => h.inj_pos c (hA hc) c' (hA hc'),
    fun c hc c' hc' => h.inj_key c (hA hc) c' (hA hc')⟩

theorem card_le_len {A B : Finset (ℕ × ℕ)} (h : IsCh B) (hA : B ⊆ A) : #B ≤ len A :=
  Finset.le_sup (f := Finset.card) (by simp [h, hA])

theorem exists_len (A : Finset (ℕ × ℕ)) : ∃ B ⊆ A, IsCh B ∧ #B = len A := by
  have hne : (A.powerset.filter IsCh).Nonempty := ⟨∅, by simp [IsCh]⟩
  obtain ⟨B, hB, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_powerset] at hB
  exact ⟨B, hB.1, hB.2, h.symm⟩

/-- `len` is the length of a longest chain: the usual meaning. -/
theorem isGreatest_len (A : Finset (ℕ × ℕ)) : IsGreatest {n | ∃ B ⊆ A, IsCh B ∧ #B = n} (len A) :=
  ⟨exists_len A, by rintro n ⟨B, hB, h, rfl⟩; exact card_le_len h hB⟩

theorem len_le {A : Finset (ℕ × ℕ)} {n : ℕ} (h : ∀ B ⊆ A, IsCh B → #B ≤ n) : len A ≤ n := by
  obtain ⟨B, hB, hc, he⟩ := exists_len A; exact he ▸ h B hB hc

theorem len_mono {A B : Finset (ℕ × ℕ)} (h : A ⊆ B) : len A ≤ len B :=
  len_le fun _ hC hc => card_le_len hc (hC.trans h)

theorem len_empty : len ∅ = 0 := by
  have := len_le (A := ∅) (n := 0) fun B hB _ => by simp [Finset.subset_empty.1 hB]
  omega

theorem len_le_card (A : Finset (ℕ × ℕ)) : len A ≤ #A := len_le fun _ hB _ => card_le_card hB

theorem len_union_le (A B : Finset (ℕ × ℕ)) : len (A ∪ B) ≤ len A + len B := by
  refine len_le fun C hC hc => ?_
  have h1 : #C ≤ #(C ∩ A) + #(C ∩ B) := by
    have : C ⊆ (C ∩ A) ∪ (C ∩ B) := fun x hx => by
      have := hC hx; simp only [mem_union, mem_inter] at this ⊢; tauto
    exact (card_le_card this).trans (card_union_le _ _)
  have h2 := card_le_len (hc.mono inter_subset_left) (inter_subset_right (s₁ := C) (s₂ := A))
  have h3 := card_le_len (hc.mono inter_subset_left) (inter_subset_right (s₁ := C) (s₂ := B))
  omega

theorem len_add_le {A B : Finset (ℕ × ℕ)} (h : ∀ a ∈ A, ∀ b ∈ B, SLt a b) : len A + len B ≤ len (A ∪ B) := by
  obtain ⟨A', hA, ha, h1⟩ := exists_len A
  obtain ⟨B', hB, hb, h2⟩ := exists_len B
  have hd : Disjoint A' B' := Finset.disjoint_left.2 fun x hx hx' => SLt.irrefl x (h x (hA hx) x (hB hx'))
  rw [← h1, ← h2, ← card_union_of_disjoint hd]
  refine card_le_len ?_ (union_subset_union hA hB)
  intro x hx y hy hxy
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
  · exact ha x hx y hy hxy
  · exact Or.inl (h x (hA hx) y (hB hy))
  · exact Or.inr (h y (hA hy) x (hB hx))
  · exact hb x hx y hy hxy

theorem len_insert_le (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : len (insert c A) ≤ len A + 1 := by
  have := len_union_le {c} A
  have h1 : len {c} ≤ 1 := by simpa using len_le_card {c}
  rw [← Finset.insert_eq] at this; omega

/-- The length does not change under a map that keeps the order. -/
theorem len_image {A : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ × ℕ} (h : ∀ a ∈ A, ∀ b ∈ A, SLt (g a) (g b) ↔ SLt a b)
    (hi : Set.InjOn g A) : len (A.image g) = len A := by
  apply le_antisymm
  · refine len_le fun B hB hc => ?_
    obtain ⟨C, hC, rfl⟩ := Finset.subset_image_iff.1 hB
    rw [card_image_of_injOn (hi.mono hC)]
    refine card_le_len (fun a ha b hb hab => ?_) (by exact_mod_cast hC)
    rw [← h a (hC ha) b (hC hb), ← h b (hC hb) a (hC ha)]
    exact hc _ (mem_image_of_mem g ha) _ (mem_image_of_mem g hb) fun e => hab (hi (hC ha) (hC hb) e)
  · refine len_le fun B hB hc => ?_
    rw [← card_image_of_injOn (hi.mono hB)]
    refine card_le_len ?_ (image_subset_image hB)
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    rw [h a (hB ha) b (hB hb), h b (hB hb) a (hB ha)]
    exact hc a ha b hb fun e => hxy (by rw [e])

/-- A non-empty chain has a greatest point. -/
theorem IsCh.exists_max {B : Finset (ℕ × ℕ)} (h : IsCh B) (hne : B.Nonempty) : ∃ m ∈ B, ∀ b ∈ B, b = m ∨ SLt b m := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image B Prod.fst hne
  refine ⟨m, hm, fun b hb => ?_⟩
  by_cases e : b = m
  · exact Or.inl e
  · rcases h b hb m hm e with h' | h'
    · exact Or.inr h'
    · exact absurd h'.1 (not_lt.2 (hmax b hb))

theorem IsCh.exists_min {B : Finset (ℕ × ℕ)} (h : IsCh B) (hne : B.Nonempty) : ∃ m ∈ B, ∀ b ∈ B, b = m ∨ SLt m b := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_min_image B Prod.fst hne
  refine ⟨m, hm, fun b hb => ?_⟩
  by_cases e : b = m
  · exact Or.inl e
  · rcases h b hb m hm e with h' | h'
    · exact absurd h'.1 (not_lt.2 (hmax b hb))
    · exact Or.inr h'

/-! ## `ch` -/

theorem mem_box {P : Finset (ℕ × ℕ)} {u v c : ℕ × ℕ} : c ∈ box P u v ↔ c ∈ P ∧ SLt u c ∧ c ≤ v := by simp [box]

theorem ch_of_le {P : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (h : u ≤ v) : ch P u v = len (box P u v) := by simp [ch, h]

theorem ch_nonneg {P : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (h : u ≤ v) : 0 ≤ ch P u v := by rw [ch_of_le h]; positivity

/-- The value is negative if `u ≰ v`. -/
theorem ch_neg {P : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (h : ¬ u ≤ v) : ch P u v < 0 := by
  rw [ch, ite_eq_right h]
  have : v.1 < u.1 ∨ v.2 < u.2 := by
    by_contra h'; exact h ⟨by omega, by omega⟩
  omega

/-- If the position of `u` is not smaller and the key is not larger, no point counts. -/
theorem ch_east {P : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (h1 : v.1 ≤ u.1) (h2 : u.2 ≤ v.2) : ch P u v = -((u.1 : ℤ) - v.1) := by
  by_cases h : u.1 = v.1
  · have hb : box P u v = ∅ := by
      ext c; simp only [mem_box, SLt, notMem_empty, iff_false]
      rintro ⟨-, h3, h4⟩; have := h4.1; omega
    rw [ch_of_le ⟨h.le, h2⟩, hb, len_empty]; omega
  · rw [ch, ite_eq_right fun h' => h (le_antisymm h'.1 h1)]; omega

theorem ch_north {P : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (h1 : v.2 ≤ u.2) (h2 : u.1 ≤ v.1) : ch P u v = -((u.2 : ℤ) - v.2) := by
  by_cases h : u.2 = v.2
  · have hb : box P u v = ∅ := by
      ext c; simp only [mem_box, SLt, notMem_empty, iff_false]
      rintro ⟨-, h3, h4⟩; have := h4.2; omega
    rw [ch_of_le ⟨h2, h.le⟩, hb, len_empty]; omega
  · rw [ch, ite_eq_right fun h' => h (le_antisymm h'.2 h1)]; omega

theorem ch_mono_set {P P' : Finset (ℕ × ℕ)} (h : P ⊆ P') (u v : ℕ × ℕ) : ch P u v ≤ ch P' u v := by
  unfold ch; split_ifs with h'
  · exact_mod_cast len_mono (filter_subset_filter _ h)
  · exact le_rfl

/-- "≥ is clear": two chains, one behind the other. -/
theorem ch_add_le {P : Finset (ℕ × ℕ)} {u w v : ℕ × ℕ} (h1 : u ≤ w) (h2 : w ≤ v) : ch P u w + ch P w v ≤ ch P u v := by
  rw [ch_of_le h1, ch_of_le h2, ch_of_le (h1.trans h2)]
  have h : len (box P u w) + len (box P w v) ≤ len (box P u w ∪ box P w v) :=
    len_add_le fun a ha b hb => ((mem_box.1 hb).2.1).of_le (mem_box.1 ha).2.2
  have h' : box P u w ∪ box P w v ⊆ box P u v := by
    intro c hc
    rcases mem_union.1 hc with hc | hc <;> obtain ⟨a, b, d⟩ := mem_box.1 hc
    · exact mem_box.2 ⟨a, b, d.trans h2⟩
    · exact mem_box.2 ⟨a, b.of_le h1, d⟩
  have := len_mono h'
  exact_mod_cast h.trans this

end RangeLIS.PaperText.Cube
