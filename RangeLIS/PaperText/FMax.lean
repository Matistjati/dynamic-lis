import RangeLIS.PaperText.FTermsDef
import RangeLIS.PaperText.FBase

/-!
# Maxima over rows, and what one event does to them

`maxW R w` is the largest `w s` over the rows `s ∈ R`.  `gain_iff_low`, `gain_iff_high`: Lemma "Change of maxima"
(a section of an earlier version of the text): the maximum grows exactly if *some* best row of the lower state gains, and exactly if *all* best rows
of the higher state gain.  `gain_between`: the columns where it grows form an interval.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {R : Finset ℤ} {w w' : ℤ → ℤ}

theorem maxW_eq_coe {m : ℤ} : maxW R w = (m : WithBot ℤ) ↔ (∃ s ∈ R, w s = m) ∧ ∀ t ∈ R, w t ≤ m := by
  constructor
  · intro h
    have hne : R.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl
      simp [maxW] at h
    refine ⟨?_, fun t ht => ?_⟩
    · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup R hne fun s => (w s : WithBot ℤ)
      refine ⟨s, hs, ?_⟩
      have : (w s : WithBot ℤ) = m := by rw [← h, maxW, e]
      exact_mod_cast this
    · have : (w t : WithBot ℤ) ≤ m := by
        rw [← h]; exact Finset.le_sup (f := fun s => (w s : WithBot ℤ)) ht
      exact_mod_cast this
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    exact le_antisymm (Finset.sup_le fun t ht => by exact_mod_cast h t ht)
      (Finset.le_sup (f := fun s => (w s : WithBot ℤ)) hs)

theorem maxW_empty_iff : maxW R w = ⊥ ↔ R = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 hne
    have := Finset.le_sup (f := fun s => (w s : WithBot ℤ)) hs
    rw [show R.sup (fun s => (w s : WithBot ℤ)) = ⊥ from h] at this
    exact absurd (le_bot_iff.1 this) (WithBot.coe_ne_bot)
  · rintro rfl; rfl

theorem exists_maxW (h : R.Nonempty) : ∃ s ∈ R, maxW R w = (w s : WithBot ℤ) ∧ ∀ t ∈ R, w t ≤ w s := by
  obtain ⟨s, hs, hm⟩ := R.exists_max_image w h
  exact ⟨s, hs, maxW_eq_coe.2 ⟨⟨s, hs, rfl⟩, hm⟩, hm⟩

theorem le_maxW {s : ℤ} (hs : s ∈ R) : (w s : WithBot ℤ) ≤ maxW R w :=
  Finset.le_sup (f := fun s => (w s : WithBot ℤ)) hs

theorem maxW_congr (h : ∀ s ∈ R, w s = w' s) : maxW R w = maxW R w' :=
  Finset.sup_congr rfl fun s hs => by rw [h s hs]

/-- A best row, in words without `⊥`. -/
theorem best_iff {s : ℤ} (hs : s ∈ R) : maxW R w = (w s : WithBot ℤ) ↔ ∀ t ∈ R, w t ≤ w s := by
  rw [maxW_eq_coe]
  exact ⟨fun h => h.2, fun h => ⟨⟨s, hs, rfl⟩, h⟩⟩

theorem maxW_union (R R' : Finset ℤ) (w : ℤ → ℤ) : maxW (R ∪ R') w = maxW R w ⊔ maxW R' w := Finset.sup_union

/-! ### Lemma "Change of maxima" -/

/-- Every row stays the same or gains one. -/
def Up (R : Finset ℤ) (w w' : ℤ → ℤ) : Prop := ∀ s ∈ R, w' s = w s ∨ w' s = w s + 1

/-- "`g⁺ - g⁻ ∈ {0,1}`". -/
theorem gain_unit (h : Up R w w') : maxW R w' = maxW R w ∨ maxW R w' = maxW R w + 1 := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · left; rfl
  obtain ⟨s, hs, e, hm⟩ := exists_maxW (w := w) hne
  obtain ⟨t, ht, e', hm'⟩ := exists_maxW (w := w') hne
  rw [e, e']
  have h1 := hm t ht
  have h2 := hm' s hs
  have : w' t = w s ∨ w' t = w s + 1 := by
    rcases h s hs with a | a <;> rcases h t ht with b | b <;> omega
  rcases this with a | a
  · left; exact_mod_cast a
  · right; exact_mod_cast a

/-- (b): *some* best row of the lower state gains. -/
theorem gain_iff_low (h : Up R w w') : maxW R w' ≠ maxW R w ↔
    ∃ s ∈ R, maxW R w = (w s : WithBot ℤ) ∧ w' s = w s + 1 := by
  constructor
  · intro hne
    have hR : R.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; exact hne rfl
    obtain ⟨s, hs, e, hm⟩ := exists_maxW (w := w) hR
    obtain ⟨t, ht, e', hm'⟩ := exists_maxW (w := w') hR
    have hlt : w' t ≠ w s := fun a => hne (by rw [e, e', a])
    have h1 := hm t ht
    have h2 := hm' s hs
    have ht' : w t = w s ∧ w' t = w t + 1 := by
      rcases h s hs with a | a <;> rcases h t ht with b | b <;> omega
    exact ⟨t, ht, by rw [e, ht'.1], ht'.2⟩
  · rintro ⟨s, hs, e, g⟩ he
    rw [e, maxW_eq_coe] at he
    have := he.2 s hs
    omega

/-- (c): *all* best rows of the higher state gain. -/
theorem gain_iff_high (h : Up R w w') (hR : R.Nonempty) : maxW R w' ≠ maxW R w ↔
    ∀ s ∈ R, maxW R w' = (w' s : WithBot ℤ) → w' s = w s + 1 := by
  constructor
  · intro hne s hs e
    by_contra g
    have g' := (h s hs).resolve_right g
    refine hne ?_
    rw [e, g', eq_comm, best_iff hs]
    intro t ht
    have := (best_iff hs).1 e t ht
    rcases h t ht with a | a <;> omega
  · intro hall
    obtain ⟨t, ht, e', hm'⟩ := exists_maxW (w := w') hR
    rw [gain_iff_low h]
    refine ⟨t, ht, ?_, hall t ht e'⟩
    rw [best_iff ht]
    intro r hr
    have h1 := hall t ht e'
    have h2 := hm' r hr
    rcases h r hr with a | a
    · by_contra hlt
      have h3 : w' r = w' t := by omega
      have := hall r hr (by rw [e', h3])
      omega
    · omega

/-- **The columns where the maximum grows form an interval.**  `A` is the set of all rows, row `s` is feasible at
the columns `z ≥ s`.  `w z s` and `w' z s` are the values of row `s` at column `z` in the lower and the higher
state.  Condition (crossing) is needed in the higher state only, and the pairs that gain satisfy (mask). -/
theorem gain_between (A : Finset ℤ) (w w' : ℤ → ℤ → ℤ) {z₁ z z₂ : ℤ} (h1 : z₁ ≤ z) (h2 : z ≤ z₂)
    (up : ∀ z, Up (A.filter (· ≤ z)) (w z) (w' z))
    (cross : ∀ s ∈ A, ∀ s' ∈ A, ∀ c c', s < s' → s' ≤ c → c ≤ c' → w' c' s + w' c s' ≤ w' c s + w' c' s')
    (box : ∀ s ∈ A, ∀ s' ∈ A, ∀ c c', s ≤ c → s' ≤ c' → w' c s = w c s + 1 → w' c' s' = w c' s' + 1 →
      s ≤ s' → c ≤ c' → ∀ t ∈ A, ∀ y, s ≤ t → t ≤ s' → t ≤ y → c ≤ y → y ≤ c' → w' y t = w y t + 1)
    (g1 : maxW (A.filter (· ≤ z₁)) (w' z₁) ≠ maxW (A.filter (· ≤ z₁)) (w z₁))
    (g2 : maxW (A.filter (· ≤ z₂)) (w' z₂) ≠ maxW (A.filter (· ≤ z₂)) (w z₂)) :
    maxW (A.filter (· ≤ z)) (w' z) ≠ maxW (A.filter (· ≤ z)) (w z) := by
  have ne1 : (A.filter (· ≤ z₁)).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro e; rw [e] at g1; exact g1 rfl
  have ne2 : (A.filter (· ≤ z₂)).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro e; rw [e] at g2; exact g2 rfl
  have ne : (A.filter (· ≤ z)).Nonempty := by
    obtain ⟨s, hs⟩ := ne1
    rw [mem_filter] at hs
    exact ⟨s, mem_filter.2 ⟨hs.1, hs.2.trans h1⟩⟩
  rw [gain_iff_high (up _) ne]
  intro s hs e
  rw [gain_iff_high (up _) ne1] at g1
  rw [gain_iff_high (up _) ne2] at g2
  have hb := (best_iff hs).1 e
  obtain ⟨t₁, ht1, e1, hm1⟩ := exists_maxW (w := w' z₁) ne1
  obtain ⟨t₂, ht2, e2, hm2⟩ := exists_maxW (w := w' z₂) ne2
  simp only [mem_filter] at hs ht1 ht2 hb hm1 hm2
  -- a row that gains at `z₁` and is not above `s`
  have a1 : ∃ r ∈ A, r ≤ s ∧ r ≤ z₁ ∧ w' z₁ r = w z₁ r + 1 := by
    rcases le_or_gt t₁ s with c | c
    · exact ⟨t₁, ht1.1, c, ht1.2, g1 t₁ (mem_filter.2 ht1) e1⟩
    · have k := cross s hs.1 t₁ ht1.1 z₁ z c ht1.2 h1
      have k2 := hb t₁ ⟨ht1.1, ht1.2.trans h1⟩
      have k3 : s ≤ z₁ := c.le.trans ht1.2
      refine ⟨s, hs.1, le_rfl, k3, g1 s (mem_filter.2 ⟨hs.1, k3⟩) ?_⟩
      rw [best_iff (mem_filter.2 ⟨hs.1, k3⟩)]
      intro t ht
      have := hm1 t (mem_filter.1 ht)
      omega
  have a2 : ∃ r ∈ A, s ≤ r ∧ r ≤ z₂ ∧ w' z₂ r = w z₂ r + 1 := by
    rcases le_or_gt s t₂ with c | c
    · exact ⟨t₂, ht2.1, c, ht2.2, g2 t₂ (mem_filter.2 ht2) e2⟩
    · have k := cross t₂ ht2.1 s hs.1 z z₂ c hs.2 h2
      have k2 := hb t₂ ⟨ht2.1, c.le.trans hs.2⟩
      have k3 : s ≤ z₂ := hs.2.trans h2
      refine ⟨s, hs.1, le_rfl, k3, g2 s (mem_filter.2 ⟨hs.1, k3⟩) ?_⟩
      rw [best_iff (mem_filter.2 ⟨hs.1, k3⟩)]
      intro t ht
      have := hm2 t (mem_filter.1 ht)
      omega
  obtain ⟨r, hr, r1, r2, r3⟩ := a1
  obtain ⟨r', hr', r1', r2', r3'⟩ := a2
  exact box r hr r' hr' z₁ z₂ r2 r2' r3 r3' (r1.trans r1') (h1.trans h2) s hs.1 z r1 r1' hs.2 h1 h2

end RangeLIS.PaperText.Below
