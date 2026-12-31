import RangeLIS.PaperText.EDefs

/-!
# `E*.lean`, part 3: maxima, best rows, `lem:winners` for the frames of a section of an earlier version of the text

The maximum exists at every column that has a feasible row (`g_greatest`), and there the least and the greatest best row exist (`lo_best`, `hi_best`).
`lo_mono`, `hi_mono` are `lem:winners` of a section of an earlier version of the text, proved again here for these definitions.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E
namespace Frame

variable {F : Frame} {ω : ℤ → ℤ} {σ : ℤ → ℤ → ℤ} {s s' z z' : ℤ}

theorem Feas.later (h : F.Feas s z) (hz : z ≤ z') (h' : F.Col z') : F.Feas s z' := ⟨h.1, h', h.2.2.trans hz⟩

theorem Feas.down (hF : F.Mono) (h : F.Feas s z) (hs : F.Row s') (hss : s' ≤ s) : F.Feas s' z := ⟨hs, h.2.1, (hF s' s hs h.1 hss).trans h.2.2⟩

/-- there is a best row at a column with a feasible row -/
theorem exists_best (h : ∃ s, F.Feas s z) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) : ∃ s, F.Best ω σ s z := by
  classical
  obtain ⟨s, hs⟩ := h
  have ne : ((Finset.Icc F.r₀ F.r₁).filter fun s => F.Feas s z).Nonempty := ⟨s, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hs.1, hs⟩⟩
  obtain ⟨t, ht, hm⟩ := Finset.exists_max_image _ (fun s => ω s + σ s z) ne
  exact ⟨t, (Finset.mem_filter.1 ht).2, fun r hr => hm r (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hr.1, hr⟩)⟩

theorem Best.g_eq (h : F.Best ω σ s z) : F.g ω σ z = ω s + σ s z := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨s, h.1, rfl⟩, by rintro v ⟨r, hr, rfl⟩; exact h.2 r hr⟩

/-- `g(z)` is the maximum. -/
theorem g_greatest (h : ∃ s, F.Feas s z) : IsGreatest {v | ∃ s, F.Feas s z ∧ v = ω s + σ s z} (F.g ω σ z) := by
  obtain ⟨s, hs⟩ := exists_best h ω σ
  rw [hs.g_eq]
  exact ⟨⟨s, hs.1, rfl⟩, by rintro v ⟨r, hr, rfl⟩; exact hs.2 r hr⟩

theorem le_g (h : F.Feas s z) : ω s + σ s z ≤ F.g ω σ z := (g_greatest ⟨s, h⟩).2 ⟨s, h, rfl⟩

theorem best_iff : F.Best ω σ s z ↔ F.Feas s z ∧ ω s + σ s z = F.g ω σ z :=
  ⟨fun h => ⟨h.1, h.g_eq.symm⟩, fun h => ⟨h.1, fun r hr => (le_g hr).trans h.2.ge⟩⟩

theorem lo_least (h : ∃ s, F.Feas s z) : IsLeast {s | F.Best ω σ s z} (F.lo ω σ z) := by
  have b : BddBelow {s | F.Best ω σ s z} := ⟨F.r₀, fun s hs => hs.1.1.1⟩
  exact ⟨Int.csInf_mem (exists_best h ω σ) b, fun s hs => csInf_le b hs⟩

theorem hi_greatest (h : ∃ s, F.Feas s z) : IsGreatest {s | F.Best ω σ s z} (F.hi ω σ z) := by
  have b : BddAbove {s | F.Best ω σ s z} := ⟨F.r₁, fun s hs => hs.1.1.2⟩
  exact ⟨Int.csSup_mem (exists_best h ω σ) b, fun s hs => le_csSup b hs⟩

/-- exchange: a best row at a later column that is above a best row at an earlier one is best at both -/
theorem cross_best (hσ : F.Crossing σ) (hz : z < z') (hs : s < s') (h : F.Best ω σ s' z) (h' : F.Best ω σ s z') : F.Best ω σ s z ∧ F.Best ω σ s' z' := by
  obtain ⟨f1, f2, c⟩ := hσ s s' z z' hs hz h'.1 h.1
  have a := h.2 s f1
  have b := h'.2 s' f2
  exact ⟨⟨f1, fun r hr => (h.2 r hr).trans (by omega)⟩, ⟨f2, fun r hr => (h'.2 r hr).trans (by omega)⟩⟩

/-- `lem:winners`: "The least best row … do[es] not decrease with `j`." -/
theorem lo_mono (hσ : F.Crossing σ) (h : ∃ s, F.Feas s z) (hz : z ≤ z') (h' : F.Col z') : F.lo ω σ z ≤ F.lo ω σ z' := by
  obtain ⟨t, ht⟩ := h
  have L := lo_least (ω := ω) (σ := σ) ⟨t, ht⟩
  have L' := lo_least (ω := ω) (σ := σ) ⟨t, ht.later hz h'⟩
  rcases hz.eq_or_lt with rfl | hz
  · exact le_rfl
  · by_contra c
    exact c (L.2 (cross_best hσ hz (not_le.1 c) L.1 L'.1).1)

/-- `lem:winners`: "… and the greatest best row do not decrease with `j`." -/
theorem hi_mono (hσ : F.Crossing σ) (h : ∃ s, F.Feas s z) (hz : z ≤ z') (h' : F.Col z') : F.hi ω σ z ≤ F.hi ω σ z' := by
  obtain ⟨t, ht⟩ := h
  have L := hi_greatest (ω := ω) (σ := σ) ⟨t, ht⟩
  have L' := hi_greatest (ω := ω) (σ := σ) ⟨t, ht.later hz h'⟩
  rcases hz.eq_or_lt with rfl | hz
  · exact le_rfl
  · by_contra c
    exact c (L'.2 (cross_best hσ hz (not_le.1 c) L.1 L'.1).2)

theorem le_lo_iff (h : ∃ s, F.Feas s z) {x : ℤ} : x ≤ F.lo ω σ z ↔ ∀ s, F.Best ω σ s z → x ≤ s :=
  ⟨fun hx _ hs => hx.trans ((lo_least h).2 hs), fun hx => hx _ (lo_least h).1⟩

theorem hi_le_iff (h : ∃ s, F.Feas s z) {y : ℤ} : F.hi ω σ z ≤ y ↔ ∀ s, F.Best ω σ s z → s ≤ y :=
  ⟨fun hx _ hs => ((hi_greatest h).2 hs).trans hx, fun hx => hx _ (hi_greatest h).1⟩

/-- At every column of a full frame there is a feasible row. -/
theorem Full.has (hF : F.Full) (h : F.Col z) : ∃ s, F.Feas s z := hF.2 z h

/-- The crossing condition for the transposed order of use: a difference of two rows falls from column to column. -/
theorem Crossing.drop (hσ : F.Crossing σ) (hs : s ≤ s') (hz : z ≤ z') (h : F.Feas s z) (h' : F.Feas s' z) (hc : F.Col z') :
    σ s z' - σ s' z' ≤ σ s z - σ s' z := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rcases hz.eq_or_lt with rfl | hz
  · exact le_rfl
  · have := (hσ s s' z z' hs hz (h.later hz.le hc) h').2.2
    omega

end Frame

/-- a function that does not increase drops at most `φ α - φ R` times -/
theorem drops_le {φ : ℤ → ℤ} {α R : ℤ} (hφ : ∀ x y, α ≤ x → x ≤ y → y ≤ R → φ y ≤ φ x) (hR : α ≤ R) {D : Finset ℤ} (hD : ∀ r ∈ D, α < r ∧ r ≤ R ∧ φ r < φ (r - 1)) :
    (D.card : ℤ) ≤ φ α - φ R := by
  have inj : Set.InjOn φ D := by
    have key : ∀ x ∈ D, ∀ y ∈ D, x < y → φ y < φ x := fun x hx y hy l => (hD y hy).2.2.trans_le (hφ x (y - 1) (hD x hx).1.le (by omega) (by have := (hD y hy).2.1; omega))
    intro x hx y hy e
    rcases lt_trichotomy x y with l | l | l
    · exact absurd e (key x hx y hy l).ne'
    · exact l
    · exact absurd e (key y hy x hx l).ne
  have := Finset.card_le_card_of_injOn φ (t := Finset.Ico (φ R) (φ α)) (fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hD r hr
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hφ r R h1.le h2 le_rfl, h3.trans_le (hφ α (r - 1) le_rfl (by omega) (by omega))⟩)) inj
  rw [Int.card_Ico] at this
  have := hφ α R le_rfl hR le_rfl
  omega

end E
end RangeLIS.PaperText
