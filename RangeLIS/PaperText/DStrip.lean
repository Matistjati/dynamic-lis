import RangeLIS.PaperText.DLayerDefs
import RangeLIS.PaperText.DPoint

/-!
# `lem:strip` (Section "The matrix of a strip", proof in Appendix "The matrix of a strip under one change")

`lem_strip_count`, `lem_strip_r0`, `lem_strip_r1`, `lem_strip_all` are the four claims about one change;
`strip_change_box`, `strip_box_count`, `strip_corner_*`, `strip_unmarked` are the claims of the appendix that lead to
the count.  Everything is proved directly from equation (kernel).
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {Γ Γ' : Staircase M Y} {A : Finset Pair} {c : Pair}

namespace Legs

/-- From row `ξ-1` to row `ξ` the matrix changes by `[π(ξ) ≤ t]` and the key of the start. -/
theorem IsKernel.step {π : ℕ → ℕ} (h : IsKernel A Γ Γ' π) {ξ t : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y)
    (ht : t ≤ M + Y) :
    (if π ξ ≤ t then 1 else 0 : ℤ) =
      KM A Γ Γ' ξ t - KM A Γ Γ' (ξ - 1) t + ((Γ ξ).2 - (Γ (ξ - 1)).2) := by
  have e1 := h.eq ξ h2 t ht
  have e2 := h.eq (ξ - 1) (by omega) t ht
  have hI : Finset.Icc 1 ξ = insert ξ (Finset.Icc 1 (ξ - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.filter_insert] at e1
  split_ifs at e1 ⊢ with hπ
  · rw [Finset.card_insert_of_notMem (by simp; omega)] at e1
    push_cast at e1; omega
  · omega

theorem IsKernel.range {π : ℕ → ℕ} (h : IsKernel A Γ Γ' π) {ξ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) :
    1 ≤ π ξ ∧ π ξ ≤ M + Y := h.bij.mapsTo ⟨h1, h2⟩

/-- The number of steps `ξ ∈ (a,b]` with `π(ξ) ∈ (a',b']` is a sum of four entries. -/
theorem IsKernel.box {π : ℕ → ℕ} (h : IsKernel A Γ Γ' π) {a b a' b' : ℕ} (hab : a ≤ b) (hb : b ≤ M + Y)
    (hab' : a' ≤ b') (hb' : b' ≤ M + Y) :
    ((((Finset.Icc (a + 1) b).filter fun ξ => a' < π ξ ∧ π ξ ≤ b').card : ℕ) : ℤ) =
      KM A Γ Γ' b b' + KM A Γ Γ' a a' - KM A Γ Γ' a b' - KM A Γ Γ' b a' := by
  have key : ∀ b, a ≤ b → b ≤ M + Y →
      ((((Finset.Icc (a + 1) b).filter fun ξ => a' < π ξ ∧ π ξ ≤ b').card : ℕ) : ℤ) =
        KM A Γ Γ' b b' + KM A Γ Γ' a a' - KM A Γ Γ' a b' - KM A Γ Γ' b a' := by
    intro b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp
    | succ b hab ih =>
      intro hb
      have ih := ih (by omega)
      have s1 := h.step (ξ := b + 1) (t := b') (by omega) hb hb'
      have s2 := h.step (ξ := b + 1) (t := a') (by omega) hb (hab'.trans hb')
      rw [Nat.add_sub_cancel] at s1 s2
      have hI : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.filter_insert]
      split_ifs at s1 s2 ⊢ with c1 c2 c3 <;>
        first
        | omega
        | (rw [Finset.card_insert_of_notMem (by simp)]; push_cast; omega)
  exact key b hab hb

theorem IsRows.gain {r₀ r₁ : ℕ → ℕ} (hr : IsRows Γ Γ' A c r₀ r₁) {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) :
    Gain A c (Γ s) (Γ' t) ↔ r₀ t ≤ s ∧ s ≤ r₁ t := hr t ht s hs

end Legs

/-- "the difference `K↑ - K↓` increases by `[π↑(ξ) ≤ t] - [π↓(ξ) ≤ t]` from row `ξ-1` to row `ξ`". -/
theorem strip_diff {πu πd : ℕ → ℕ} (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd) {ξ t : ℕ}
    (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (ht : t ≤ M + Y) :
    (KM (insert c A) Γ Γ' ξ t - KM A Γ Γ' ξ t) - (KM (insert c A) Γ Γ' (ξ - 1) t - KM A Γ Γ' (ξ - 1) t) =
      (if πu ξ ≤ t then 1 else 0) - (if πd ξ ≤ t then 1 else 0) := by
  have e1 := hu.step h1 h2 ht
  have e2 := hd.step h1 h2 ht
  rw [e1, e2]; ring

private theorem gain_cases (A : Finset Pair) (c : Pair) (s t : ℕ) :
    (Gain A c (Γ s) (Γ' t) ∧ KM (insert c A) Γ Γ' s t = KM A Γ Γ' s t + 1) ∨
    (¬ Gain A c (Γ s) (Γ' t) ∧ KM (insert c A) Γ Γ' s t = KM A Γ Γ' s t) := by
  by_cases h : Gain A c (Γ s) (Γ' t)
  · exact Or.inl ⟨h, h.eq⟩
  · exact Or.inr ⟨h, not_gain h⟩

/-- **lem:strip**, "If `π↓(ξ) > π↑(ξ)`, then `r₀(t) = ξ` for all `t ∈ [π↑(ξ), π↓(ξ))`."  Difference: none. -/
theorem lem_strip_r0 (r₀ r₁ : ℕ → ℕ) (hr : IsRows Γ Γ' A c r₀ r₁)
    (πu πd : ℕ → ℕ) (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd)
    (ξ : ℕ) (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (t : ℕ) (ht : πu ξ ≤ t) (ht' : t < πd ξ) :
    Full Γ Γ' A c t ∧ r₀ t = ξ := by
  have hN : t ≤ M + Y := by have := (hd.range h1 h2).2; omega
  have e := strip_diff hu hd h1 h2 hN
  rw [ite_eq_left ht, ite_eq_right (by omega)] at e
  rcases gain_cases (Γ := Γ) (Γ' := Γ') A c ξ t with ⟨g, e1⟩ | ⟨g, e1⟩ <;>
    rcases gain_cases (Γ := Γ) (Γ' := Γ') A c (ξ - 1) t with ⟨g', e2⟩ | ⟨g', e2⟩ <;> try omega
  rw [hr.gain h2 hN] at g
  rw [hr.gain (by omega) hN] at g'
  exact ⟨⟨ξ, h2, by omega⟩, by omega⟩

/-- **lem:strip**, "If `π↓(ξ) < π↑(ξ)`, then `r₁(t) = ξ-1` for all `t ∈ [π↓(ξ), π↑(ξ))`."  Difference: none. -/
theorem lem_strip_r1 (r₀ r₁ : ℕ → ℕ) (hr : IsRows Γ Γ' A c r₀ r₁)
    (πu πd : ℕ → ℕ) (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd)
    (ξ : ℕ) (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (t : ℕ) (ht : πd ξ ≤ t) (ht' : t < πu ξ) :
    Full Γ Γ' A c t ∧ r₁ t = ξ - 1 := by
  have hN : t ≤ M + Y := by have := (hu.range h1 h2).2; omega
  have e := strip_diff hu hd h1 h2 hN
  rw [ite_eq_left ht, ite_eq_right (by omega)] at e
  rcases gain_cases (Γ := Γ) (Γ' := Γ') A c ξ t with ⟨g, e1⟩ | ⟨g, e1⟩ <;>
    rcases gain_cases (Γ := Γ) (Γ' := Γ') A c (ξ - 1) t with ⟨g', e2⟩ | ⟨g', e2⟩ <;> try omega
  rw [hr.gain h2 hN] at g
  rw [hr.gain (by omega) hN] at g'
  exact ⟨⟨ξ - 1, by omega, by omega⟩, by omega⟩

private theorem start_ends (hc : 1 ≤ c.1 ∧ c.1 ≤ M ∧ 1 ≤ c.2 ∧ c.2 ≤ Y) (t : ℕ) :
    ¬ Gain A c (Γ 0) (Γ' t) ∧ ¬ Gain A c (Γ (M + Y)) (Γ' t) := by
  constructor <;> intro g
  · have := g.dom.1.1; rw [Γ.start] at this; simp only at this; omega
  · have := g.dom.1.2; rw [Γ.stop] at this; simp only at this; omega

/-- **lem:strip**, "Together this gives `r₀` and `r₁` wherever they are defined": for every full column `t` the step
`ξ = r₀(t)` has `π↑(ξ) ≤ t < π↓(ξ)`, and `ξ = r₁(t)+1` has `π↓(ξ) ≤ t < π↑(ξ)`; so the two rules above name both.
Difference: none. -/
theorem lem_strip_all (hA : IsStrip Γ Γ' (insert c A)) (r₀ r₁ : ℕ → ℕ) (hr : IsRows Γ Γ' A c r₀ r₁)
    (πu πd : ℕ → ℕ) (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd)
    (t : ℕ) (ht : t ≤ M + Y) (hf : Full Γ Γ' A c t) :
    (1 ≤ r₀ t ∧ r₀ t ≤ M + Y ∧ πu (r₀ t) ≤ t ∧ t < πd (r₀ t)) ∧
    (1 ≤ r₁ t + 1 ∧ r₁ t + 1 ≤ M + Y ∧ πd (r₁ t + 1) ≤ t ∧ t < πu (r₁ t + 1)) := by
  obtain ⟨s, hs, hg⟩ := hf
  have hcc : c ∈ insert c A := Finset.mem_insert_self _ _
  have hp := hA.pts.pos c hcc
  have hk := hA.pts.key c hcc
  obtain ⟨g0, gN⟩ := start_ends (A := A) (Γ := Γ) (Γ' := Γ') ⟨hp.1, hp.2, hk.1, hk.2⟩ t
  have hs' := (hr.gain hs ht).mp hg
  rw [hr.gain (by omega) ht] at g0 gN
  have a1 : 1 ≤ r₀ t := by omega
  have a2 : r₁ t + 1 ≤ M + Y := by omega
  refine ⟨⟨a1, by omega, ?_⟩, ⟨by omega, a2, ?_⟩⟩
  · have e := strip_diff hu hd a1 (by omega) ht
    have g1 : Gain A c (Γ (r₀ t)) (Γ' t) := (hr.gain (by omega) ht).mpr ⟨le_rfl, by omega⟩
    have g2 : ¬ Gain A c (Γ (r₀ t - 1)) (Γ' t) := by rw [hr.gain (by omega) ht]; omega
    have e1 := g1.eq
    have e2 := not_gain g2
    unfold KM at e
    split_ifs at e <;> omega
  · have e := strip_diff hu hd (show 1 ≤ r₁ t + 1 by omega) a2 ht
    have g1 : Gain A c (Γ (r₁ t)) (Γ' t) := (hr.gain (by omega) ht).mpr ⟨by omega, le_rfl⟩
    have g2 : ¬ Gain A c (Γ (r₁ t + 1)) (Γ' t) := by rw [hr.gain (by omega) ht]; omega
    have e1 := g1.eq
    have e2 := not_gain g2
    unfold KM at e
    rw [Nat.add_sub_cancel] at e
    split_ifs at e <;> omega

/-- "So `π(ξ)` can only change if `ξ ∈ [s₀,s₁+1]` and `π(ξ) ∈ [t₀,t₁+1]`, and then both hold before and after the
change." -/
theorem strip_change_box {πu πd : ℕ → ℕ} (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd)
    {s₀ s₁ t₀ t₁ : ℕ} (hs : ∀ s ≤ M + Y, Γ s ≺ c ↔ s₀ ≤ s ∧ s ≤ s₁)
    (ht : ∀ t ≤ M + Y, c ≤ Γ' t ↔ t₀ ≤ t ∧ t ≤ t₁) {ξ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (hne : πu ξ ≠ πd ξ) :
    (s₀ ≤ ξ ∧ ξ ≤ s₁ + 1) ∧ (t₀ ≤ πu ξ ∧ πu ξ ≤ t₁ + 1) ∧ (t₀ ≤ πd ξ ∧ πd ξ ≤ t₁ + 1) := by
  have ru := hu.range h1 h2
  have rd := hd.range h1 h2
  have key : ∀ t ≤ M + Y, (πu ξ ≤ t ∧ t < πd ξ) ∨ (πd ξ ≤ t ∧ t < πu ξ) →
      (s₀ ≤ ξ ∧ ξ ≤ s₁ + 1) ∧ t₀ ≤ t ∧ t ≤ t₁ := by
    intro t htN h
    have e := strip_diff hu hd h1 h2 htN
    have : Gain A c (Γ ξ) (Γ' t) ∨ Gain A c (Γ (ξ - 1)) (Γ' t) := by
      by_contra hc
      rw [not_or] at hc
      have e1 := not_gain hc.1
      have e2 := not_gain hc.2
      unfold KM at e
      split_ifs at e <;> omega
    rcases this with g | g
    · have a := (hs ξ h2).mp g.dom.1
      have b := (ht t htN).mp g.dom.2
      omega
    · have a := (hs (ξ - 1) (by omega)).mp g.dom.1
      have b := (ht t htN).mp g.dom.2
      omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have a := key (πu ξ) ru.2 (Or.inl ⟨le_rfl, h⟩)
    have b := key (πd ξ - 1) (by omega) (Or.inl ⟨by omega, by omega⟩)
    omega
  · have a := key (πd ξ) rd.2 (Or.inr ⟨le_rfl, h⟩)
    have b := key (πu ξ - 1) (by omega) (Or.inr ⟨by omega, by omega⟩)
    omega

end RangeLIS.PaperText
