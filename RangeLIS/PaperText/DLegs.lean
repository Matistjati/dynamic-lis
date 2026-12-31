import RangeLIS.PaperText.DSearch

/-!
# `lem:layer`, property (ii): the procedure `Legs` returns the right intervals

`legsH … k i` is the interval `H_i` of the procedure after strip `ν₀ + k`.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν₀ : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-- "For `ν > ν₀` the matrix stays the same", and for `ν < ν₀`, too. -/
theorem strip_other (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y (insert c P))
    (hΓ : LayerStairs p P₀ S g Γ) (hν : 1 ≤ ν₀ ∧ ν₀ ≤ g) (hcs : c ∈ strip p Γ (insert c P) ν₀) {ν : ℕ}
    (h1 : 1 ≤ ν ∧ ν ≤ g) (hne : ν ≠ ν₀) : strip p Γ (insert c P) ν = strip p Γ P ν := by
  have hc := Finset.mem_filter.mp hcs
  obtain ⟨μ, _, hu⟩ := exists_strip hp h₀ hP hΓ hc.1 hc.2.1
  have hn : c ∉ strip p Γ (insert c P) ν := fun h => hne ((hu ν ⟨h1, h⟩).trans (hu ν₀ ⟨hν, hcs⟩).symm)
  unfold strip at hn ⊢
  rw [Finset.filter_insert, ite_eq_right]
  exact fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, h⟩)

/-- "For `ν < ν₀` nothing changes." -/
theorem layer_before (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hΓ : LayerStairs p P₀ S g Γ) (hν' : ν₀ ≤ g)
    (hcs : c ∈ strip p Γ (insert c P) ν₀) {ν : ℕ} (h : ν < ν₀) (i : Fin r) {s : ℕ} (hs : s ≤ M + Y) :
    dd p Γ (insert c P) ν i s = dd p Γ P ν i s := by
  refine dd_insert (fun hu => ?_) i hs
  exact (Finset.mem_filter.mp hcs).2.2.1 (under_of_stLe (stairs_mono hp h₀ hΓ (by omega) (by omega)) hu)

/-- Search (A) in strip `ν₀`, as the procedure does it. -/
theorem layer_first (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hc : c ∉ P) (hP : PointSet M Y (insert c P))
    (hΓ : LayerStairs p P₀ S g Γ) (hν' : ν₀ ≤ g) (hcs : c ∈ strip p Γ (insert c P) ν₀)
    {r₀ r₁ : ℕ → ℕ} (hr : IsRows (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c r₀ r₁) (i : Fin r) {t : ℕ}
    (ht : t ≤ M + Y) (hpt : p i ≤ Γ ν₀ t) :
    dd p Γ (insert c P) ν₀ i t ≠ dd p Γ P ν₀ i t ↔
      (legsH p Γ P c r₀ r₁ ν₀ 0 i).1 ≤ t ∧ t ≤ (legsH p Γ P c r₀ r₁ ν₀ 0 i).2 := by
  unfold legsH
  split_ifs with hi
  · obtain ⟨c1, c2, c3⟩ := col_spec (Γ ν₀) (Finset.mem_filter.mp hcs).2.2.2
    obtain ⟨_, _, h3⟩ := lem_full hp h₀ hc hP hΓ hν' hcs hr c2 c3 hi _ rfl _ rfl
    have fa := first_spec (Low (Full (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c)
      (fun t => Best (rowsA p Γ ν₀ i t) (val p Γ (insert c P) ν₀ i t)) r₀ (colHi (Γ ν₀) c))
      (show colLo (Γ ν₀) c ≤ colHi (Γ ν₀) c + 1 by omega)
    have fb := first_spec (High (Full (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c)
      (fun t => Best (rowsA p Γ ν₀ i t) (val p Γ (insert c P) ν₀ i t)) r₁ (colHi (Γ ν₀) c))
      (show colLo (Γ ν₀) c ≤ colHi (Γ ν₀) c + 1 by omega)
    obtain ⟨h4, h5⟩ := h3 _ _ fa fb
    unfold searchA
    simp only
    split_ifs with hab
    · obtain ⟨ua, hua, h6⟩ := h4 hab
      have e : first (Full (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c) _ (colHi (Γ ν₀) c) = ua :=
        (first_spec _ (by have := fa.2.1; omega)).unique
          ⟨hua.1, by have := hua.2.1; omega, fun t h1 h2 => hua.2.2.2 t h1 h2, fun _ => hua.2.2.1⟩
      rw [e]
      exact h6 t ht hpt
    · refine iff_of_false (fun hne => hne (h5 (by omega) t ht hpt)) (by simp only; omega)
  · refine iff_of_false (fun hne => hi (Gain.dom hne).1) (by simp only; omega)

/-- The step from strip `ν₀+k` to strip `ν₀+k+1`: search (B), or nothing if the interval is empty. -/
theorem layer_later (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y (insert c P))
    (hΓ : LayerStairs p P₀ S g Γ) (hν : 1 ≤ ν₀) (hν' : ν₀ ≤ g) (hcs : c ∈ strip p Γ (insert c P) ν₀)
    (r₀ r₁ : ℕ → ℕ) (i : Fin r) {k : ℕ} (hk : ν₀ + k + 1 ≤ g)
    (ih : ∀ s ≤ M + Y, p i ≤ Γ (ν₀ + k) s → (dd p Γ (insert c P) (ν₀ + k) i s ≠ dd p Γ P (ν₀ + k) i s ↔
      (legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ s ∧ s ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2)) {t : ℕ}
    (ht : t ≤ M + Y) (hpt : p i ≤ Γ (ν₀ + k + 1) t) :
    dd p Γ (insert c P) (ν₀ + k + 1) i t ≠ dd p Γ P (ν₀ + k + 1) i t ↔
      (legsH p Γ P c r₀ r₁ ν₀ (k + 1) i).1 ≤ t ∧ t ≤ (legsH p Γ P c r₀ r₁ ν₀ (k + 1) i).2 := by
  have hPl : PointSet M Y P := hP.mono (Finset.subset_insert _ _)
  have hst := strip_other hp h₀ hP hΓ ⟨hν, hν'⟩ hcs (ν := ν₀ + k + 1) ⟨by omega, hk⟩ (by omega)
  have m1 := fun t ht hpt => eq_step_feas hp h₀ hP hΓ hk (i := i) (t := t) ht hpt
  have m2 := fun t ht hpt => eq_step_feas hp h₀ hPl hΓ hk (i := i) (t := t) ht hpt
  rw [Nat.add_sub_cancel] at m1 m2
  -- the values of the rows change exactly on the old interval
  have hval : ∀ t s, s ∈ feas (p i) (Γ (ν₀ + k)) (Γ (ν₀ + k + 1)) t →
      (((legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ s ∧ s ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2) →
        val p Γ (insert c P) (ν₀ + k + 1) i t s = val p Γ P (ν₀ + k + 1) i t s + 1) ∧
      (¬ ((legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ s ∧ s ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2) →
        val p Γ (insert c P) (ν₀ + k + 1) i t s = val p Γ P (ν₀ + k + 1) i t s) := by
    intro t s hs
    obtain ⟨hs1, hs2, _⟩ := mem_feas.mp hs
    unfold val KK
    rw [hst, Nat.add_sub_cancel]
    constructor
    · intro h
      have := (Gain.eq ((ih s hs1 hs2).mpr h))
      unfold dd; omega
    · intro h
      rw [not_not.mp fun h' => h ((ih s hs1 hs2).mp h')]
  have hchg : ∀ t, ∀ ht : t ≤ M + Y, ∀ hpt : p i ≤ Γ (ν₀ + k + 1) t,
      (dd p Γ (insert c P) (ν₀ + k + 1) i t ≠ dd p Γ P (ν₀ + k + 1) i t ↔
        ∀ s, Best (feas (p i) (Γ (ν₀ + k)) (Γ (ν₀ + k + 1)) t) (val p Γ (insert c P) (ν₀ + k + 1) i t) s →
          (legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ s ∧ s ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2) := fun t ht hpt =>
    ((m1 t ht hpt).change (m2 t ht hpt)
      (G := fun s => (legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ s ∧ s ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2)
      (fun s hs => (hval t s hs).1) (fun s hs => (hval t s hs).2)).1
  rw [hchg t ht hpt]
  have hbest : ∀ t, ∀ ht : t ≤ M + Y, ∀ hpt : p i ≤ Γ (ν₀ + k + 1) t,
      ∃ s, Best (feas (p i) (Γ (ν₀ + k)) (Γ (ν₀ + k + 1)) t) (val p Γ (insert c P) (ν₀ + k + 1) i t) s := by
    intro t ht hpt
    obtain ⟨s, hs, e⟩ := (m1 t ht hpt).2
    exact ⟨s, (m1 t ht hpt).best.mpr ⟨hs, e⟩⟩
  conv_rhs => unfold legsH
  simp only
  split_ifs with hx
  · obtain ⟨c1, c2, c3⟩ := col_spec (Γ (ν₀ + k + 1)) (pivot_under hp h₀ hΓ hk i)
    have mono := fun t t' (h0 : colLo (Γ (ν₀ + k + 1)) (p i) ≤ t) (htt : t ≤ t')
        (h1 : t' ≤ colHi (Γ (ν₀ + k + 1)) (p i)) =>
      best_rows_mono (p := p) (Γ := Γ) (ν := ν₀ + k + 1) hP (i := i) htt (h1.trans c2) (Or.inr ⟨rfl, rfl⟩)
        (hbest t (by omega) ((c3 t (by omega)).mpr ⟨h0, by omega⟩))
        (hbest t' (by omega) ((c3 t' (by omega)).mpr ⟨by omega, h1⟩))
    have h' := (c3 t ht).mp hpt
    exact searchB_spec _ _ (by omega) (fun t t' h0 htt h1 => (mono t t' h0 htt h1).1)
      (fun t t' h0 htt h1 => (mono t t' h0 htt h1).2) t h'.1 h'.2
  · refine iff_of_false (fun h => ?_) (by simp only; omega)
    obtain ⟨s, hs⟩ := hbest t ht hpt
    have := h s hs
    omega

end RangeLIS.PaperText
