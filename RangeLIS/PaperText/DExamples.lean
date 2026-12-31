import RangeLIS.PaperText.DLayer
import RangeLIS.PaperText.DSelPoint
import RangeLIS.PaperText.DShort

/-!
# The hypotheses of the lemmas are possible

`layer_hypotheses`: for *every* antichain of vertices, every set of points at the build and every relevant point that
appears, all objects that the lemmas assume exist.  Two concrete layers follow, one where `c` is in strip `1` and one
where it is in strip `2`.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ}

/-- All hypotheses of `lem_strip_*`, `lem_switches_*`, `lem_full`, `lem_strip_selector_*` and `lem_layer_ii` at once. -/
theorem layer_hypotheses {p : Fin r → Pair} (hp : Pivots M Y p) {P₀ P : Finset Pair} (h₀ : PointSet M Y P₀) (S : ℕ)
    {c : Pair} (hc : c ∉ P) (hP : PointSet M Y (insert c P)) (hrel : Relevant p c) :
    ∃ (g ν₀ : ℕ) (Γ : ℕ → Staircase M Y) (r₀ r₁ πu πd : ℕ → ℕ), LayerStairs p P₀ S g Γ ∧ (1 ≤ ν₀ ∧ ν₀ ≤ g) ∧
      c ∈ strip p Γ (insert c P) ν₀ ∧ StLe (Γ (ν₀ - 1)) (Γ ν₀) ∧
      IsStrip (Γ (ν₀ - 1)) (Γ ν₀) (insert c (strip p Γ P ν₀)) ∧
      IsRows (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c r₀ r₁ ∧
      IsKernel (insert c (strip p Γ P ν₀)) (Γ (ν₀ - 1)) (Γ ν₀) πu ∧
      IsKernel (strip p Γ P ν₀) (Γ (ν₀ - 1)) (Γ ν₀) πd := by
  obtain ⟨g, Γ, hΓ⟩ := exists_layerStairs hp h₀ S
  obtain ⟨ν₀, ⟨h1, h2⟩, _⟩ := exists_strip hp h₀ hP hΓ (Finset.mem_insert_self c P) hrel
  have hle := stairs_mono hp h₀ hΓ (show ν₀ - 1 ≤ ν₀ by omega) h1.2
  have hst := isStrip_strip (p := p) (Γ := Γ) (ν := ν₀) hP
  rw [strip_insert h2] at hst
  have hcA : c ∉ strip p Γ P ν₀ := fun h => hc (Finset.mem_filter.mp h).1
  obtain ⟨r₀, r₁, hr⟩ := exists_rows (Γ := Γ (ν₀ - 1)) (Γ' := Γ ν₀) hcA hst.pts.injPos
  obtain ⟨πu, hu⟩ := exists_kernel hle hst
  obtain ⟨πd, hd⟩ := exists_kernel hle (isStrip_strip (p := p) (Γ := Γ) (ν := ν₀) (hP.mono (Finset.subset_insert _ _)))
  exact ⟨g, ν₀, Γ, r₀, r₁, πu, πd, hΓ, h1, h2, hle, hst, hr, hu, hd⟩

instance (M Y : ℕ) (P : Finset Pair) : Decidable (PointSet M Y P) :=
  decidable_of_iff ((∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ M) ∧ (∀ c ∈ P, 1 ≤ c.2 ∧ c.2 ≤ Y) ∧
    (∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c = c') ∧ ∀ c ∈ P, ∀ c' ∈ P, c.2 = c'.2 → c = c')
    ⟨fun ⟨a, b, d, e⟩ => ⟨a, b, d, e⟩, fun ⟨a, b, d, e⟩ => ⟨a, b, d, e⟩⟩

/-- Two pivots, a point at the build, and a point that appears. -/
def pEx : Fin 2 → Pair := ![(2, 0), (0, 1)]

theorem pEx_pivots : Pivots 3 3 pEx := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> simp [pEx, IsVertex]
  · fin_cases i <;> fin_cases j <;> simp [pEx] at h ⊢

example : Pivots 3 3 pEx ∧ PointSet 3 3 {(1, 2)} ∧ ((3, 3) : Pair) ∉ ({(1, 2)} : Finset Pair) ∧
    PointSet 3 3 (insert (3, 3) {(1, 2)}) ∧ Relevant pEx (3, 3) :=
  ⟨pEx_pivots, by decide, by decide, by decide, ⟨0, by decide⟩⟩

/-- A layer with two strips: `S = 1`, the point `(1,2)` has side rank 1 and `(2,3)` has side rank 2, so `g = 2`, and a
new point `(3,4)` is in strip 2. -/
theorem second_strip : ∃ (p : Fin 1 → Pair) (P₀ : Finset Pair) (c : Pair) (Γ : ℕ → Staircase 3 4),
    Pivots 3 4 p ∧ PointSet 3 4 P₀ ∧ c ∉ P₀ ∧ PointSet 3 4 (insert c P₀) ∧ LayerStairs p P₀ 1 2 Γ ∧
      c ∈ strip p Γ (insert c P₀) 2 := by
  have hp : Pivots 3 4 (fun _ : Fin 1 => ((0 : ℤ), (0 : ℤ))) :=
    ⟨fun _ => ⟨by simp, by simp, by simp, by simp⟩, fun i j h => absurd h (by omega)⟩
  have h₀ : PointSet 3 4 {(1, 2), (2, 3)} := by decide
  have hP : PointSet 3 4 (insert (3, 4) {(1, 2), (2, 3)}) := by decide
  obtain ⟨g, Γ, hΓ⟩ := exists_layerStairs hp h₀ 1
  have hsup : (rel (fun _ : Fin 1 => ((0 : ℤ), (0 : ℤ))) {(1, 2), (2, 3)}).sup
      (rankIn (rel (fun _ : Fin 1 => ((0 : ℤ), (0 : ℤ))) {(1, 2), (2, 3)})) = 2 := by decide
  have hg : g = 2 := by
    rw [hΓ.g_eq, hsup]; norm_num
  subst hg
  refine ⟨_, _, (3, 4), Γ, hp, h₀, by decide, hP, hΓ, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ⟨0, by decide⟩, ?_, ?_⟩
  · intro hu
    refine hΓ.mid_past 1 (by omega) (by omega) (2, 3) (by decide) (by decide) (under_mono ?_ hu)
    exact ⟨by norm_num, by norm_num⟩
  · exact under_top hΓ (hP.isVertex (Finset.mem_insert_self _ _))

/-- "The full columns need not form an interval."  The smallest example: `M = Y = 3`, the strip between the lowest and
the highest staircase with the points `(1,3), (3,1)`, and `c = (2,2)`.  The columns `2` and `4` are full, and `3` is not. -/
theorem full_columns_gap : let A : Finset Pair := {(1, 3), (3, 1)}
    IsStrip (lowest 3 3) (highest 3 3) (insert (2, 2) A) ∧ Full (lowest 3 3) (highest 3 3) A (2, 2) 2 ∧
      ¬ Full (lowest 3 3) (highest 3 3) A (2, 2) 3 ∧ Full (lowest 3 3) (highest 3 3) A (2, 2) 4 := by
  refine ⟨(short_strip (by decide)).1, ⟨4, by decide, by decide⟩, ?_, ⟨2, by decide, by decide⟩⟩
  rintro ⟨s, hs, h⟩
  refine h ?_
  clear h
  interval_cases s <;> decide

end RangeLIS.PaperText
