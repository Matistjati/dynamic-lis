import RangeLIS.Short.LegRectsScores

/-!
# **lem:static-index (b)** of the short paper

**Paper (short proof):** `lem:static-index` (b).

| Text | Lean |
|---|---|
| slab `(a,b]`, heights `[h_-,h_+]`, "the `m` points in it" | `Pts Z a b c₀ c₁`, `m = Z.length` |
| "an antichain of vertices of the closed slab with heights `h_- ≤ h_1 < … < h_p ≤ h_+`" | `Sources ps a b c₀ c₁`; equal slots are allowed |
| "the scores `F_i(z)` … extended by `0` to `z < h_i`" | `leg Z b ps i₀ i z`; the names begin with `i₀` |
| "read directly" | the first component of `legRectsT`, with `legRead` |
| "a sum of at most `2m` signed rectangles in the pairs `(i,z)`" | the second component; signs `±1` (`Proper`) |
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects

open RangeLIS.Steps
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Pts pivot pivot_mem score_flat score_up up_near rectSum)
open RangeLIS.Curve.Text (L unit_le lg_le_L pow_mono six_le)
open RangeLIS.BelowHalf.Store (findGood)

/-- `F_i`, extended by `0`; the source `i₀ + k` is the member `k` of the list. -/
def leg (Z : List Point) (b : ℤ) (ps : List Point) (i₀ : ℤ) : Mat := fun i z => if (pivot ps (i - i₀)).2 ≤ z then score Z (pivot ps (i - i₀)) (b, z) else 0

/-- The number of points above `z`. -/
def above (Z : List Point) (z : ℤ) : ℕ := Z.countP fun c => decide (z < c.2)

/-- "counts only points with heights in …" -/
theorem score_few (Z : List Point) (v : Point) (b : ℤ) {z : ℤ} (h : v.2 ≤ z) : score Z v (b, z) + above Z z ≤ above Z v.2 := by
  have h1 := DynLIS.lis_le_length ((Z.filter (WaveLIS.interior v (b, z))).map Prod.snd)
  rw [List.length_map, ← List.countP_eq_length_filter] at h1
  have h2 : ∀ Z : List Point, Z.countP (WaveLIS.interior v (b, z)) + above Z z ≤ above Z v.2 := fun Z => by
    induction Z with
    | nil => simp [above]
    | cons c Z ih =>
      simp only [above, List.countP_cons] at ih ⊢
      have : (if WaveLIS.interior v (b, z) c = true then 1 else 0) + (if decide (z < c.2) = true then 1 else 0) ≤ if decide (v.2 < c.2) = true then 1 else 0 := by
        by_cases a : WaveLIS.interior v (b, z) c = true
        · have a' := a
          simp only [WaveLIS.interior, decide_eq_true_eq] at a'
          have a1 : ¬ z < c.2 := by omega
          have a2 : v.2 < c.2 := by omega
          simp [a, a1, a2]
        · by_cases a1 : z < c.2
          · have a2 : v.2 < c.2 := by omega
            simp [a, a1, a2]
          · simp [a, a1]
      omega
  have := h2 Z
  unfold score; push_cast; omega

theorem hts_drop (ps : List Point) (i₀ : ℤ) : ∀ (qs : List Point) (k : ℕ), ps.drop k = qs → k ≤ ps.length → Hts (fun i => (pivot ps (i - i₀)).2) (i₀ + ps.length - 1) (i₀ + k) (qs.map Prod.snd)
  | [], k, h, hk => by
    have := List.drop_eq_nil_iff.1 h
    simp only [List.map_nil, Hts]; omega
  | q :: qs, k, h, hk => by
    have hl : k < ps.length := by
      by_contra c
      rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
    have h' := h
    rw [List.drop_eq_getElem_cons hl] at h'
    obtain ⟨e1, e2⟩ := List.cons.inj h'
    simp only [List.map_cons, Hts]
    refine ⟨by omega, ?_, ?_⟩
    · rw [show i₀ + (k : ℤ) - i₀ = k by omega, pivot, Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, e1]; rfl
    · have := hts_drop ps i₀ qs (k + 1) e2 hl
      push_cast at this
      rwa [← add_assoc] at this

/-- The scores of the sources are such a family. -/
theorem leg_fam {Z ps : List Point} {a b c₀ c₁ : ℤ} (hZ : Pts Z a b c₀ c₁) (hp : Sources ps a b c₀ c₁) (i₀ : ℤ) :
    Fam (leg Z b ps i₀) (fun i => (pivot ps (i - i₀)).2) (above Z) i₀ (i₀ + ps.length - 1) c₀ c₁ := by
  have ins : ∀ i, i₀ ≤ i → i ≤ i₀ + ps.length - 1 → _ := fun i h1 h2 => hp.inside _ (pivot_mem (ps := ps) (p := i - i₀) ⟨by omega, by omega⟩)
  refine ⟨fun i h1 h2 => (ins i h1 h2).2, fun i h1 h2 => ?_, fun i z h1 h2 hz => ?_, fun i z h1 h2 hz hz' => ?_, fun i z h1 h2 hz hz' => ?_, fun i z h1 h2 hz hz' => ?_⟩
  · exact (src_lt hp (p := i - 1 - i₀) (q := i - i₀) (by omega) (by omega) (by omega)).2
  · unfold leg
    split_ifs with c
    · exact score_flat hz
    · rfl
  · unfold leg
    beta_reduce at hz
    rw [if_pos hz, if_pos (by omega)]
    have h3 := score_up hZ.sorted (u := pivot ps (i - i₀)) (v := (b, z)) (w := (b, z + 1)) ⟨(ins i h1 h2).1.2, hz⟩ ⟨le_rfl, by dsimp only; omega⟩
    have h4 := up_near hZ.sorted hZ.keys b (show z ≤ z + 1 by omega) (pivot ps (i - i₀))
    omega
  · beta_reduce at hz
    have l := src_lt hp (p := i - 1 - i₀) (q := i - i₀) (by omega) (by omega) (by omega)
    unfold leg
    rw [if_pos hz, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have := (grid_monge hZ.sorted (⟨l.1, l.2.le⟩ : NW (pivot ps (i - 1 - i₀)) (pivot ps (i - i₀))) (⟨le_rfl, by dsimp only; omega⟩ : NW (b, z) (b, z + 1))
      (⟨(ins (i - 1) (by omega) (by omega)).1.2, by dsimp only; omega⟩ : pivot ps (i - 1 - i₀) ≤ (b, z + 1)) (⟨(ins i (by omega) h2).1.2, hz⟩ : pivot ps (i - i₀) ≤ (b, z))).2.2
    omega
  · beta_reduce at hz ⊢
    unfold leg
    rw [if_pos hz]
    exact score_few Z _ b hz

/-- **lem:static-index (b).**  "Let `v_1,…,v_p` be an antichain of vertices of the closed slab with heights `h_- ≤ h_1 < … < h_p ≤ h_+`.  In `≲ 1+m+p` time one can prepare the scores `F_i(z)`, `h_i ≤ z ≤ h_+`, so that they are read directly, and describe them, extended by `0` to `z < h_i`, as a sum of at most `2m` signed rectangles in the pairs `(i,z)`." -/
theorem lem_static_index_b : ∃ β, ∀ (n : ℕ) (Z ps : List Point) (a b c₀ c₁ i₀ : ℤ), Pts Z a b c₀ c₁ → Sources ps a b c₀ c₁ → a ≤ b → c₀ ≤ c₁ → b - a ≤ n → c₁ - c₀ ≤ n →
    let r := legRectsT Z ps a b c₀ c₁ i₀
    r.cost ≤ L n ^ β * (1 + Z.length + ps.length) ∧
      (∀ i z, i₀ ≤ i → i ≤ i₀ + ps.length - 1 → (pivot ps (i - i₀)).2 ≤ z → z ≤ c₁ →
        (legRead r.val.1 ps.length a b c₀ i₀ i z).val = score Z (pivot ps (i - i₀)) (b, z) ∧ (legRead r.val.1 ps.length a b c₀ i₀ i z).cost ≤ L n ^ β) ∧
      r.val.2.length ≤ 2 * Z.length ∧ (∀ x ∈ r.val.2, Proper i₀ (i₀ + ps.length - 1) c₀ c₁ x) ∧
      ∀ i z, i₀ ≤ i → i ≤ i₀ + ps.length - 1 → z ≤ c₁ → rectSum r.val.2 i z = leg Z b ps i₀ i z := by
  obtain ⟨β, hβ⟩ := scores_spec
  obtain ⟨P, h₂⟩ := findGood
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = P.c + P.e + (β + 1) + 1 := ⟨_, rfl⟩
  refine ⟨β + γ + 3, fun n Z ps a b c₀ c₁ i₀ hZ hp hab hc hn hn' => ?_⟩
  have six := six_le n
  have H := leg_fam hZ hp i₀
  obtain ⟨g1, g2⟩ := hβ n Z ps a b c₀ c₁ hZ hp hab hc hn hn'
  have rd := g2 i₀
  generalize hR : scoresT Z ps a b c₀ c₁ = R at g1 g2 rd
  have e : Hts (fun i => (pivot ps (i - i₀)).2) (i₀ + ps.length - 1) i₀ (ps.map Prod.snd) := by simpa using hts_drop ps i₀ ps 0 rfl (Nat.zero_le _)
  obtain ⟨f1, f2, f3, f4⟩ := fam_spec (n := n) (κ := L n ^ β) h₂ H (by omega) (fun i z h1 h2 h3 h4 => by
    unfold leg; rw [if_pos h3]; exact rd i z h1 h2 h3 h4) e Z.length fun z => List.countP_le_length
  intro r
  have ev : r.val = (R.val, (famT (legRead R.val ps.length a b c₀ i₀) i₀ (i₀ + ps.length - 1) c₁ (ps.map Prod.snd)).val) := by
    simp only [r, legRectsT, hR, val_bind, val_lenL, val_mapL, val_pure]
  have ec : r.cost = R.cost + ((ps.length + 1) + ((ps.length + 1) + (famT (legRead R.val ps.length a b c₀ i₀) i₀ (i₀ + ps.length - 1) c₁ (ps.map Prod.snd)).cost)) := by
    simp only [r, legRectsT, hR, cost_bind, val_bind, val_lenL, cost_lenL, val_mapL, cost_mapL, cost_pure, Nat.add_zero]
  rw [ev, ec]
  rw [List.length_map] at f3
  refine ⟨?_, fun i z h1 h2 h3 h4 => ⟨(rd i z h1 h2 h3 h4).1, (rd i z h1 h2 h3 h4).2.trans (pow_mono n (by omega))⟩, f2, f1, f4⟩
  -- the cost
  have p1 : 1 ≤ L n ^ β := Nat.pow_pos (by omega)
  have p2 : 1 ≤ L n ^ γ := Nat.pow_pos (by omega)
  have k0 : 2 * L n ^ β ≤ L n ^ (β + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have k1 : P.unit n (2 * L n ^ β) ≤ L n ^ γ := hγ ▸ unit_le P (lg_le_L n) k0
  have k2 : rowC P n (L n ^ β) ≤ 7 * (L n ^ β * L n ^ γ) := by
    unfold rowC
    have a1 : L n ^ γ ≤ L n ^ β * L n ^ γ := Nat.le_mul_of_pos_left _ p1
    have a2 : L n ^ β ≤ L n ^ β * L n ^ γ := Nat.le_mul_of_pos_right _ p2
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = L n ^ β * L n ^ γ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + Z.length + ps.length := ⟨_, rfl⟩
  have a2 : L n ^ β ≤ X := hX ▸ Nat.le_mul_of_pos_right _ p2
  have k3 : rowC P n (L n ^ β) * (2 * Z.length + 4 * ps.length + 1) ≤ 7 * X * (4 * y) := Nat.mul_le_mul (hX ▸ k2) (by omega)
  have k4 : L n ^ β * (1 + Z.length + ps.length) ≤ X * y := hy ▸ Nat.mul_le_mul_right _ a2
  have k5 : y ≤ X * y := Nat.le_mul_of_pos_left _ (p1.trans a2)
  have k6 : 31 * (X * y) ≤ L n ^ 3 * (X * y) := Nat.mul_le_mul_right _ (by calc 31 ≤ 6 ^ 3 := by norm_num
                                                                              _ ≤ _ := Nat.pow_le_pow_left six 3)
  have k7 : L n ^ (β + γ + 3) * (1 + Z.length + ps.length) = L n ^ 3 * (X * y) := by rw [hX, hy]; ring
  have k8 : 7 * X * (4 * y) = 28 * (X * y) := by ring
  rw [k7]; omega

end RangeLIS.Short.LegRects
