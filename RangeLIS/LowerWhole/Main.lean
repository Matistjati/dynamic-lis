module

public import RangeLIS.LowerWhole.Total

/-!
# Whole-array lower bound: the deterministic theorem

* `wholeAlg_correct`: the algorithm of `Defs.lean` is correct for all parameters.
* `rate_rpow`, `rate_eta`: which functions have a `Rate`.
* `whole_reduction`: rates `a < 1/5` for assignments and `b` for reports, `2a + b < 1`, give
  exponents with `TileExps` for which the algorithm is `OMvCorrect` and `OMvFast ε`, `ε > 0`.
* `whole_tradeoff`: under the OMv conjecture `a ≥ 1/5` or `2a + b ≥ 1`. `whole_lower`: `a ≥ 1/5` if
  both have rate `a`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final

/-- The bounds of a program in powers of `t`. -/
structure Prog.Within (P : Prog) (k : ℝ) (x y : ℕ) (ρ : ℝ) : Prop where
  sz : ∀ t : ℕ, 1 ≤ t → (P.sz (t ^ x) (t ^ y) : ℝ) ≤ k * (t : ℝ) ^ (3 * x + y : ℝ)
  nA : ∀ t : ℕ, 1 ≤ t → (P.nA (t ^ x) (t ^ y) : ℝ) ≤ k * (t : ℝ) ^ (x + y : ℝ)
  nR : ∀ t : ℕ, 1 ≤ t → (P.nR (t ^ x) (t ^ y) : ℝ) ≤ k * (t : ℝ) ^ ρ

theorem rpow_cast {t p : ℕ} {q : ℝ} (h : q = p) : (t : ℝ) ^ q = ((t ^ p : ℕ) : ℝ) := by
  rw [h, Real.rpow_natCast]; push_cast; rfl

theorem lenProg_within (x y : ℕ) : lenProg.Within 2200 x y x where
  sz t _ := by
    rw [rpow_cast (p := 3 * x + y) (by push_cast; ring)]
    refine le_of_eq ?_
    simp only [lenProg]; push_cast; ring
  nA t ht := by
    rw [rpow_cast (p := x + y) (by push_cast; ring)]
    have : lenProg.nA (t ^ x) (t ^ y) = 332 * t ^ (x + y) := by simp only [lenProg]; ring
    rw [this]; push_cast
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  nR t ht := by
    rw [rpow_cast rfl]
    have : (0 : ℝ) ≤ ((t ^ x : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [lenProg]
    linarith

/-! ### Costs -/

theorem costW_mono {D : WLStruct} {cP KP : ℝ} {U Q U' Q' : ℕ → ℝ} (h : D.CostW cP KP U Q)
    (hU : ∀ N, 1 ≤ N → U N ≤ U' N) (hQ : ∀ N, 1 ≤ N → Q N ≤ Q' N) : D.CostW cP KP U' Q' := by
  intro a ops h1 h2 h3
  have hN : 1 ≤ a.length := List.length_pos_iff.mpr h1
  have := mul_le_mul_of_nonneg_left (hU _ hN) (Nat.cast_nonneg (α := ℝ) (nAssign ops))
  have := mul_le_mul_of_nonneg_left (hQ _ hN) (Nat.cast_nonneg (α := ℝ) (nReport ops))
  have := h a ops h1 h2 h3
  linarith

theorem rate_rpow (c a : ℝ) : Rate (fun N => c * (N : ℝ) ^ a) a := by
  intro a' ha
  refine ⟨|c|, fun N hN => ?_⟩
  exact mul_le_mul (le_abs_self c) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ha.le)
    (by positivity) (abs_nonneg c)

/-- `c·N^(a + η(N))` with `η(N) → 0`. -/
theorem rate_eta (c a : ℝ) {η : ℕ → ℝ} (hη : Filter.Tendsto η Filter.atTop (nhds 0)) :
    Rate (fun N => c * (N : ℝ) ^ (a + η N)) a := by
  intro a' ha
  obtain ⟨N₀, h₀⟩ := Filter.eventually_atTop.mp (hη.eventually (gt_mem_nhds (sub_pos.mpr ha)))
  refine ⟨|c| * (1 + ∑ N ∈ Finset.range N₀, (N : ℝ) ^ (a + η N) * ((N : ℝ) ^ a')⁻¹), fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : ∀ m ∈ Finset.range N₀, 0 ≤ (m : ℝ) ^ (a + η m) * ((m : ℝ) ^ a')⁻¹ :=
    fun m _ => by positivity
  have hp : 0 < (N : ℝ) ^ a' := by positivity
  have key : (N : ℝ) ^ (a + η N) ≤
      (1 + ∑ m ∈ Finset.range N₀, (m : ℝ) ^ (a + η m) * ((m : ℝ) ^ a')⁻¹) * (N : ℝ) ^ a' := by
    by_cases h : N₀ ≤ N
    · have h1 := h₀ N h
      calc (N : ℝ) ^ (a + η N) ≤ (N : ℝ) ^ a' :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ ≤ _ := le_mul_of_one_le_left hp.le (by linarith [Finset.sum_nonneg hs])
    · have h1 := Finset.single_le_sum hs (Finset.mem_range.mpr (not_le.mp h))
      calc (N : ℝ) ^ (a + η N) = (N : ℝ) ^ (a + η N) * ((N : ℝ) ^ a')⁻¹ * (N : ℝ) ^ a' := by
            rw [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp.le
  calc c * (N : ℝ) ^ (a + η N) ≤ |c| * (N : ℝ) ^ (a + η N) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| * ((1 + ∑ m ∈ Finset.range N₀, (m : ℝ) ^ (a + η m) * ((m : ℝ) ^ a')⁻¹) *
          (N : ℝ) ^ a') := mul_le_mul_of_nonneg_left key (abs_nonneg c)
    _ = _ := by ring

/-- Two functions with rates below `a'` and `b'`, with one constant. -/
theorem rates {U Q : ℕ → ℝ} {a b a' b' : ℝ} (hU : Rate U a) (hQ : Rate Q b) (ha : a < a')
    (hb : b < b') : ∃ c : ℝ, 0 ≤ c ∧ (∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ a') ∧
      ∀ N : ℕ, 1 ≤ N → Q N ≤ c * (N : ℝ) ^ b' := by
  obtain ⟨c₁, h₁⟩ := hU a' ha
  obtain ⟨c₂, h₂⟩ := hQ b' hb
  refine ⟨max 0 (max c₁ c₂), le_max_left _ _, fun N hN => (h₁ N hN).trans ?_,
    fun N hN => (h₂ N hN).trans ?_⟩ <;>
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  · exact (le_max_left c₁ c₂).trans (le_max_right _ _)
  · exact (le_max_right c₁ c₂).trans (le_max_right _ _)

section General

variable {P : Prog} {arr : Block → Vector → List ℤ} (hP : P.Good arr) (kb : ℕ) (D : WLStruct)
include hP

theorem prog_correct (hD : D.CorrectUpTo P.mod) (z : ℕ → Sizes) :
    OMvCorrect (tiled kb z (detTile kb P D)) := by
  intro n M vs hn _
  exact tiled_correct kb z _ n hn M vs (fun x _ y _ => detTile_correct hP kb D hD _ _)

theorem prog_fast {x y H : ℕ} {cP a b ρ δ k KP cU : ℝ} (s : Shape x y H cP a b ρ δ)
    (hk : 1 ≤ k) (hw : P.Within k x y ρ)
    (hcost : D.CostW cP KP (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) :
    ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (tiled kb (sizes x y H) (detTile kb P D)) := by
  obtain ⟨G, -, hG⟩ := tiled_total s k hk
  have hH : (0 : ℝ) < H := by exact_mod_cast s.H_ge.1
  refine ⟨δ / H, div_pos s.h0 hH, G * (|KP| + kb + |cU|), ?_⟩
  intro n M vs hn hvs
  refine hG kb _ n M vs _ hn hvs (by linarith [abs_nonneg KP, abs_nonneg cU]) ?_
  intro i j
  set b' := tileBlock n (sizes x y H n) M i j
  have hcost' := costW_mono hcost (U' := fun N => |cU| * (N : ℝ) ^ a)
    (Q' := fun N => |cU| * (N : ℝ) ^ b)
    (fun N _ => mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (fun N _ => mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have ht := root_pos H n
  have hc : b'.C.toNat = root H n ^ x := Int.toNat_natCast _
  have hb : b'.B.toNat = root H n ^ y := Int.toNat_natCast _
  have hsq : b'.C * b'.C ≤ b'.B := by
    have h : root H n ^ x * root H n ^ x ≤ root H n ^ y := by
      rw [← pow_add]; exact Nat.pow_le_pow_right ht (by have := s.hy; omega)
    change ((root H n ^ x : ℕ) : ℤ) * ((root H n ^ x : ℕ) : ℤ) ≤ ((root H n ^ y : ℕ) : ℤ)
    exact_mod_cast h
  have hl := hP.size b' rfl hsq
  have h1 := detTile_cost hP kb D hcost' b' rfl hsq (by positivity) (by positivity)
    (vs.map (fun v => tileVec n (sizes x y H n) v j)) n (by rw [List.length_map, hvs])
  rw [hc, hb] at hl h1
  have hN : (1 : ℝ) ≤ (P.init b').length :=
    Nat.one_le_cast.mpr (List.length_pos_iff.mpr (hP.ne b'))
  refine ⟨((P.init b').length : ℝ), (P.nA (root H n ^ x) (root H n ^ y) : ℝ),
    (P.nR (root H n ^ x) (root H n ^ y) : ℝ), hN, (Nat.cast_le.mpr hl).trans (hw.sz _ ht),
    Nat.cast_nonneg _, hw.nA _ ht, Nat.cast_nonneg _, hw.nR _ ht, h1.trans ?_⟩
  set N : ℝ := ((P.init b').length : ℝ)
  set A : ℝ := (P.nA (root H n ^ x) (root H n ^ y) : ℝ)
  set R : ℝ := (P.nR (root H n ^ x) (root H n ^ y) : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := by linarith
  have hkb : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
  set F := |KP| + kb + |cU|
  have f1 : KP ≤ F := by have := le_abs_self KP; have := abs_nonneg cU; simp only [F]; linarith
  have f2 : (kb : ℝ) ≤ F := by have := abs_nonneg KP; have := abs_nonneg cU; simp only [F]; linarith
  have f3 : |cU| ≤ F := by have := abs_nonneg KP; simp only [F]; linarith
  have e1 := mul_le_mul_of_nonneg_right f1 (show 0 ≤ N ^ cP by positivity)
  have e2 := mul_le_mul_of_nonneg_right f2 (show 0 ≤ (N + 1) ^ 2 by positivity)
  have e3 := mul_le_mul_of_nonneg_right f3 (show 0 ≤ (N + n * A) * N ^ a by positivity)
  have e4 := mul_le_mul_of_nonneg_right f3 (show 0 ≤ (N + n * R) * N ^ b by positivity)
  have e6 : 0 ≤ |cU| * (N * N ^ a) := by positivity
  have e7 : 0 ≤ |cU| * (N * N ^ b) := by positivity
  have e5 := mul_le_mul_of_nonneg_right f2 (show 0 ≤ n * (A + R + 1) by positivity)
  unfold tileCost
  linarith

end General

/-! ### The theorems -/

/-- Rationals a little above `a` and `b`. -/
theorem round5 {a b : ℝ} (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ a' b' : ℚ, a < a' ∧ b < b' ∧ (a' : ℝ) < 1 / 5 ∧ 2 * (a' : ℝ) + b' < 1 := by
  set η := (1 - 2 * a - b) / 4
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn
    (show a < min (1 / 5) (a + η) from lt_min h5 (by linarith))
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show b < b + η by linarith)
  have h1 := ha2.trans_le (min_le_left _ _)
  have h2 := ha2.trans_le (min_le_right _ _)
  exact ⟨a', b', ha1, hb1, h1, by simp only [η] at h2 hb2; linarith⟩

theorem correctUpTo_id {D : WLStruct} (h : D.CorrectW) : D.CorrectUpTo id := by
  intro a ops h1 h2 h3
  rw [h a ops h1 h2 h3]

/-- The algorithm is correct for all parameters. -/
theorem wholeAlg_correct (kb x y H : ℕ) (D : WLStruct) (hD : D.CorrectW) :
    OMvCorrect (wholeAlg kb x y H D) :=
  prog_correct lenProg_good kb D (correctUpTo_id hD) _

/-- **The reduction.** -/
theorem whole_reduction (kb : ℕ) (D : WLStruct) (hD : D.CorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.CostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (wholeAlg kb x y H D) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (wholeAlg kb x y H D) := by
  obtain ⟨a', b', haa, hbb, h5', hab'⟩ := round5 h5 hab
  obtain ⟨cU, -, hU', hQ'⟩ := rates hU hQ haa hbb
  obtain ⟨x, y, H, δ, s⟩ := exists_shape (cP := cP) (ha.trans haa.le) (hb.trans hbb.le) h5' hab'
  exact ⟨x, y, H, s.exps, wholeAlg_correct kb x y H D hD,
    prog_fast lenProg_good kb D s (by norm_num) (lenProg_within x y) (costW_mono hcost hU' hQ')⟩

/-- **The tradeoff** between assignments and reports. -/
theorem whole_tradeoff (𝒜' : OMvAlg → Prop) (kb : ℕ) (D : WLStruct)
    (hclass : ∀ x y H : ℕ, TileExps x y H → 𝒜' (wholeAlg kb x y H D)) (hOMv : OMvConj 𝒜')
    (hD : D.CorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ) (hcost : D.CostW cP KP U Q)
    (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 / 5 ≤ a ∨ 1 ≤ 2 * a + b := by
  by_contra h
  obtain ⟨h5, hab⟩ := not_or.mp h
  obtain ⟨x, y, H, h0, hC, ε, hε, hF⟩ :=
    whole_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb (not_le.mp h5) (not_le.mp hab)
  exact hOMv ε hε _ (hclass x y H h0) ⟨hC, hF⟩

/-- **The lower bound `N^(1/5)`** for the length of the whole array. -/
theorem whole_lower (𝒜' : OMvAlg → Prop) (kb : ℕ) (D : WLStruct)
    (hclass : ∀ x y H : ℕ, TileExps x y H → 𝒜' (wholeAlg kb x y H D)) (hOMv : OMvConj 𝒜')
    (hD : D.CorrectW) (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.CostW cP KP U U)
    (hU : Rate U a) (ha : 0 ≤ a) : 1 / 5 ≤ a := by
  rcases whole_tradeoff 𝒜' kb D hclass hOMv hD cP KP a a U U hcost hU hU ha ha with h | h
  · exact h
  · linarith

end RangeLIS.Lower.Whole
