module

public import RangeLIS.LowerWhole.Main
public import RangeLIS.LowerWhole.RGood

/-!
# Whole-array lower bound: the randomised theorem

Definitions: `RDefs.lean`. Inside the proof the rates and constants are rounded up to rationals and
`cP` to a natural number (`rround`), since the budgets are computed.
* `rwhole_reduction`: rates `a < 1/5` and `b` with `2a + b < 1` give an algorithm that is
  `ROMvCorrect` (error at most `1/3`) and `ROMvFast ε` (on every seed).
* `rwhole_tradeoff`, `rwhole_lower`: the bounds under the conjecture for randomised algorithms.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand

/-! ### Costs -/

theorem rcostW_mono {D : RWLStruct} {cP KP cP' KP' : ℝ} {U Q U' Q' : ℕ → ℝ}
    (h : D.RCostW cP KP U Q) (hc : cP ≤ cP') (hK : KP ≤ KP') (hK0 : 0 ≤ KP')
    (hU : ∀ N, 1 ≤ N → U N ≤ U' N) (hQ : ∀ N, 1 ≤ N → Q N ≤ Q' N) : D.RCostW cP' KP' U' Q' := by
  intro hh a ops h1 h2 h3 h4 h5
  have hN : 1 ≤ a.length := List.length_pos_iff.mpr h1
  have := mul_le_mul_of_nonneg_left (hU _ hN) (Nat.cast_nonneg (α := ℝ) (nAssign ops))
  have := mul_le_mul_of_nonneg_left (hQ _ hN) (Nat.cast_nonneg (α := ℝ) (nReport ops))
  have := h hh a ops h1 h2 h3 h4 h5
  have : KP * (a.length : ℝ) ^ cP ≤ KP' * (a.length : ℝ) ^ cP' := mul_le_mul hK
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hc) (by positivity) hK0
  linarith

/-- Rational constants for the budgets. -/
theorem rround {D : RWLStruct} {cP KP a b : ℝ} {a' b' : ℚ} {U Q : ℕ → ℝ}
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (haa : a < a') (hbb : b < b') :
    ∃ KP' cU' : ℚ, 0 ≤ KP' ∧ 0 ≤ cU' ∧ D.RCostW ((⌈cP⌉₊ : ℕ) : ℝ) KP'
      (fun N => (cU' : ℝ) * (N : ℝ) ^ (a' : ℝ)) (fun N => (cU' : ℝ) * (N : ℝ) ^ (b' : ℝ)) := by
  obtain ⟨cU, hcU, hU', hQ'⟩ := rates hU hQ haa hbb
  obtain ⟨cU', hcU'⟩ := exists_rat_gt cU
  obtain ⟨KP', hKP'⟩ := exists_rat_gt (max KP 0)
  have hKP0 : (0 : ℝ) ≤ KP' := (le_max_right KP 0).trans hKP'.le
  refine ⟨KP', cU', by exact_mod_cast hKP0, by exact_mod_cast hcU.trans hcU'.le,
    rcostW_mono hcost (Nat.le_ceil cP) ((le_max_left KP 0).trans hKP'.le) hKP0
      (fun N hN => (hU' N hN).trans ?_) (fun N hN => (hQ' N hN).trans ?_)⟩ <;>
    exact mul_le_mul_of_nonneg_right hcU'.le (by positivity)

theorem prog_rfast {P : Prog} {arr : Block → Vector → List ℤ} (hP : P.Good arr) (kb : ℕ)
    (D : RWLStruct) {x y H : ℕ} {ρ δ k : ℝ} {cP : ℕ} {KP cU a b : ℚ}
    (s : Shape x y H cP a b ρ δ) (hk : 1 ≤ k) (hw : P.Within k x y ρ) (hKP : 0 ≤ KP)
    (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rprogAlg kb x y H P D cP KP cU a b) := by
  obtain ⟨G, hG0, hG⟩ := tiled_total s k hk
  have hH : (0 : ℝ) < H := by exact_mod_cast s.H_ge.1
  set σ := δ / H / 2
  have hσ : 0 < σ := by have := div_pos s.h0 hH; simp only [σ]; linarith
  set E : ℝ := 48 * KP + 48 * cU + 3 + kb
  have hKPr : (0 : ℝ) ≤ KP := by exact_mod_cast hKP
  have hcUr : (0 : ℝ) ≤ cU := by exact_mod_cast hcU
  have hkb0 : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
  have hE : 0 ≤ E := by simp only [E]; positivity
  set L : ℝ := 72 * (96 + 8 / σ)
  refine ⟨σ, hσ, G * (L * E), ?_⟩
  intro n M vs ω hn hvs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set m := copiesHalf n
  set K : ℝ := ((2 * m : ℕ) : ℝ)
  have hm : 1 ≤ 2 * m := by simp only [m, copiesHalf]; omega
  have hK1 : 1 ≤ K := Nat.one_le_cast.mpr hm
  have hKL : K ≤ L * (n : ℝ) ^ σ := by
    have := copies_le hσ n hn
    simp only [K]; push_cast; exact this
  have hkbF : (kb : ℝ) ≤ K * E := by
    have h1 : (kb : ℝ) ≤ E := by simp only [E]; linarith
    exact h1.trans (le_mul_of_one_le_left hE hK1)
  have hmain := hG kb (randTile kb P D (horizonW P (sizes x y H n) n) (2 * m) ω (budPreQ cP KP)
      (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R)) n M vs (K * E) hn hvs hkbF (by
    intro i j
    set b' := tileBlock n (sizes x y H n) M i j
    have ht := root_pos H n
    have hc : b'.C.toNat = root H n ^ x := Int.toNat_natCast _
    have hbb : b'.B.toNat = root H n ^ y := Int.toNat_natCast _
    have hsq : b'.C * b'.C ≤ b'.B := by
      have h : root H n ^ x * root H n ^ x ≤ root H n ^ y := by
        rw [← pow_add]; exact Nat.pow_le_pow_right ht (by have := s.hy; omega)
      change ((root H n ^ x : ℕ) : ℤ) * ((root H n ^ x : ℕ) : ℤ) ≤ ((root H n ^ y : ℕ) : ℤ)
      exact_mod_cast h
    have hl := hP.size b' rfl hsq
    have h1 := randTile_cost hP kb D (horizonW P (sizes x y H n) n) (2 * m) ω (budPreQ cP KP)
      (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R) b' rfl hsq
      (vs.map (fun v => tileVec n (sizes x y H n) v j)) n
      (by rw [List.length_map, hvs])
    dsimp only at h1
    rw [hc, hbb] at hl h1
    have hN : (1 : ℝ) ≤ (P.init b').length :=
      Nat.one_le_cast.mpr (List.length_pos_iff.mpr (hP.ne b'))
    refine ⟨((P.init b').length : ℝ), (P.nA (root H n ^ x) (root H n ^ y) : ℝ),
      (P.nR (root H n ^ x) (root H n ^ y) : ℝ), hN, (Nat.cast_le.mpr hl).trans (hw.sz _ ht),
      Nat.cast_nonneg _, hw.nA _ ht, Nat.cast_nonneg _, hw.nR _ ht, ?_⟩
    have h1' := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at h1'
    refine h1'.trans ?_
    have eK : (2 * (m : ℝ)) = K := by simp only [K]; push_cast; rfl
    rw [eK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have b1 := budPreQ_le (cP := cP) hKP (P.init b').length
    have b2 := budRunQ_le hcU ha hb n (P.init b').length (P.nA (root H n ^ x) (root H n ^ y))
      (P.nR (root H n ^ x) (root H n ^ y))
    set N : ℝ := ((P.init b').length : ℝ)
    set A : ℝ := (P.nA (root H n ^ x) (root H n ^ y) : ℝ)
    set R : ℝ := (P.nR (root H n ^ x) (root H n ^ y) : ℝ)
    have hA : 0 ≤ A := Nat.cast_nonneg _
    have hR : 0 ≤ R := Nat.cast_nonneg _
    have hN0 : 0 ≤ N := by linarith
    have pa : 1 ≤ N ^ (a : ℝ) := Real.one_le_rpow hN s.ha
    have pb : 1 ≤ N ^ (b : ℝ) := Real.one_le_rpow hN s.hb
    -- the parts of `tileCost`
    set T1 := N ^ (cP : ℝ)
    set T2 := (N + 1) ^ 2
    set T3 := (N + n * A) * N ^ (a : ℝ)
    set T4 := (N + n * R) * N ^ (b : ℝ)
    set T5 := n * (A + R + 1)
    have p1 : 0 ≤ T1 := by positivity
    have p2 : 1 ≤ T2 := by simp only [T2]; nlinarith
    have p3 : 0 ≤ T3 := by positivity
    have p4 : 0 ≤ T4 := by positivity
    have p5 : 0 ≤ T5 := by positivity
    have c3 : (N + n * A) * ((cU : ℝ) * (N ^ (a : ℝ) + 1)) ≤ 2 * (cU * T3) := by
      have h := mul_le_mul_of_nonneg_left (show N ^ (a : ℝ) + 1 ≤ 2 * N ^ (a : ℝ) by linarith)
        (show 0 ≤ (N + n * A) * (cU : ℝ) by positivity)
      calc _ = (N + n * A) * (cU : ℝ) * (N ^ (a : ℝ) + 1) := by ring
        _ ≤ _ := h
        _ = _ := by simp only [T3]; ring
    have c4 : (N + n * R) * ((cU : ℝ) * (N ^ (b : ℝ) + 1)) ≤ 2 * (cU * T4) := by
      have h := mul_le_mul_of_nonneg_left (show N ^ (b : ℝ) + 1 ≤ 2 * N ^ (b : ℝ) by linarith)
        (show 0 ≤ (N + n * R) * (cU : ℝ) by positivity)
      calc _ = (N + n * R) * (cU : ℝ) * (N ^ (b : ℝ) + 1) := by ring
        _ ≤ _ := h
        _ = _ := by simp only [T4]; ring
    have eT : E * tileCost cP a b n N A R =
        48 * (KP * T1) + 48 * (cU * T3) + 48 * (cU * T4) + 3 * T2 + kb * T2 + kb * T5 +
          (48 * KP * (T2 + T3 + T4 + T5) + 48 * cU * (T1 + T2 + T5) +
            3 * (T1 + T3 + T4 + T5) + kb * (T1 + T3 + T4)) := by
      simp only [E, tileCost, T1, T2, T3, T4, T5]; ring
    have rest : 0 ≤ 48 * KP * (T2 + T3 + T4 + T5) + 48 * cU * (T1 + T2 + T5) +
        3 * (T1 + T3 + T4 + T5) + kb * (T1 + T3 + T4) := by positivity
    rw [eT]
    linarith)
  refine hmain.trans ?_
  have e1 : (3 - δ / H : ℝ) = (3 - σ) + -σ := by simp only [σ]; ring
  have e2 : (n : ℝ) ^ σ * (n : ℝ) ^ (3 - δ / H) = (n : ℝ) ^ (3 - σ) := by
    rw [← Real.rpow_add hn0]; congr 1; simp only [σ]; ring
  calc G * (K * E) * (n : ℝ) ^ (3 - δ / H)
      ≤ G * (L * (n : ℝ) ^ σ * E) * (n : ℝ) ^ (3 - δ / H) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKL hE) hG0) (by positivity)
    _ = G * (L * E) * ((n : ℝ) ^ σ * (n : ℝ) ^ (3 - δ / H)) := by ring
    _ = G * (L * E) * (n : ℝ) ^ (3 - σ) := by rw [e2]

/-! ### The theorems -/

theorem rcorrectUpTo_id {D : RWLStruct} (h : D.RCorrectW) : D.RCorrectUpTo id := by
  intro hh a ops h1 h2 h3 h4 h5 j hj
  simp only [Option.map_id_fun, id_eq]
  exact h hh a ops h1 h2 h3 h4 h5 j hj

/-- **The randomised reduction.** -/
theorem rwhole_reduction (kb : ℕ) (D : RWLStruct) (hD : D.RCorrectW) (cP KP a b : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rwholeAlg kb x y H D cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rwholeAlg kb x y H D cP' KP' cU' a' b') := by
  obtain ⟨a', b', haa, hbb, h5', hab'⟩ := round5 h5 hab
  obtain ⟨KP', cU', qK, qc, hcost'⟩ := rround hcost hU hQ haa hbb
  have ha' : (0 : ℝ) ≤ a' := ha.trans haa.le
  have hb' : (0 : ℝ) ≤ b' := hb.trans hbb.le
  have qa : 0 ≤ a' := by exact_mod_cast ha'
  have qb : 0 ≤ b' := by exact_mod_cast hb'
  obtain ⟨x, y, H, δ, s⟩ := exists_shape (cP := ((⌈cP⌉₊ : ℕ) : ℝ)) ha' hb' h5' hab'
  refine ⟨x, y, H, ⌈cP⌉₊, KP', cU', a', b', s.exps, qK, qc, qa, qb, ?_, ?_⟩
  · refine prog_rcorrect lenProg_good kb D s.hy s.H_ge.2 s.H_ge.1 ?_ qc qa qb
      (rcorrectUpTo_id hD) hcost'
    intro c b hc hcb
    have h1 : 1 ≤ b := (Nat.mul_pos hc hc).trans_le hcb
    have h2 : c ≤ c * b := Nat.le_mul_of_pos_right _ h1
    change c ≤ _
    omega
  · exact prog_rfast lenProg_good kb D s (by norm_num) (lenProg_within x y) qK qc qa qb

/-- **The tradeoff**, randomised. -/
theorem rwhole_tradeoff (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rwholeAlg kb x y H D cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b := by
  by_contra h
  obtain ⟨h5, hab⟩ := not_or.mp h
  obtain ⟨x, y, H, cP', KP', cU', a', b', h0, h1, h2, h3, h4, hC, ε, hε, hF⟩ :=
    rwhole_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb (not_le.mp h5) (not_le.mp hab)
  exact hOMv ε hε _ (hclass x y H cP' KP' cU' a' b' h0 h1 h2 h3 h4) ⟨hC, hF⟩

/-- **The lower bound `N^(1/5)`**, randomised. -/
theorem rwhole_lower (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rwholeAlg kb x y H D cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectW) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.RCostW cP KP U U) (hU : Rate U a) (ha : 0 ≤ a) : 1 / 5 ≤ a := by
  rcases rwhole_tradeoff 𝒜' kb D hclass hOMv hD cP KP a a U U hcost hU hU ha ha with h | h
  · exact h
  · linarith

end RangeLIS.Lower.Whole
