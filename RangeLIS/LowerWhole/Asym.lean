module

public import RangeLIS.LowerFinal.Roots
public import RangeLIS.LowerWhole.Tiled

/-!
# Whole-array lower bound: exponents

`t = root H n`, tiles with `c = t^x` rows and `c·b` columns, `b = t^y`; arrays of length
`N ≤ k·t^(3x+y)`, for each vector `A ≤ k·t^(x+y)` assignments and `R ≤ k·t^ρ` reports.
* `root_pow_le`, `lt_root_pow`: `t^H ≤ n < (2t)^H`.
* `tileCost`: the cost of a tile without constants; `tile_bound`: it is `O(n·t^(2x+y−δ))` if
  `δ ≤ 1`, `δ ≤ x − a(3x+y)`, `δ ≤ 2x + y − ρ − b(3x+y)` and `H` is large.
* `total_bound`: tiles of this cost and the charges of `tiled` make `O(n³·t^(−δ))`.
* `root_rpow`: `t^(−δ) ≤ 2^δ·n^(−δ/H)`.
* `exists_params`: `a < 1/5` and `2a + b < 1` give naturals `x, y` that make `δ > 0` possible.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Final

theorem root_pos (H n : ℕ) : 1 ≤ root H n := le_max_left _ _

theorem root_pow_le {H n : ℕ} (hH : 1 ≤ H) (hn : 1 ≤ n) : root H n ^ H ≤ n := by
  unfold root
  rcases max_choice 1 (iroot H n) with h | h <;> rw [h]
  · rwa [one_pow]
  · exact Nat.findGreatest_spec (P := fun k => k ^ H ≤ n) (Nat.zero_le n)
      (by rw [zero_pow (by omega)]; omega)

theorem lt_root_pow {H n : ℕ} (hH : 1 ≤ H) : n < (2 * root H n) ^ H := by
  have h1 : iroot H n + 1 ≤ 2 * root H n := by unfold root; omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left h1 H)
  by_contra h
  have h := not_lt.mp h
  by_cases hk : iroot H n + 1 ≤ n
  · exact Nat.findGreatest_is_greatest (P := fun k => k ^ H ≤ n) (n := n)
      (Nat.lt_succ_self _) hk h
  · have := Nat.le_self_pow (n := H) (by omega) (iroot H n + 1)
    omega

theorem root_rpow {H n : ℕ} (hH : 1 ≤ H) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (root H n : ℝ) ^ (-δ) ≤ 2 ^ δ * (n : ℝ) ^ (-(δ / H)) := by
  have ht : (0 : ℝ) < root H n := by exact_mod_cast root_pos H n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 : (n : ℝ) ≤ (2 * root H n : ℝ) ^ (H : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (lt_root_pow hH).le
  have h2 : (n : ℝ) ^ (δ / H) ≤ (2 * root H n : ℝ) ^ δ := by
    calc (n : ℝ) ^ (δ / H) ≤ ((2 * root H n : ℝ) ^ (H : ℝ)) ^ (δ / H) :=
          Real.rpow_le_rpow hn'.le h1 (by positivity)
      _ = (2 * root H n : ℝ) ^ δ := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
  rw [Real.mul_rpow (by norm_num) ht.le] at h2
  rw [Real.rpow_neg ht.le, Real.rpow_neg hn'.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact h2

/-- The cost of a tile without constants: preprocessing, tables, assignments, reports, issuing. -/
noncomputable def tileCost (cP a b n N A R : ℝ) : ℝ :=
  N ^ cP + (N + 1) ^ 2 + (N + n * A) * N ^ a + (N + n * R) * N ^ b + n * (A + R + 1)

theorem tile_bound (x y H : ℕ) (cP a b ρ δ k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ x + y) (h1 : δ ≤ 1) (hx : 1 ≤ x)
    (hA : δ ≤ x - a * (3 * x + y)) (hR : δ ≤ 2 * x + y - ρ - b * (3 * x + y))
    (hH : max cP 2 * (3 * x + y) ≤ H) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n t N A R : ℝ, 1 ≤ t → t ^ (H : ℝ) ≤ n → 1 ≤ N →
      N ≤ k * t ^ (3 * x + y : ℝ) → 0 ≤ A → A ≤ k * t ^ (x + y : ℝ) → 0 ≤ R → R ≤ k * t ^ ρ →
        tileCost cP a b n N A R ≤ G * (n * t ^ (2 * x + y - δ)) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ 3 * x + y := by linarith
  refine ⟨k ^ max cP 2 + 4 * k ^ (2 : ℝ) + 2 * k * k ^ a + 2 * k * k ^ b + 3 * k, by positivity, ?_⟩
  intro n t N A R ht htn hN hNk hA0 hAk hR0 hRk
  have ht0 : (0 : ℝ) < t := by linarith
  have mono {p q : ℝ} (h : p ≤ q) : t ^ p ≤ t ^ q := Real.rpow_le_rpow_of_exponent_le ht h
  have hn : 1 ≤ n := (Real.one_le_rpow ht (Nat.cast_nonneg H)).trans htn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set W := t ^ (2 * x + y - δ)
  have hW : 1 ≤ W := Real.one_le_rpow ht (by linarith)
  have hnW : n ≤ n * W := le_mul_of_one_le_right hn0 hW
  -- powers of the length
  have pw {q : ℝ} (hq : 0 ≤ q) : N ^ q ≤ k ^ q * t ^ (q * (3 * x + y)) := by
    refine (Real.rpow_le_rpow (by linarith) hNk hq).trans (le_of_eq ?_)
    rw [Real.mul_rpow hk0.le (by positivity), ← Real.rpow_mul ht0.le, mul_comm q]
  have pn {q : ℝ} (hq : 0 ≤ q) (h : q ≤ max cP 2) : N ^ q ≤ k ^ q * n := by
    refine (pw hq).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (mono ((mul_le_mul_of_nonneg_right h he).trans hH)).trans htn
  have hNn : N ≤ k * n := by
    have := pn (q := 1) zero_le_one ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
    simpa only [Real.rpow_one] using this
  have s1 : N ^ cP ≤ k ^ max cP 2 * (n * W) := by
    refine (Real.rpow_le_rpow_of_exponent_le hN (le_max_left cP 2)).trans ?_
    refine (pn ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)) le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left hnW (by positivity)
  have s2 : (N + 1) ^ 2 ≤ 4 * k ^ (2 : ℝ) * (n * W) := by
    have h := pn (q := 2) (by norm_num) (le_max_right _ _)
    have h' : N ^ (2 : ℝ) = N ^ 2 := by norm_cast
    rw [h'] at h
    have h2 := mul_le_mul_of_nonneg_left hnW (show (0 : ℝ) ≤ 4 * k ^ (2 : ℝ) by positivity)
    have h3 : (N + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    linarith
  have big {S σ : ℝ} (hσ : 0 ≤ σ) (hS : S ≤ k * t ^ σ) : N + n * S ≤ 2 * k * (n * t ^ σ) := by
    have h := mul_le_mul_of_nonneg_left hS hn0
    have h2 := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hn0 (Real.one_le_rpow ht hσ)) hk0.le
    nlinarith
  have s3 : (N + n * A) * N ^ a ≤ 2 * k * k ^ a * (n * W) := by
    calc (N + n * A) * N ^ a
        ≤ (2 * k * (n * t ^ (x + y : ℝ))) * (k ^ a * t ^ (a * (3 * x + y))) :=
          mul_le_mul (big (by linarith) hAk) (pw ha) (by positivity) (by positivity)
      _ = 2 * k * k ^ a * (n * t ^ ((x + y : ℝ) + a * (3 * x + y))) := by
          rw [Real.rpow_add ht0 (x + y : ℝ) (a * (3 * x + y))]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mono (by linarith)) hn0) (by positivity)
  have s4 : (N + n * R) * N ^ b ≤ 2 * k * k ^ b * (n * W) := by
    calc (N + n * R) * N ^ b
        ≤ (2 * k * (n * t ^ ρ)) * (k ^ b * t ^ (b * (3 * x + y))) :=
          mul_le_mul (big hρ hRk) (pw hb) (by positivity) (by positivity)
      _ = 2 * k * k ^ b * (n * t ^ (ρ + b * (3 * x + y))) := by
          rw [Real.rpow_add ht0 ρ (b * (3 * x + y))]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mono (by linarith)) hn0) (by positivity)
  have s5 : n * (A + R + 1) ≤ 3 * k * (n * W) := by
    have hx0 : (x + y : ℝ) ≤ 2 * x + y - δ := by
      have := mul_nonneg ha he
      linarith
    have q1 : A ≤ k * W := hAk.trans (mul_le_mul_of_nonneg_left (mono hx0) hk0.le)
    have q2 : R ≤ k * W := hRk.trans (mul_le_mul_of_nonneg_left (mono (hρ'.trans hx0)) hk0.le)
    have q3 : 1 ≤ k * W := one_le_mul_of_one_le_of_one_le hk hW
    calc n * (A + R + 1) ≤ n * (3 * k * W) := mul_le_mul_of_nonneg_left (by linarith) hn0
      _ = _ := by ring
  unfold tileCost
  linarith

/-- The number of tiles: `X·Y·c·(cb) ≤ 4n²`. -/
theorem tiles_le {n c d : ℕ} (hcn : c ≤ n) (hdn : d ≤ n) :
    (nBlk n c * nBlk n d) * (c * d) ≤ 4 * n ^ 2 := by
  have h {k : ℕ} (hkn : k ≤ n) : nBlk n k * k ≤ 2 * n := by
    have := Nat.div_mul_le_self (n + k - 1) k
    unfold nBlk; omega
  calc (nBlk n c * nBlk n d) * (c * d) = (nBlk n c * c) * (nBlk n d * d) := by ring
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (h hcn) (h hdn)
    _ = _ := by ring

theorem total_bound {x y n t : ℕ} {δ G K kb : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t)
    (htn : t ^ (x + y) ≤ n) (h1 : δ ≤ 1) (hkb : 0 ≤ kb)
    (hK : K ≤ G * (n * (t : ℝ) ^ (2 * x + y - δ))) :
    let X : ℝ := nBlk n (t ^ x)
    let Y : ℝ := nBlk n (t ^ x * t ^ y)
    X * Y * K + kb * ((n : ℝ) * n + X * Y + 1) +
        n * (kb * ((((t ^ x : ℕ) : ℝ) + 1) * (X * Y) + n + 1)) ≤
      (4 * |G| + 16 * kb) * ((n : ℝ) ^ 3 * (t : ℝ) ^ (-δ)) := by
  intro X Y
  have hc : 1 ≤ t ^ x := Nat.one_le_pow _ _ ht
  have hd : 1 ≤ t ^ x * t ^ y := Nat.mul_pos hc (Nat.one_le_pow _ _ ht)
  have hdn : t ^ x * t ^ y ≤ n := by rwa [← pow_add]
  have hcn : t ^ x ≤ n := (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ ht)).trans hdn
  have hn : 1 ≤ n := hc.trans hcn
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := ((t ^ x : ℕ) : ℝ) with hcdef
  set d : ℝ := ((t ^ x * t ^ y : ℕ) : ℝ) with hddef
  have hc1 : 1 ≤ c := Nat.one_le_cast.mpr hc
  have hXY0 : 0 ≤ X * Y := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htile : X * Y * (c * d) ≤ 4 * (n : ℝ) ^ 2 := by
    have := tiles_le hcn hdn
    simp only [X, Y, hcdef, hddef]
    exact_mod_cast this
  have ecd : c * d = (t : ℝ) ^ (2 * x + y : ℝ) := by
    rw [hcdef, hddef]
    have : (2 * x + y : ℝ) = ((x + (x + y) : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]; push_cast; ring
  -- `t^δ ≤ t ≤ d`, `t ≤ n`
  have hdt : (t : ℝ) ^ δ ≤ t := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ t by exact_mod_cast ht) h1
    rwa [Real.rpow_one] at this
  have htd' : t ≤ t ^ x * t ^ y :=
    (Nat.le_self_pow (by omega) t).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ ht))
  have htd : (t : ℝ) ≤ d := Nat.cast_le.mpr htd'
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htd'.trans hdn
  set τ := (t : ℝ) ^ (-δ)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht0 _
  have hττ : (t : ℝ) ^ δ * τ = 1 := by rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
  have hnτ : 1 ≤ n * τ := by
    rw [← hττ]; exact mul_le_mul_of_nonneg_right (hdt.trans htn') hτ0.le
  have hdτ : 1 ≤ d * τ := by
    rw [← hττ]; exact mul_le_mul_of_nonneg_right (hdt.trans htd) hτ0.le
  have g1 : X * Y * K ≤ 4 * |G| * ((n : ℝ) ^ 3 * τ) := by
    have e : (t : ℝ) ^ (2 * x + y - δ) = c * d * τ := by
      rw [ecd, ← Real.rpow_add ht0]; congr 1
    rw [e] at hK
    calc X * Y * K ≤ X * Y * (|G| * (n * (c * d * τ))) :=
          mul_le_mul_of_nonneg_left (hK.trans
            (mul_le_mul_of_nonneg_right (le_abs_self G) (by positivity))) hXY0
      _ = X * Y * (c * d) * (|G| * (n * τ)) := by ring
      _ ≤ 4 * (n : ℝ) ^ 2 * (|G| * (n * τ)) :=
          mul_le_mul_of_nonneg_right htile (by positivity)
      _ = _ := by ring
  have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * τ := by
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 2 * (n * τ) := mul_le_mul_of_nonneg_left hnτ (by positivity)
      _ = _ := by ring
  have hXY : X * Y ≤ 4 * (n : ℝ) ^ 2 := by
    refine le_trans (le_mul_of_one_le_right hXY0 ?_) htile
    exact one_le_mul_of_one_le_of_one_le hc1 (Nat.one_le_cast.mpr hd)
  have hcXY : c * (X * Y) ≤ 4 * (n : ℝ) ^ 2 * τ := by
    calc c * (X * Y) = c * (X * Y) * 1 := (mul_one _).symm
      _ ≤ c * (X * Y) * (d * τ) := mul_le_mul_of_nonneg_left hdτ (by positivity)
      _ = X * Y * (c * d) * τ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htile hτ0.le
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have g2 : (n : ℝ) * n + X * Y + 1 ≤ 6 * ((n : ℝ) ^ 3 * τ) := by nlinarith
  have g3 : n * ((c + 1) * (X * Y) + n + 1) ≤ 10 * ((n : ℝ) ^ 3 * τ) := by
    have h : (c + 1) * (X * Y) ≤ 8 * (n : ℝ) ^ 2 * τ := by
      have := mul_le_mul_of_nonneg_right hc1 hXY0
      nlinarith
    calc n * ((c + 1) * (X * Y) + n + 1) ≤ n * (8 * (n : ℝ) ^ 2 * τ + 2 * n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * ((n : ℝ) ^ 3 * τ) + 2 * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := by linarith
  have g2' := mul_le_mul_of_nonneg_left g2 hkb
  have g3' := mul_le_mul_of_nonneg_left g3 hkb
  have e : n * (kb * ((c + 1) * (X * Y) + n + 1)) = kb * (n * ((c + 1) * (X * Y) + n + 1)) := by
    ring
  rw [e]
  linarith

/-- Naturals `x, y` for `a < 1/5` and `2a + b < 1`. -/
theorem exists_params {a b : ℝ} (ha : 0 ≤ a) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ x y : ℕ, 1 ≤ x ∧ 2 * x ≤ y ∧ a * (3 * x + y) < x ∧ b * (3 * x + y) < x + y := by
  obtain ⟨ξ, h1, h2⟩ := exists_rat_btwn (show a < min (1 / 5) ((1 - b) / 2) from
    lt_min h5 (by linarith))
  have h3 := h2.trans_le (min_le_left _ _)
  have h4 := h2.trans_le (min_le_right _ _)
  have hξ : 0 < ξ := by exact_mod_cast ha.trans_lt h1
  have hnum := Rat.num_pos.mpr hξ
  have hden : (0 : ℝ) < ξ.den := by exact_mod_cast ξ.den_pos
  have e : (ξ : ℝ) * ξ.den = ξ.num.toNat := by
    have h := Rat.mul_den_eq_num ξ
    have h' : (ξ.num : ℚ) = (ξ.num.toNat : ℚ) := by
      have : ξ.num = (ξ.num.toNat : ℤ) := by omega
      exact_mod_cast this
    rw [h'] at h
    exact_mod_cast h
  have h5' : 5 * ξ.num.toNat < ξ.den := by
    have : (5 : ℝ) * ξ.num.toNat < ξ.den := by rw [← e]; nlinarith
    exact_mod_cast this
  refine ⟨ξ.num.toNat, ξ.den - 3 * ξ.num.toNat, by omega, by omega, ?_⟩
  have ey : ((ξ.den - 3 * ξ.num.toNat : ℕ) : ℝ) = ξ.den - 3 * ξ.num.toNat := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ey, ← e]
  constructor <;> nlinarith

end RangeLIS.Lower.Whole
