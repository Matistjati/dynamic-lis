module

public import RangeLIS.LowerWhole.Asym

/-!
# Whole-array lower bound: total time

* `Shape x y H cP a b ρ δ`: the conditions on the exponents.
* `tiled_total`: if every tile costs at most `F·tileCost`, everything together costs at most
  `G·F·n^(3 − δ/H)`, `G` independent of `n`, the input and the algorithm for a tile. Used with a
  constant `F` (deterministic) and with `F` a small power of `n` (copies, randomised).
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Final

/-- The conditions on the exponents (`Asym.lean`). -/
structure Shape (x y H : ℕ) (cP a b ρ δ : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hρ : 0 ≤ ρ
  hρ' : ρ ≤ x + y
  h0 : 0 < δ
  h1 : δ ≤ 1
  hx : 1 ≤ x
  hy : 2 * x ≤ y
  hA : δ ≤ x - a * (3 * x + y)
  hR : δ ≤ 2 * x + y - ρ - b * (3 * x + y)
  hH : max cP 2 * (3 * x + y) ≤ H

theorem Shape.H_ge {x y H : ℕ} {cP a b ρ δ : ℝ} (s : Shape x y H cP a b ρ δ) :
    1 ≤ H ∧ x + y ≤ H := by
  have h := s.hH
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast s.hx
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_right (le_max_right cP 2) (show (0 : ℝ) ≤ 3 * x + y by linarith)
  have h3 : ((x + y : ℕ) : ℝ) ≤ H := by push_cast; linarith
  have h4 : x + y ≤ H := by exact_mod_cast h3
  have := s.hx
  omega

theorem Shape.exps {x y H : ℕ} {cP a b ρ δ : ℝ} (s : Shape x y H cP a b ρ δ) : TileExps x y H :=
  ⟨s.hx, s.hy, s.H_ge.2⟩

/-- There are `x, y` with `Shape`, for reports in `t^ρ`, `ρ = x`, and every large `H`. -/
theorem exists_shape {cP a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5)
    (hab : 2 * a + b < 1) : ∃ x y H : ℕ, ∃ δ : ℝ, Shape x y H cP a b x δ := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ := exists_params ha h5 hab
  obtain ⟨H, hH⟩ := exists_nat_ge (max cP 2 * (3 * x + y : ℝ))
  refine ⟨x, y, H, min 1 (min (x - a * (3 * x + y)) (x + y - b * (3 * x + y))), ha, hb,
    Nat.cast_nonneg _, ?_, ?_, min_le_left _ _, hx, hy,
    (min_le_right _ _).trans (min_le_left _ _), ?_, hH⟩
  · have : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    linarith
  · exact lt_min one_pos (lt_min (by linarith) (by linarith))
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)

theorem tiled_total {x y H : ℕ} {cP a b ρ δ : ℝ} (s : Shape x y H cP a b ρ δ) (k : ℝ)
    (hk : 1 ≤ k) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ (kb : ℕ) (T : TileAlg) (n : ℕ) (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (F : ℝ), 1 ≤ n →
      vs.length = n → (kb : ℝ) ≤ F →
      (∀ i j, ∃ N A R : ℝ, 1 ≤ N ∧ N ≤ k * (root H n : ℝ) ^ (3 * x + y : ℝ) ∧
        0 ≤ A ∧ A ≤ k * (root H n : ℝ) ^ (x + y : ℝ) ∧ 0 ≤ R ∧ R ≤ k * (root H n : ℝ) ^ ρ ∧
        ((T.pre (tileBlock n (sizes x y H n) M i j)).2 : ℝ) +
          ((T.runFrom (T.pre (tileBlock n (sizes x y H n) M i j)).1
            (vs.map (fun v => tileVec n (sizes x y H n) v j))).2 : ℝ) ≤
          F * tileCost cP a b n N A R) →
      (((tiled kb (sizes x y H) T).pre n M).2 : ℝ) +
        (((tiled kb (sizes x y H) T).runFrom ((tiled kb (sizes x y H) T).pre n M).1 vs).2 : ℝ) ≤
        G * F * (n : ℝ) ^ (3 - δ / H) := by
  obtain ⟨G, hG, hT⟩ := tile_bound x y H cP a b ρ δ k s.ha s.hb hk s.hρ s.hρ' s.h1 s.hx s.hA
    s.hR s.hH
  refine ⟨(4 * G + 16) * 2 ^ δ, by positivity, ?_⟩
  intro kb T n M vs F hn hvs hkb htile
  obtain ⟨hH1, hHxy⟩ := s.H_ge
  have hF : 0 ≤ F := (Nat.cast_nonneg _).trans hkb
  have ht := root_pos H n
  have ht' : (1 : ℝ) ≤ root H n := Nat.one_le_cast.mpr ht
  have htn : (root H n : ℝ) ^ (H : ℝ) ≤ n := by
    rw [Real.rpow_natCast]; exact_mod_cast root_pow_le hH1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := tiled_cost kb (sizes x y H) T n M vs hvs
    (F * G * (n * (root H n : ℝ) ^ (2 * x + y - δ))) (by
      intro i j
      obtain ⟨N, A, R, h1, h2, h3, h4, h5, h6, h7⟩ := htile i j
      refine h7.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hT n _ N A R ht' htn h1 h2 h3 h4 h5 h6) hF)
  refine hc.trans ?_
  refine (total_bound (x := x) (y := y) s.hx ht
    ((Nat.pow_le_pow_right ht hHxy).trans (root_pow_le hH1 hn)) s.h1 (Nat.cast_nonneg kb)
    le_rfl).trans ?_
  rw [abs_of_nonneg (mul_nonneg hF hG)]
  have h1 : (n : ℝ) ^ 3 * (root H n : ℝ) ^ (-δ) ≤ 2 ^ δ * (n : ℝ) ^ (3 - δ / H) := by
    have := mul_le_mul_of_nonneg_left (root_rpow hH1 hn s.h0.le)
      (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    refine this.trans (le_of_eq ?_)
    rw [show (3 - δ / H : ℝ) = (3 : ℕ) + -(δ / H) by push_cast; ring, Real.rpow_add hn0,
      Real.rpow_natCast]
    ring
  have h2 : 4 * (F * G) + 16 * (kb : ℝ) ≤ (4 * G + 16) * F := by linarith
  calc (4 * (F * G) + 16 * (kb : ℝ)) * ((n : ℝ) ^ 3 * (root H n : ℝ) ^ (-δ))
      ≤ ((4 * G + 16) * F) * (2 ^ δ * (n : ℝ) ^ (3 - δ / H)) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = _ := by ring

end RangeLIS.Lower.Whole
