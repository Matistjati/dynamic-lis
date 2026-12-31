module

public import RangeLIS.LowerWhole.ThresholdCount

/-!
# Size and cost of the threshold program

On the tiles used below, the extra height is at most `180 C B`. All intermediate
operations are legal. The program writes at most `2000 C B` times per vector.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

variable (b : Block)

theorem height_bound (e : b.A = b.C) (h : b.C * b.C ≤ b.B) :
    b.height ≤ 180 * b.C.toNat * b.B.toNat := by
  have hc := b.cp
  have hb := b.bp
  have hz : 1 ≤ b.bins := b.config.zp
  have p := b.bins_bound e h
  have c := Int.mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ b.C)
  have f := Int.mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ b.C)
  have g : (8 * b.C + 4) * (b.bins + b.A + 2) ≤ 156 * b.C * b.B := by
    have := mul_le_mul (show 8 * b.C + 4 ≤ 12 * b.C by omega)
      (show b.bins + b.A + 2 ≤ 13 * b.B by omega) (by omega) (by omega)
    linarith
  zify
  rw [b.height_eq, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  have he : b.target b.C = (b.A + 1) * 8 + (8 * b.C + 4) * (b.bins + b.A + 2)
      - 2 * b.C * b.A + b.A + 2 := by unfold target bins; ring
  rw [he, e]
  rw [e] at g
  linarith

theorem totalN_bound (e : b.A = b.C) (h : b.C * b.C ≤ b.B) :
    b.totalN ≤ 5000 * b.C.toNat ^ 3 * b.B.toNat := by
  have hp := parProg_good.size b e h
  change (b.at' zeros b.C b.w).length ≤ 2200 * b.C.toNat ^ 3 * b.B.toNat at hp
  have hh := b.height_bound e h
  have hc : 1 ≤ b.C.toNat := by have := b.cp; omega
  have hb : 1 ≤ b.B.toNat := by have := b.bp; omega
  have ha := Nat.mul_le_mul_right b.B.toNat (Nat.le_self_pow (by decide : 3 ≠ 0) b.C.toNat)
  have hx := Nat.mul_le_mul hc hb
  unfold totalN
  linarith

theorem initK_len : (thresholdProg.init b).length = b.totalN := b.stateK_len zeros

end Block

theorem thresholdProg_good : thresholdProg.Good Block.stateK where
  init _ := rfl
  ne b := List.length_pos_iff.mp (by rw [b.initK_len]; unfold Block.totalN; omega)
  small b := b.protected_small Block.zeros b.last b.lastLine
  len b v := (b.stateK_len v).trans b.initK_len.symm
  ops_small b v := by rw [b.initK_len]; exact (b.vector_pass v Block.zeros).legal
  final b v₀ v := (b.vector_pass v v₀).last
  bits b v₀ v := by
    rw [(b.vector_pass v v₀).reports, show thresholdProg.mod = id from rfl, List.map_id]
    exact b.rows_decode v
  size b e h := by rw [b.initK_len]; exact b.totalN_bound e h
  assigns b v e h := by
    have hv := (b.ops_count v).1
    have hp := parProg_good.assigns b v e h
    change _ ≤ 332 * b.C.toNat * b.B.toNat at hp
    change _ ≤ 2000 * b.C.toNat * b.B.toNat
    have := b.height_bound e h
    have := Nat.zero_le (b.C.toNat * b.B.toNat)
    linarith
  reports b v e h := by rw [(b.ops_count v).2]; exact parProg_good.reports b v e h

theorem thresholdProg_within {x y : ℕ} (hxy : 2 * x ≤ y) :
    thresholdProg.Within 5000 x y ((x + y : ℕ) : ℝ) where
  sz t _ := by
    rw [rpow_cast (p := 3 * x + y) (by push_cast; ring)]
    refine le_of_eq ?_
    simp only [thresholdProg]; push_cast; ring
  nA t _ := by
    rw [rpow_cast (p := x + y) (by push_cast; ring)]
    have : thresholdProg.nA (t ^ x) (t ^ y) = 2000 * t ^ (x + y) := by
      simp only [thresholdProg]; ring
    rw [this]; push_cast
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  nR t ht := ((parProg_within hxy).nR t ht).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end RangeLIS.Lower.Whole
