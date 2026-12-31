module

public import RangeLIS.LowerWhole.Band.Square

/-!
# Whole-array lower bound, combinatorial core 25: sizes for `A = C`, `B ≥ C²`

`length_bound`: a tile has at most `2200·C³·B` entries. `writes_bound`: at most `332·C·B`
assignments for each vector.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open Request
namespace Block
variable (b : Block) (vs : List Vector)

theorem bins_bound (eq : b.A = b.C) (h : b.C * b.C ≤ b.B) : b.bins ≤ 10*b.B := by
  have hc := b.cp
  have c := Int.mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ b.C)
  unfold bins w
  rw [eq]
  linarith

theorem length_bound (eq : b.A = b.C) (h : b.C * b.C ≤ b.B) :
    ((b.state zeros).length : ℤ) ≤ 2200*b.C^3*b.B := by
  have hc := b.cp
  have hb := b.bp
  have zp : 1 ≤ b.bins := b.config.zp
  have p := b.bins_bound eq h
  have c := Int.mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ b.B)
  have c1 := Int.mul_le_mul_of_nonneg_left c (by omega : 0 ≤ b.C)
  have c2 := Int.mul_le_mul_of_nonneg_left c1 (by omega : 0 ≤ b.C)
  have e : b.config.endLen ≤ 120*b.C*b.B := by
    change b.bins*(8*b.C+4) ≤ _
    have := mul_le_mul p (show 8*b.C+4 ≤ 12*b.C by omega) (by omega) (by omega)
    linarith
  have f : b.config.fullBody ≤ 960*b.C^2*b.B := by
    change (2*b.C)*(b.bins*(3*(8*b.C+8))) ≤ _
    have g := mul_le_mul p (show 3*(8*b.C+8) ≤ 48*b.C by omega) (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ 2*b.C)
    linarith
  have m := Int.mul_le_mul_of_nonneg_left (add_le_add p f) (by omega : 0 ≤ b.C)
  have size := b.initial_size
  change _ ≤ 2*b.config.endLen+2+b.config.fullBody+
      b.A*(b.bins+b.config.fullBody) at size
  rw [eq] at size
  linarith

theorem writes_bound (eq : b.A = b.C) (h : b.C * b.C ≤ b.B) :
    writes (b.plans vs) ≤ 332*vs.length*b.C*b.B := by
  have hc := b.cp
  have hb := b.bp
  have w := b.total_writes vs
  rw [eq] at w
  apply w.trans
  have p := Int.mul_le_mul_of_nonneg_left (b.bins_bound eq h) (by omega : 0 ≤ b.C)
  have t := Int.mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ b.C)
  have z : (b.C+32*b.C)*b.bins+2*b.C ≤ 332*b.C*b.B := by linarith
  have := Int.mul_le_mul_of_nonneg_left z (by omega : 0 ≤ (vs.length:ℤ))
  linarith

end Block

end RangeLIS.Lower.Whole
