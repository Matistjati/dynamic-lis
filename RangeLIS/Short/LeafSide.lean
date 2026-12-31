import RangeLIS.Short.LeafLife
import RangeLIS.Curve.OOpenGood

/-!
# Units without calculations, part 2: helpers

`Side.Good.mono`: larger numbers.  **`idle_good`**: on a shape without entries the idle helper is right.  `L_twelve`: a power of the logarithm of `12 n` is a power of that of `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Exact calmScreen Entry)
open RangeLIS.Curve.Text (L pow_mono const_le six_le)

variable {s : Side} {S : Shape} {A B : Mat} {k ω κ φ ρ ω' κ' φ' ρ' : ℕ} {fin : Prop}

theorem Side.Good.mono (h : s.Good S A B k ω κ φ ρ fin) (h1 : ω ≤ ω') (h2 : κ ≤ κ') (h3 : φ ≤ φ') (h4 : ρ ≤ ρ') : s.Good S A B k ω' κ' φ' ρ' fin :=
  ⟨Curve.Entry.Reads.mono h.old h1, h.path, Curve.Little.good_mono h.diff (fun _ _ _ => rfl) h2 h3 h4, fun f => Curve.Entry.Reads.mono (h.new f) h1,
    fun f => Curve.Low.exact_congr (h.flat f) (fun _ _ _ => rfl) h1⟩

theorem idle_good (e : ∀ i z, ¬ S.Feas i z) (p : Curve.Low.Near S k A B) (h1 : 1 ≤ κ) : idleSide.Good S A B k ω κ φ ρ fin := by
  refine ⟨fun i z f => (e i z f).elim, p, ?_, fun _ i z f => (e i z f).elim, fun _ b hb => ?_⟩
  · exact Curve.Little.good_mono (Curve.zero_good (D := fun _ _ => 0) (fun _ _ => rfl) h1) (fun i z f => (e i z f).elim) le_rfl (Nat.zero_le _) (Nat.zero_le _)
  · exact (e _ _ (hb.2 b.r₁ b.c₁ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩)).elim

theorem L_twelve (n a : ℕ) : L (12 * n) ^ a ≤ L n ^ (2 * a) := by
  have six := six_le n
  have h : L (12 * n) ≤ L n + 4 := by
    unfold L
    refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
    have := Curve.Text.lt_L n
    unfold L at this
    rw [pow_add]; omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) a

theorem L_one (n a : ℕ) : 1 ≤ L n ^ a := Nat.one_le_pow _ _ (by have := six_le n; omega)

end RangeLIS.Short
