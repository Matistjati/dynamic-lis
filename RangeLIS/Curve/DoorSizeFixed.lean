import RangeLIS.Curve.DoorSizeRects
import RangeLIS.Curve.BKitDefs
import RangeLIS.CubeBlock.SizeSnap

/-!
# The size of the stored numbers: the solver of T3 and the transfer at the birth

**Paper:** `sec:formal`, "The size of the numbers".

| part of the state | predicate | from |
|---|---|---|
| `Lay.fix`, `SmallHigh.fin`: the first and the last pivot, the depth | `fixIn` | `fix_in` |
| the transfer in `Tri.birth`: slots, heights, and all numbers of the static scores | `transIn` | `trans_in` (`K4.build_nums` of the library) |

**Not covered**: the three functions of a solver, `Fixed.lo`, `hi`, `ask`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS

/-- The numbers of a solver of T3. -/
def fixIn (B : ℤ) : Fixed → Prop
  | ⟨p₀, p₁, d, _lo, _hi, _ask⟩ => |p₀| ≤ B ∧ |p₁| ≤ B ∧ (d : ℤ) ≤ B

/-- All numbers of a transfer. -/
def transIn (B : ℤ) : Transfer → Prop
  | ⟨snap, slots, keys⟩ => DynLIS.CubeBlock.Nums.snap B snap ∧ (∀ x ∈ slots.toList, |x| ≤ B) ∧ ∀ x ∈ keys.toList, |x| ≤ B

variable {B C : ℤ}

theorem fix_in (a b d e x₀ x₁ z₀ z₁ : ℤ) (Z ps : List Point) (h : (ps.length : ℤ) + 1 ≤ B) : fixIn B (fixedT a b d e x₀ x₁ z₀ z₁ Z ps).val := by
  have l : Nat.log 2 ps.length ≤ ps.length := Nat.log_le_self _ _
  simp only [fixedT, val_bind, val_pure, val_lenL, fixIn]
  refine ⟨by simp; omega, by rw [abs_le]; omega, by push_cast; omega⟩

/-- **The transfer of a list of points.** -/
theorem trans_in {Z : List Point} (hS : (Z.map Prod.fst).Pairwise (· < ·)) (hp : ∀ z ∈ Z, |z.1| ≤ C ∧ |z.2| ≤ C) (hl : (Z.length : ℤ) ≤ C) (hB : 20 * (C + 3) ^ 3 ≤ B) : transIn B (transferT Z).val := by
  obtain ⟨K, k1, k2, k3, k4, k5, -⟩ := transferT_eq Z
  have kl : K.length = Z.length := by rw [k1.length_eq, List.length_map]
  have r1 := (rankedT_spec (n := Z.length) (m := Z.length) k2 kl.le hS Z [] rfl).1
  obtain ⟨s1, -, s3, -⟩ := sourcesT_spec Z.length 0
  simp only [List.length_nil, Nat.cast_zero, add_zero] at r1
  have m0 : (0 : ℤ) ≤ Z.length := Nat.cast_nonneg _
  have C3 : (C + 3) ^ 3 = C ^ 3 + 9 * C ^ 2 + 27 * C + 27 := by ring
  have c3 : 0 ≤ C ^ 3 := by have : 0 ≤ C := m0.trans hl; positivity
  have c2 : (Z.length : ℤ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ m0 hl 2
  have CB : C ≤ B := by nlinarith
  have sn : DynLIS.CubeBlock.Nums.snap B (transferT Z).val.snap := by
    rw [k5, r1]
    refine DynLIS.CubeBlock.K4.build_nums (n := 4 * Z.length + 2) (C := 4 * Z.length + 2) (by push_cast; omega) (fun p h => ?_) (by nlinarith) ?_
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨i, hi, rfl⟩ := s3 p h
        exact ⟨by rw [abs_le]; dsimp only; omega, by rw [abs_le]; dsimp only; omega⟩
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
        have b1 := below_le (Z.map Prod.fst) c.1
        have b2 := below_le K c.2
        rw [List.length_map] at b1
        exact ⟨by simp only [carry]; rw [abs_le]; omega, by simp only [carry]; rw [abs_le]; omega⟩
    · rw [s1, List.length_map]; push_cast; nlinarith
  refine ⟨sn, fun x hx => ?_, fun x hx => ?_⟩
  · rw [k4] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (by simpa using hx : x ∈ Z.map Prod.fst)
    exact (hp z hz).1.trans CB
  · rw [k3] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (k1.mem_iff.1 (by simpa using hx : x ∈ K))
    exact (hp z hz).2.trans CB

end RangeLIS.Curve.Size
