import RangeLIS.Short.ShortUniformMore

/-!
# Short proof, numbers that the program computes, part 6: the closed programs

**`the_curve_uniform`**, **`the_below_uniform`**, **`the_above_uniform`**: thm:main, thm:below, thm:above-third for the programs `theCurve N`, `theGiven N S`.  Both are ordinary definitions that Lean compiles; `N` are ten natural numbers that depend on `a`, `ε`, `B` (thm:main), `c`, `B` or `ε`, `B` alone.

`cap_small`: the numbers that are computed for `S² ≤ n` are at most `C' (n+2)^(k+6)`, so they have `O(log n)` bits.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.Curve.Above (aboveR aboveQ)

/-- **The program of thm:main**: one for all `n`.
The logarithm `L n = ⌈log₂ (64 (n + 2))⌉` and `bins n`, 256 times the sixth power of a logarithm, count as one step together with the step that uses them, wherever the program uses them, also in assignments and queries; `COST_MODEL.md`, "The programs for the whole curve", last point, allows this (a table made at the start would give them, but this program makes none). -/
def theCurve (N : UConsts) : Service (List Bool) := curveU theOuter N

/-- **The program of thm:below and thm:above-third**, `S` is an input. -/
def theGiven (N : UConsts) (S : ℕ) : Service (List Bool) := givenU theOuter N S

theorem the_curve_uniform : CurveUniform theOuter := curve_uniform the_below
theorem the_below_uniform : BelowUniform theOuter := below_uniform the_below
theorem the_above_uniform : AboveUniform theOuter := above_uniform the_below
theorem the_third_uniform : ThirdUniform theOuter := third_uniform the_curve_uniform
/-- **thm:main in elementary words**, for one program. -/
theorem the_plain_uniform : PlainUniform theOuter := plain_uniform the_curve_uniform
theorem the_cells_uniform : CellsUniform theOuter := cells_uniform the_curve_uniform
theorem the_lists_uniform : ListsUniform theOuter := lists_uniform the_below
theorem the_third_lists_uniform : ThirdListsUniform theOuter := third_lists_uniform the_lists_uniform
theorem the_above_lists_uniform : AboveListsUniform theOuter := above_lists_uniform the_above_uniform
theorem the_grow_uniform : GrowUniform theOuter := grow_uniform the_below

/-- **The numbers are small**: for a constant number of words. -/
theorem cap_small {N : UConsts} {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 1 ≤ N.r) (h : S ^ 2 ≤ n) :
    let c := (capsT N n S).val
    c.1 ≤ n ∧ c.2.E ≤ 2 * n ^ 2 ∧ c.2.U ≤ N.C * (n + 2) ^ (N.k + 1) ∧ c.2.V ≤ N.C * (n + 2) ^ (N.k + 1) ∧ c.2.Q ≤ N.C * (2 * (n + 2) ^ (N.k + 5)) := by
  have g := (rootT_spec (n := n) (r := N.r) (S := 1) hn hr le_rfl).1.2.1
  have q := (rootT_spec (n := n) (r := 2) (S := S) hn one_le_two hS).1.2.1
  rw [root_g hn hr] at g
  rw [root_Q hn hS] at q
  have Sn : S ≤ n := (Nat.le_self_pow two_ne_zero S).trans h
  have R : aboveR n S ≤ n := by
    rw [← div_R hS]
    have s1 : 0 < S * S := Nat.mul_pos hS hS
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul s1]
    have : n + S * S ≤ (n + 1) * (S * S) := by nlinarith
    show n + S * S - 1 < (n + 1) * (S * S)
    omega
  have l : lg n ≤ n + 2 := by
    have : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
    rw [lg_eq]; omega
  have u : lg n ^ N.k ≤ (n + 2) ^ N.k := Nat.pow_le_pow_left l _
  have e1 : (n + 2) ^ (N.k + 1) = (n + 2) * (n + 2) ^ N.k := pow_succ' _ _
  intro c
  have hc : c = (gOf (1 / N.r) n, belowCaps N.C N.k (gOf (1 / N.r) n) n S) := capsT_val hn hS hr
  rw [hc]
  refine ⟨g, ?_, Nat.mul_le_mul_left _ ?_, Nat.mul_le_mul_left _ ?_, Nat.mul_le_mul_left _ ?_⟩
  · show S * aboveR n S ≤ 2 * n ^ 2
    calc S * aboveR n S ≤ n * n := Nat.mul_le_mul Sn R
      _ ≤ _ := by rw [sq]; omega
  · rw [e1]; exact Nat.mul_le_mul (by omega) u
  · rw [e1]; exact Nat.mul_le_mul (by omega) u
  · have a : askN (gOf (1 / N.r) n) n S ≤ 2 * (n + 2) ^ 5 := by
      have h1 : gOf (1 / N.r) n ^ 4 * aboveR n S ≤ (n + 2) ^ 4 * (n + 2) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (by omega)
      have h2 : aboveQ n S ≤ (n + 2) ^ 5 := (by omega : aboveQ n S ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)
      have h3 : (n + 2) ^ 5 = (n + 2) ^ 4 * (n + 2) := pow_succ _ _
      unfold askN; omega
    calc askN (gOf (1 / N.r) n) n S * lg n ^ N.k ≤ 2 * (n + 2) ^ 5 * (n + 2) ^ N.k := Nat.mul_le_mul a u
      _ = _ := by rw [pow_add]; ring

end RangeLIS.Short
