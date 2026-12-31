module

public import RangeLIS.SqrtAlgWin
public import RangeLIS.Corridor.FrozenDefs

/-!
# Corridors, static structures: the kernel of a word

`kerAt_val`: `kerAt (kerBuild w) x z` is `T w x z`, for every word (also with equal heights) and all `x`, `z`.
`kerBuild_cost`: at most `cF (m + 1) lg(m)²` steps for `m` letters. `kerAt_cost`: at most `cF lg m` steps.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg

/-- The constant in the bounds for the static structures. -/
def cF : ℕ := 300

theorem lg_ge_two (n : ℕ) : 2 ≤ lg n := by
  have : Nat.log 2 2 ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have h : Nat.log 2 2 = 1 := by decide
  unfold lg; omega

theorem log_lt_lg {m n : ℕ} (h : m ≤ n + 2) : Nat.log 2 m + 1 ≤ lg n := by
  have : Nat.log 2 m ≤ Nat.log 2 (n + 2) := Nat.log_mono_right h
  unfold lg; omega

theorem lt_pow_lg (n : ℕ) : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem lg_le_lg {m n : ℕ} (h : m ≤ n) : lg m ≤ lg n := log_lt_lg (by omega)

theorem kerBuild_eq (w : Word) :
    (kerBuild w).val = (mkWin (w.map fun h : ℕ => (some (h : ℤ) : Option ℤ)).toArray 0 w.length).val := rfl

theorem kerWin (w : Word) (x z : ℤ) :
    (winN (some (kerBuild w).val) x z).val = DynLIS.winZ (w.map fun h : ℕ => (h : ℤ)) x z ∧
      (winN (some (kerBuild w).val) x z).cost ≤ 12 * (Nat.log 2 w.length + 1) := by
  have h := winOK_mkWin (w.map fun h : ℕ => (some (h : ℤ) : Option ℤ)).toArray 0 w.length x z
  have e : DynLIS.vals (((w.map fun h : ℕ => (some (h : ℤ) : Option ℤ)).toArray.toList.drop 0).take w.length) =
      w.map fun h : ℕ => (h : ℤ) := by
    rw [List.drop_zero, List.take_of_length_le (by simp)]
    simp [DynLIS.vals, List.filterMap_map]
  rw [e] at h
  exact h

/-- `T` with an explicit cast of the heights (in `Spec.lean` the cast is elaborated as a monadic lift of the list). -/
theorem T_unfold (w : Word) (x z : ℕ) :
    T w x z = (lis ((w.filter fun h => decide (x < h ∧ h ≤ z)).map fun h : ℕ => (h : ℤ)) : ℤ) := rfl

/-- **Correctness**: for every word and all `x`, `z`, heights of the word or not. -/
theorem kerAt_val (w : Word) (x z : ℕ) : (kerAt (kerBuild w).val x z).val = T w x z := by
  change (winN (some (kerBuild w).val) x z).val = _
  rw [(kerWin w x z).1]
  have e : (w.map fun h : ℕ => (h : ℤ)).filter (fun h => decide ((x : ℤ) < h ∧ h ≤ (z : ℤ))) =
      (w.filter fun h => decide (x < h ∧ h ≤ z)).map fun h : ℕ => (h : ℤ) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun h _ => by simp
  rw [T_unfold]
  exact congrArg (fun l => ((lis l : ℕ) : ℤ)) e

theorem kerAt_cost' (w : Word) (x z : ℕ) : (kerAt (kerBuild w).val x z).cost ≤ 13 * lg w.length := by
  have h := (kerWin w x z).2
  have h1 := log_lt_lg (m := w.length) (n := w.length) (by omega)
  have h2 := lg_ge_two w.length
  simp only [kerAt, cost_bind, cost_tick]
  omega

theorem kerBuild_cost' (w : Word) : (kerBuild w).cost ≤ 125 * ((w.length + 1) * lg w.length ^ 2) := by
  have h := mkWin_cost (w.map fun h : ℕ => (some (h : ℤ) : Option ℤ)).toArray 0 (le_refl w.length)
  have h1 := log_lt_lg (m := w.length) (n := w.length) (by omega)
  have h2 : (w.length + 1) * (Nat.log 2 w.length + 1) ^ 2 ≤ (w.length + 1) * lg w.length ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
  have h3 : (w.length + 1) * 1 ≤ (w.length + 1) * lg w.length ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by have := lg_ge_two w.length; omega))
  rw [mul_assoc] at h
  simp only [kerBuild, cost_bind, cost_tick, cost_lenL, val_lenL, cost_mapL, val_mapL, cost_toArrayL, val_toArrayL,
    List.length_map]
  omega

/-- **Build**: at most `cF (m + 1) lg(m)²` steps. -/
theorem kerBuild_cost (w : Word) : (kerBuild w).cost ≤ cF * (w.length + 1) * lg w.length ^ 2 := by
  have h := kerBuild_cost' w
  rw [mul_assoc]; unfold cF; omega

/-- **Ask**: at most `cF lg m` steps, worst case. -/
theorem kerAt_cost (w : Word) (x z : ℕ) : (kerAt (kerBuild w).val x z).cost ≤ cF * lg w.length := by
  have h := kerAt_cost' w x z
  unfold cF; omega

end RangeLIS.Corridor
