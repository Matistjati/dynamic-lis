import RangeLIS.PaperText.UniformCube
import RangeLIS.PaperText.MSizeBack

/-!
# The size of the stored numbers, for the programs that compute their parameters

`cubeT_stored_events` and `cubeTW_stored_all` bound all numbers that the programs of `thm:cube-amortised` and Theorem 1.1 of paper 1 store, for every outcome of the random bits. The states of the new programs are the same (`preA_eq`, `preU_eq`, `runA_eq`, `runU_eq`), so the bounds hold for them, with `Q = q lg n`. The parameters, which the new programs
store besides, are values of polynomials in `n`, `log n`, `log U` (`IsParams`).

| old | new |
|---|---|
| `cubeT_stored_events` | `cubeA_stored_uniform` |
| `cubeTW_stored_all` | `cube_stored_uniform` |
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps Cube.Uniform
open DynLIS.CubeOuter (lg)

/-- **`cubeT_stored_events` for `preA`, `runA`**: after every event of assignment `t + 1` all stored numbers are at most `(n + U + q lg n + 2)^16`, for every outcome of the bits. -/
theorem cubeA_stored_uniform (κ : Price) (q n U : ℕ) (hn : 2 ≤ n) :
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U; let Q := q * lg n
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ (w : GrowList.Bits) (t : ℕ),
      let pre := (preA κ q U (one_le_two.trans hn) w a).val
      (∀ T ∈ Whole.Sizes.cubeEvents c hS Q pre.2 adv t, Whole.Sizes.state ((n + U + Q + 2) ^ 16) c hS Q (pre.2.1, T)) ∧
        (Whole.Sizes.cubeEvents c hS Q pre.2 adv t).getLast? = some (runA pre adv (t + 1)).val.1 := by
  intro c hS Q A hA a ha h0 adv hadv w t pre
  have e : pre.2 = _ := (preA_eq κ q U (one_le_two.trans hn) w a).1
  refine ⟨?_, by rw [runA_eq]; exact Whole.Sizes.cubeEvents_last c hS Q pre.2 adv t⟩
  rw [e]
  exact cubeT_stored_events n U Q hn A hA a ha h0 adv hadv (coins q n U w) t

/-- **`cubeTW_stored_all` for `preU`, `runU`**: after preprocessing and after every event of `t` assignments all stored numbers, but for `unpaid`, are at most `(n + U + q lg n + 2t + 2)^16`, for every outcome of the bits. The states between the assignments are among these states. -/
theorem cube_stored_uniform (κ : Price) (q n U : ℕ) (hn : 2 ≤ n) :
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U; let Q := q * lg n
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ (w : GrowList.Bits) (t : ℕ),
      let pre := (preU κ q U (one_le_two.trans hn) w a).val
      (∀ T ∈ Whole.cubeStatesW c hS Q pre.2 adv t, Whole.Sizes.stateW ((n + U + Q + 2 * t + 2) ^ 16) ⊤ c hS Q (pre.2.1, T)) ∧
        ∀ i ≤ t, (runU pre adv i).val.1 ∈ Whole.cubeStatesW c hS Q pre.2 adv t := by
  intro c hS Q A hA a ha h0 adv hadv w t pre
  have e : pre.2 = _ := (preU_eq κ q U (one_le_two.trans hn) w a).1
  refine ⟨?_, fun i hi => by rw [runU_eq]; exact Whole.cubeStatesW_run c hS Q pre.2 adv hi⟩
  rw [e]
  exact cubeTW_stored_all n U Q hn A hA a ha h0 adv hadv (coins q n U w) t

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.cubeA_stored_uniform
#print axioms RangeLIS.PaperText.cube_stored_uniform
