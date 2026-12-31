import RangeLIS.PaperText.UniformList
import RangeLIS.PaperText.YGrow

/-!
# `cor:growth` for Theorem 1.1 of paper 1, for one program that computes its parameters

`thm_cube_grow` speaks of `cubeFam U Q`, where the number `Q N` of random numbers is given for each `N`, and with it `S`, `M`, the bits, the limit for the walk and the budget. Here every build computes these numbers for its own `N` with counted steps (`startU`). The statement and the bounds are the same.

| text | Lean |
|---|---|
| the structures that are built | `famU` |
| `cor:growth`, whole array | `thm_cube_grow_uniform` |

`need N`, by which `buildS` moves on in the stream of random bits, is the value of `needT`, and `start` pays the steps of `needT`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText.Cube.Uniform

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps RangeLIS.Gap RangeLIS.PaperText.Uni
open RangeLIS.PaperText.XGap (Edit startG)
open RangeLIS.PaperText.Cube.GapList (IsAdvL)
open RangeLIS.PaperText.Cube.GrowList
open DynLIS.CubeOuter (lg)

/-- The number of random bits for `N` places. -/
def needT (κ : Price) (q U N : ℕ) : Steps ℕ := do
  let s ← slotT N
  let k ← numsT κ.k κ.e q (s + 1) (U + 1)
  return k.Q * k.b

theorem needT_spec (κ : Price) (q U N : ℕ) : (needT κ q U N).val = q * lg (slotN N + 1) * bits (Gap.par (slotN N) U).M ∧ (needT κ q U N).cost = (slotT N).cost + (numsT κ.k κ.e q (slotN N + 1) (U + 1)).cost := by
  have h := (numsT_spec κ q (U + 1) (Nat.succ_pos (slotN N))).1
  have e := (slotT_spec N).1
  refine ⟨?_, by simp only [needT, cost_bind, cost_pure, e, Nat.add_zero]⟩
  simp only [needT, val_bind, val_pure, e]
  rw [h.Q, h.b]

/-- **The structures of `thm_cube_list_uniform`**, for each `N`. `start` pays also for the computation of `need N`. -/
def famU (κ : Price) (q U : ℕ) : Fam where
  Mem N := MemL q U N
  St N := StL q U N
  need N := (needT κ q U N).val
  start N u xs := do
    let _ ← needT κ q U N
    startU κ q U N (stream u) xs
  step _ m := stepU m

theorem famU_need (κ : Price) (q U N : ℕ) : (famU κ q U).need N = q * lg (slotN N + 1) * bits (Gap.par (slotN N) U).M := (needT_spec κ q U N).1

theorem famU_cost (κ : Price) (q U N : ℕ) (u : Fin ((famU κ q U).need N) → Fin 2) (xs : List (Option ℤ)) : ((famU κ q U).start N u xs).cost ≤ 2 * (startU κ q U N (stream u) xs).cost := by
  have e : ((famU κ q U).start N u xs).cost = (needT κ q U N).cost + (startU κ q U N (stream u) xs).cost := rfl
  have h := (startU_eq κ q U N (stream u) xs).2.2
  have g := (needT_spec κ q U N).2
  omega

theorem famU_lay (κ : Price) (q U N : ℕ) (u : Fin ((famU κ q U).need N) → Fin 2) (xs : List (Option ℤ)) : ((famU κ q U).start N u xs).val.2.1 = (startG N xs).val := by
  change (startU κ q U N (stream u) xs).val.2.1 = _
  have y : (startU κ q U N (stream u) xs).val.2 = (startAt κ q U N (slotN N) (stream u) xs).val.2 := congrArg Prod.snd (startU_at κ q U N (stream u) xs).1
  rw [y]
  simp only [startAt, GapList.layS, val_bind, val_pure]

end RangeLIS.PaperText.Cube.Uniform

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform Cube.GrowList
open RangeLIS.PaperText.XGap (Edit)

/-- **`cor:growth` for Theorem 1.1 of paper 1, for one program that computes its parameters**: lists without a greatest length. The statement is that of `thm_cube_grow` (what it says and what is trusted is written there), for the structures `famU κ q U`. **The program gets** `n`, `U`, the list, the random bits, and three natural numbers: `κ = (k, e)`,
which depend on nothing, and `q`, which depends on `B₀` only. For each build it computes the parameters for the length of the list at this moment. -/
theorem thm_cube_grow_uniform : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ U : ℕ, let F := famU κ q U
    (∀ N, 2 ≤ N → 4 * (F.need N : ℝ) ≤ K * Real.log N ^ 2) ∧
    ∀ n, 2 ≤ n → ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 → ∀ m : ℕ, (t + 1) * (K * Real.log (n + t) ^ 2) ≤ m →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := buildS F n (stream ω) xs
        let reports := (runG F U n pre.val adv t).val.2
        let bound := fun i => opB K C U n (freeAt xs adv reports i).length
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (freeAt xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (ged F U n pre.val adv i) → (gct F U n pre.val adv i : ℝ) ≤ bound i) ∧
        ∀ t' ≤ t, ∑ i ∈ movesG F U n pre.val adv t', (gct F U n pre.val adv i : ℝ) ≤ ∑ i ∈ movesG F U n pre.val adv t', bound i := by
  obtain ⟨κ, C, h⟩ := thm_cube_list_uniform
  refine ⟨κ, C, fun B0 hB => ?_⟩
  obtain ⟨q, K₀, hK₀, h⟩ := h (2 * B0) (by linarith)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * K₀ := ⟨_, rfl⟩
  have hK : 0 ≤ K₁ := by linarith
  have hK2 : K₀ ≤ K₁ := by linarith
  have g1 : (1 : ℝ) ≤ 4 ^ C := one_le_pow₀ (by norm_num)
  have g2 : 10 * K₁ + 247 ≤ growK K₁ C := le_mul_of_one_le_right (by linarith) g1
  refine ⟨q, growK K₁ C, fun U => ?_⟩
  intro F
  have need : ∀ N, 2 ≤ N → (F.need N : ℝ) ≤ K₁ * Real.log N ^ 2 := fun N hN => by
    rw [show F.need N = _ from famU_need κ q U N]
    exact (h N U hN).1.trans (mul_le_mul_of_nonneg_right hK2 (sq_nonneg _))
  refine ⟨fun N hN => (mul_le_mul_of_nonneg_left (need N hN) zero_le_four).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))), fun n hn xs hx hU adv hadv t ht m hm => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L := laws (F := F) (U := U) (n := n) (J₁ := fun _ _ _ => True) (J₂ := fun _ _ _ _ => True) (K₀ := K₁) (δ := ((2 * n : ℕ) : ℝ) ^ (-(2 * B0))) (C := C) (T := t) hn hK
    (fun N u xs _ => famU_lay κ q U N u xs) (fun N hN xs hx hU adv hadv t' ht' => ?_) need
  · have z := grow_good L (Real.rpow_nonneg (Nat.cast_nonneg _) _) t le_rfl xs hU (by rw [max_eq_left hx]) adv hadv m ?_
    · -- all `t + 1` builds together
      have b : ((t : ℝ) + 1) * ((2 * n : ℕ) : ℝ) ^ (-(2 * B0)) ≤ (n : ℝ) ^ (-B0) := builds_prob hn hB ht
      refine (by linarith : (1 : ℝ) - (n : ℝ) ^ (-B0) ≤ _).trans (z.trans (Pr_mono fun ω hω => ?_))
      obtain ⟨o1, o2, o3, -⟩ := good_out hω
      have o4 := hω.start
      rw [max_eq_left hx] at o4
      exact ⟨o1, o4.trans (start_bound hK hn C U), o2, o3⟩
    · have b0 : 0 ≤ 4 * K₁ * Real.log (n + t) ^ 2 := by positivity
      have b1 := Nat.floor_le b0
      have : (((t + 1) * ⌊4 * K₁ * Real.log (n + t) ^ 2⌋₊ : ℕ) : ℝ) ≤ m := by
        push_cast
        refine le_trans ?_ hm
        refine mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (by positivity)
      exact_mod_cast this
  · -- the structure for `N` places
    have hN2 : 2 ≤ N := by omega
    have r1 : ((2 * n : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    have r2 : (n : ℝ) ≤ N := by push_cast at r1; linarith
    have t2 : (t' : ℝ) ≤ (N : ℝ) ^ (2 * B0) := by
      calc (t' : ℝ) ≤ t := by exact_mod_cast ht'
        _ ≤ (n : ℝ) ^ B0 := ht
        _ ≤ (N : ℝ) ^ B0 := Real.rpow_le_rpow (by linarith) r2 (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (n1.trans r2) (by linarith)
    have pr : 1 - ((2 * n : ℕ) : ℝ) ^ (-(2 * B0)) ≤ 1 - (N : ℝ) ^ (-(2 * B0)) := sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by push_cast; linarith) r1 (by linarith)) 1
    have x0 : 0 ≤ Real.log ((N : ℝ) + U) ^ C := pow_nonneg (by have := Real.log_natCast_nonneg (N + U); rwa [Nat.cast_add] at this) _
    have up : K₀ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C ≤ K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C := by gcongr
    refine pr.trans (((h N U hN2).2 (F.need N) (famU_need κ q U N).ge xs hx hU adv hadv t' t2).trans (Pr_mono fun u hu => ⟨hu.1, ?_, fun i hi hs => (hu.2.2.1 i hi hs).trans up, fun k hk => (hu.2.2.2 k hk).trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)), fun _ _ => trivial, fun _ _ => trivial⟩))
    have c : ((F.start N u xs).cost : ℝ) ≤ 2 * ((startU κ q U N (stream u) xs).cost : ℝ) := by exact_mod_cast famU_cost κ q U N u xs
    exact (c.trans (mul_le_mul_of_nonneg_left hu.2.1 zero_le_two)).trans_eq (by rw [hK₁]; ring)

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_cube_grow_uniform
