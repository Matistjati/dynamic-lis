import RangeLIS.PaperText.SweepCube
import RangeLIS.PaperText.UniformList

/-!
# cor:single for Theorem 1.1 of paper 1, for one program that computes its parameters

| text | Lean |
|---|---|
| the number `N` of positions of the array, from `n` | `sizeT` |
| preprocessing; one assignment of the array structure | `startR`; `stepR` |
| cor:single for Theorem 1.1 of paper 1 | `thm_cube_single_uniform` |

`thm_cube_single` (`SweepCube.lean`) gets the number `Q` of random numbers and the parameters of the array of `sizeW n + 1` positions.  Here `startR` computes them with counted steps, as `startU` (`UniformList.lean`) does for `cor:indel`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText.Sweep

open Steps Gap

/-- **The number of positions**, `K^h P`, with counted steps. -/
def sizeT (n : ℕ) : Steps ℕ := do
  let p ← parS n
  szS p p.h

theorem sizeT_spec (n : ℕ) : (sizeT n).val = sizeW n ∧ (sizeT n).cost ≤ 3 * n + 9 := by
  obtain ⟨l, N, c⟩ := parS_spec n
  have hl : l ≤ RangeLIS.PivotAlg.lg n := N.small _ (Nat.lt_pow_succ_log_self (by norm_num) (n + 2))
  have := lg_le n
  have := N.hl
  refine ⟨by simp only [sizeT, val_bind, szS_val]; rfl, ?_⟩
  simp only [sizeT, cost_bind, szS_cost]
  omega

namespace Uniform

open RangeLIS.PaperText.Cube RangeLIS.PaperText.Cube.Uniform
open DynLIS.CubeOuter (lg)

-- Without this Lean unfolds the number of positions.
attribute [local irreducible] sizeW sizeT

variable {q U N : ℕ}

/-- The structure for the array of a list of at most `N` places. -/
abbrev StR (q U N : ℕ) : Type := StS q U (sizeW N)
/-- What stays: the number of positions, the parameters, and the random numbers. -/
abbrev MemR (q U N : ℕ) : Type := {s : ℕ // s = sizeW N} × MemS q U (sizeW N)

/-- Preprocessing with `s` positions: the layout, its array, and `preU`, which computes the parameters. -/
def layAt (κ : Price) (q U N s : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) : Steps (MemS q U s × SwSt × StS q U s) := do
  let g ← Whole.layR N xs
  let b ← Gap.frontS U s g.2
  let T ← preU κ q (U + 1) (Nat.succ_pos s) w b
  return ((T.1, T.2.1), g.1, T.2.2)

/-- **Preprocessing for a list** of at most `N` places: the number of positions, and `layAt`. -/
def startR (κ : Price) (q U N : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) : Steps (MemR q U N × SwSt × StR q U N) := do
  let s ← proved (p := (· = sizeW N)) (sizeT N) (sizeT_spec N).1
  let r ← (cast (by rw [show s.1 = sizeW N from s.2]) (layAt κ q U N s.1 w xs) : Steps (MemS q U (sizeW N) × SwSt × StR q U N))
  return ((s, r.1), r.2)

theorem startR_at (κ : Price) (q U N : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) :
    ((startR κ q U N w xs).val.1.2, (startR κ q U N w xs).val.2) = (layAt κ q U N (sizeW N) w xs).val ∧ (startR κ q U N w xs).cost = (sizeT N).cost + (layAt κ q U N (sizeW N) w xs).cost := by
  have key : ∀ (s : ℕ) (h : s = sizeW N) (e : _ = _), (cast e (layAt κ q U N s w xs) : Steps (MemS q U (sizeW N) × SwSt × StR q U N)) = layAt κ q U N (sizeW N) w xs := by
    intro s h e; subst h; rfl
  have k := key _ (sizeT_spec N).1 (by rw [(sizeT_spec N).1])
  exact ⟨congrArg Steps.val k, congrArg (fun s : Steps _ => (sizeT N).cost + (s.cost + 0)) k⟩

/-- **One assignment to the array**; it reads the stored number of positions. -/
def stepR (m : MemR q U N) (a : ℕ × ℤ) : StR q U N → Steps (StR q U N × ℕ) :=
  cast (by rw [show m.1.1 = sizeW N from m.1.2]) (stepAt (s := m.1.1) (cast (by rw [show m.1.1 = sizeW N from m.1.2]) m.2 : MemS q U m.1.1) a)

theorem stepR_eq (m : MemR q U N) : stepR m = Whole.cubeAssignW partsT (Gap.par (sizeW N) U) (Gap.par_one (sizeW N) U) (q * lg (sizeW N + 1)) m.2.2 := by
  obtain ⟨⟨_, rfl⟩, m⟩ := m
  exact funext fun a => assignU_eq m.1 m.2 a

/-- It is the preprocessing of `thm_cube_single`, after the parameters are computed. -/
theorem startR_eq (κ : Price) (q U N : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) :
    let old := Whole.preR N partsT U (q * lg (sizeW N + 1)) (coins q (sizeW N + 1) (U + 1) w) xs
    (startR κ q U N w xs).val.1.2.2 = old.val.1 ∧ (startR κ q U N w xs).val.2 = old.val.2 ∧ (startR κ q U N w xs).cost = (sizeT N).cost + (numsT κ.k κ.e q (sizeW N + 1) (U + 1)).cost + old.cost := by
  obtain ⟨z1, z2⟩ := startR_at κ q U N w xs
  have y1 : (startR κ q U N w xs).val.1.2 = (layAt κ q U N (sizeW N) w xs).val.1 := congrArg Prod.fst z1
  have y2 : (startR κ q U N w xs).val.2 = (layAt κ q U N (sizeW N) w xs).val.2 := congrArg Prod.snd z1
  rw [y1, y2, z2]
  obtain ⟨e1, e2⟩ := preU_eq κ q (U + 1) (Nat.succ_pos (sizeW N)) w (Gap.frontS U (sizeW N) (Whole.layR N xs).val.2).val
  intro old
  have o1 : old.val = ((Whole.cubePreW partsT (Gap.par (sizeW N) U) (Gap.par_one (sizeW N) U) (q * lg (sizeW N + 1)) (coins q (sizeW N + 1) (U + 1) w) (Gap.frontS U (sizeW N) (Whole.layR N xs).val.2).val).val.1, (Whole.layR N xs).val.1,
      (Whole.cubePreW partsT (Gap.par (sizeW N) U) (Gap.par_one (sizeW N) U) (q * lg (sizeW N + 1)) (coins q (sizeW N + 1) (U + 1) w) (Gap.frontS U (sizeW N) (Whole.layR N xs).val.2).val).val.2) := by
    simp only [old, Whole.preR, Gap.preW, val_bind, val_pure]
  have o2 : old.cost = (Whole.layR N xs).cost + ((Gap.frontS U (sizeW N) (Whole.layR N xs).val.2).cost +
      (Whole.cubePreW partsT (Gap.par (sizeW N) U) (Gap.par_one (sizeW N) U) (q * lg (sizeW N + 1)) (coins q (sizeW N + 1) (U + 1) w) (Gap.frontS U (sizeW N) (Whole.layR N xs).val.2).val).cost) := by
    simp only [old, Whole.preR, Gap.preW, cost_bind, val_bind, cost_pure, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [o1]; exact congrArg Prod.fst e1
  · rw [o1]; exact congrArg (fun T : Whole.CubeStateW partsT (Gap.par (sizeW N) U) (Gap.par_one (sizeW N) U) (q * lg (sizeW N + 1)) => ((Whole.layR N xs).val.1, T.2)) e1
  · rw [o2, Nat.add_assoc]
    refine congrArg ((sizeT N).cost + ·) ?_
    have r : ∀ x y z w : ℕ, x + (y + (w + z + 0)) = w + (x + (y + z)) := by omega
    simp only [layAt, cost_bind, cost_pure]
    exact (congrArg (fun c => (Whole.layR N xs).cost + ((Gap.frontS U (sizeW N) (Whole.layR N xs).val.2).cost + (c + 0))) e2).trans (r _ _ _ _)

/-- The parameters cost less than the rest. -/
theorem numsR_le (κ : Price) (q U : ℕ) (hN : 2 ≤ N) (C : ℕ) :
    (((sizeT N).cost + (numsT κ.k κ.e q (sizeW N + 1) (U + 1)).cost : ℕ) : ℝ) ≤ (32 * (300 + 2 * κ.e) + 8) * 2 ^ (C + 7) * N * Real.log (N + U) ^ (C + 7) := by
  have hs := le_sizeW N
  obtain ⟨b1, -⟩ := nums_log κ q (U + 1) (n := sizeW N + 1) (by omega)
  obtain ⟨l0, l1⟩ := Whole.log_size hN U
  have L1 := Whole.log_half hN U
  have p1 := Whole.up_log L1 (Nat.zero_le (C + 7))
  have p2 := Whole.up_log L1 (show 1 ≤ C + 7 by omega)
  have e0 : (0 : ℝ) ≤ κ.e := Nat.cast_nonneg _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have l2 : Real.log (((sizeW N + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ≤ 32 * Real.log (N + U) := by
    have s3 : (3 : ℝ) ≤ sizeW N := by exact_mod_cast (by omega : 3 ≤ sizeW N)
    have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have : Real.log (((sizeW N + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ≤ Real.log (((sizeW N : ℝ) + U) ^ 2) := by
      refine Real.log_le_log (by positivity) ?_
      push_cast; nlinarith
    rw [Real.log_pow] at this
    push_cast at this ⊢; linarith
  have c1 : ((sizeT N).cost : ℝ) ≤ 8 * N := by exact_mod_cast (by have := (sizeT_spec N).2; omega : (sizeT N).cost ≤ 8 * N)
  rw [pow_zero, Nat.sub_zero] at p1
  rw [pow_one, show C + 7 - 1 = C + 6 by omega] at p2
  set L := Real.log ((N : ℝ) + U)
  have L0 : 0 ≤ L := by linarith
  have p3 : L ≤ 2 ^ (C + 7) * L ^ (C + 7) := p2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  set X := (2 : ℝ) ^ (C + 7) * L ^ (C + 7) with hX
  have X0 : 0 ≤ X := by positivity
  rw [Nat.cast_add]
  calc _ ≤ 8 * (N : ℝ) * X + (300 + 2 * (κ.e : ℝ)) * (32 * X) * N := by
        refine add_le_add (c1.trans (le_mul_of_one_le_right (by positivity) p1)) ((b1.trans ?_).trans (le_mul_of_one_le_right (by positivity) n1))
        exact mul_le_mul_of_nonneg_left (l2.trans (by linarith)) (by linarith)
    _ = _ := by rw [hX]; ring

/-- `thm_cube_single` for `Q = q·lg(sizeW n + 1)`: the same proof, from `Whole.cube_at`. -/
theorem single_at : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → let Q := q * lg (sizeW n + 1); ((Q * bits (Gap.par (sizeW n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par (sizeW n) U).M Q =>
        let pre := Whole.preR n partsT U Q ω xs
        let assign := Whole.cubeAssignW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q pre.val.1
        let reports := (Whole.runR U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ (C + 7) ∧
        ∀ i < t, (Whole.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 7) := by
  obtain ⟨C, -, h⟩ := RangeLIS.PaperText.Cube.Whole.cube_at partsT
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨q, K, h⟩ := h (B0 + 1) (by linarith)
  have hK := Gap.constE_ge K C
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := abs_nonneg K; linarith
  refine ⟨q, Whole.constT (5 * Gap.constE K C) C, by unfold Whole.constT; positivity, fun n U hn => ?_⟩
  have hN : 2 ≤ sizeW n := by have := le_sizeW n; omega
  obtain ⟨q1, q2, h⟩ := h (sizeW n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hN C q1 q2
  obtain ⟨m1, m2, -⟩ := Gap.five_le hN U K C
  obtain ⟨q1, -⟩ := Whole.grow_bits hn C hK0 (q1.trans m1) (q2.trans m2)
  refine ⟨q1, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Whole.horizon_list hn hB ht
  obtain ⟨g0, ga, -⟩ := Whole.layR_spec (n := n) U hx
  have hA := Whole.start_small (U := U) g0 hU
  have ok := Whole.advR_ok g0 hU hadv
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ga
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advB_ok ok) (t * sizeW n) t1).trans (Pr_mono fun ω hω => ?_))
  exact Whole.goodR hn hx hU hadv ⟨hω.1.2, hω.2.1, hω.2.2.1⟩

end Uniform
end RangeLIS.PaperText.Sweep

namespace RangeLIS.PaperText

open Finset RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform Sweep.Uniform
open DynLIS.CubeOuter (lg)

/-- **cor:single for Theorem 1.1 of paper 1, for one program that computes its parameters.** The statement is that of `thm_cube_single`: right reports, and **every single operation**, insertions and deletions included, in `K n^{1/3} log^C(n+U)` steps. The program `startR`, `stepR` gets `n`, `U`, the list, the random bits (any `m ≥ K log² n` of them),
and three natural numbers: `κ = (k, e)`, which depend on nothing, and `q`, which depends on `B₀` only. -/
theorem thm_cube_single_uniform : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → ((q * lg (Sweep.sizeW n + 1) * bits (Gap.par (Sweep.sizeW n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ m : ℕ, q * lg (Sweep.sizeW n + 1) * bits (Gap.par (Sweep.sizeW n) U).M ≤ m →
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := startR κ q U n (GrowList.stream ω) xs
        let assign := stepR pre.val.1
        let reports := (Sweep.Whole.runR U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ i < t, (Sweep.Whole.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by
  obtain ⟨C, h⟩ := single_at
  refine ⟨thePrice, C + 7, fun B0 hB => ?_⟩
  obtain ⟨q, K, hK, h⟩ := h B0 hB
  set K' : ℝ := (32 * (300 + 2 * thePrice.e) + 8) * 2 ^ (C + 7) with hK'
  have k0 : 0 ≤ K' := by positivity
  refine ⟨q, K + K', by linarith, fun n U hn => ?_⟩
  obtain ⟨q1, h⟩ := h n U hn
  refine ⟨q1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), fun m hm xs hx hU adv hadv t ht => ?_⟩
  refine (Pr_coins_row hm (h xs hx hU adv hadv t ht)).trans (Pr_mono fun ω hω => ?_)
  obtain ⟨w1, w2, w3⟩ := hω
  obtain ⟨e1, e2, e3⟩ := startR_eq thePrice q U n (GrowList.stream ω) xs
  have p := numsR_le thePrice q U hn C
  have L0 : 0 ≤ Real.log ((n : ℝ) + U) ^ (C + 7) := pow_nonneg (by have := Sweep.Whole.log_half hn U; linarith) _
  dsimp only at e1 e2 e3 w1 w2 w3 ⊢
  rw [stepR_eq, e1, e2]
  refine ⟨w1, ?_, fun i hi => (w3 i hi).trans (by gcongr; linarith)⟩
  rw [e3, Nat.cast_add]
  exact (add_le_add p w2).trans_eq (by ring)

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_cube_single_uniform
