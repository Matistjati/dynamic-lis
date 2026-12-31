import RangeLIS.PaperText.UniformCube
import RangeLIS.PaperText.UniformSpaceRun

/-!
# Lists, the whole array: the numbers are computed

`thm_cube_list` (Theorem 1.1 of paper 1 for lists of at most `N` places) gets the number `Q` of random numbers, and with it all parameters of the array of `slotN N + 1` positions. Here the program `startU` computes all of them with counted steps (`numsT`), for each `N`, from natural numbers which depend on `B` only. This is what
`cor:growth` needs, where structures for many `N` are built (`UniformGrowCube.lean`).

| text | Lean |
|---|---|
| preprocessing for a list, at most `N` places | `startU` |
| "a list of at most `n` places" | `thm_cube_list_uniform` |

The number `slotN N` of cells is an expression in the program: the product of the two numbers which `startG` computes with counted steps (`slotNums_spec`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText.Cube.Uniform

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps RangeLIS.Gap RangeLIS.PaperText.Uni
open RangeLIS.PaperText.XGap (Edit)
open RangeLIS.PaperText.Cube.GapList (IsAdvL)
open DynLIS.CubeOuter (lg)

/-- `thm_cube_list` for `Q = q·lg(slotN n + 1)`: the same proof, from `Whole.cube_at`. -/
theorem list_at : ∃ C : ℕ, 1 ≤ C ∧ ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → let Q := q * lg (slotN n + 1); ((Q * bits (Gap.par (slotN n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par (slotN n) U).M Q =>
        let pre := GapList.preW n partsT U Q ω xs
        let assign := Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.val.1
        let reports := (GapList.runS U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (GapList.ed U assign pre.val.2 adv i) → (GapList.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U assign pre.val.2 adv t', GapList.ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U assign pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  obtain ⟨C, -, h⟩ := Whole.cube_at partsT
  refine ⟨C + 2, by omega, fun B0 hB => ?_⟩
  obtain ⟨q, K, h⟩ := h (B0 + 1) (by linarith)
  have hK := Gap.constE_ge K C
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := abs_nonneg K; linarith
  refine ⟨q, GapList.constL (5 * Gap.constE K C) C, by unfold GapList.constL; positivity, fun n U hn => ?_⟩
  have hN : 2 ≤ slotN n := hn.trans (GapList.le_slotN n)
  obtain ⟨q1, q2, h⟩ := h (slotN n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hN C q1 q2
  obtain ⟨m1, m2, -⟩ := Gap.five_le hN U K C
  obtain ⟨q1, -⟩ := GapList.grow_bits hn C hK0 (q1.trans m1) (q2.trans m2)
  refine ⟨q1, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := GapList.horizon_list hn hB ht
  obtain ⟨g0, -, ga, -⟩ := GapList.layS_spec hn U hx
  have hA := GapList.start_small (U := U) g0 hU
  have ok := GapList.advL_ok g0 hU hadv
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ga
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advB_ok ok) (t * slotN n) t1).trans (Pr_mono fun ω hω => ?_))
  exact GapList.goodL hn hx hU hadv ⟨hω.1.2, hω.2.1, hω.2.2.1⟩

/-! ## The program -/

variable {q U N : ℕ}

/-- The structure for an array of `s` slots. -/
abbrev StS (q U s : ℕ) : Type := WSt (Gap.par s U) (q * lg (s + 1)) (Whole.cubeScores partsT (Gap.par s U) (Gap.par_one s U)) (Whole.cubeDict partsT (Gap.par s U))

/-- What preprocessing makes and what stays: the parameters, and the random numbers. -/
abbrev MemS (q U s : ℕ) : Type := {k : Params // IsParams q (s + 1) (U + 1) k} × Array ℕ

/-- The same for a list of at most `N` places. -/
abbrev StL (q U N : ℕ) : Type := StS q U (slotN N)
/-- What stays: the number of slots, the parameters, and the random numbers. -/
abbrev MemL (q U N : ℕ) : Type := {s : ℕ // s = slotN N} × MemS q U (slotN N)

/-- Preprocessing for a list, with `s` slots: the layout, its array, and `preU`, which computes the parameters. -/
def startAt (κ : Price) (q U N s : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) : Steps (MemS q U s × GapSt × StS q U s) := do
  let g ← GapList.layS N xs
  let b ← Gap.frontS U s g.2
  let T ← preU κ q (U + 1) (Nat.succ_pos s) w b
  return ((T.1, T.2.1), g.1, T.2.2)

/-- **Preprocessing for a list** of at most `N` places: the number of slots, and `startAt`. -/
def startU (κ : Price) (q U N : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) : Steps (MemL q U N × GapSt × StL q U N) := do
  let s ← proved (p := (· = slotN N)) (slotT N) (slotT_spec N).1
  let r ← (cast (by rw [show s.1 = slotN N from s.2]) (startAt κ q U N s.1 w xs) : Steps (MemS q U (slotN N) × GapSt × StL q U N))
  return ((s, r.1), r.2)

theorem startU_at (κ : Price) (q U N : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) :
    ((startU κ q U N w xs).val.1.2, (startU κ q U N w xs).val.2) = (startAt κ q U N (slotN N) w xs).val ∧ (startU κ q U N w xs).cost = (slotT N).cost + (startAt κ q U N (slotN N) w xs).cost := by
  have key : ∀ (s : ℕ) (h : s = slotN N) (e : _ = _), (cast e (startAt κ q U N s w xs) : Steps (MemS q U (slotN N) × GapSt × StL q U N)) = startAt κ q U N (slotN N) w xs := by
    intro s h e; subst h; rfl
  have k := key _ (slotT_spec N).1 (by rw [(slotT_spec N).1])
  exact ⟨congrArg Steps.val k, congrArg (fun s : Steps _ => (slotT N).cost + (s.cost + 0)) k⟩

/-- One assignment to a cell, with `s` slots. -/
def stepAt {s : ℕ} (m : MemS q U s) (a : ℕ × ℤ) : StS q U s → Steps (StS q U s × ℕ) := assignU m.1 m.2 a

/-- **One assignment to a cell**; it reads the stored number of slots. -/
def stepU (m : MemL q U N) (a : ℕ × ℤ) : StL q U N → Steps (StL q U N × ℕ) :=
  cast (by rw [show m.1.1 = slotN N from m.1.2]) (stepAt (s := m.1.1) (cast (by rw [show m.1.1 = slotN N from m.1.2]) m.2 : MemS q U m.1.1) a)

theorem stepU_eq (m : MemL q U N) : stepU m = Whole.cubeAssignW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (q * lg (slotN N + 1)) m.2.2 := by
  obtain ⟨⟨_, rfl⟩, m⟩ := m
  exact funext fun a => assignU_eq m.1 m.2 a

/-- It is the preprocessing of `thm_cube_list`, after the parameters are computed. -/
theorem startU_eq (κ : Price) (q U N : ℕ) (w : GrowList.Bits) (xs : List (Option ℤ)) :
    let old := GapList.preW N partsT U (q * lg (slotN N + 1)) (coins q (slotN N + 1) (U + 1) w) xs
    (startU κ q U N w xs).val.1.2.2 = old.val.1 ∧ (startU κ q U N w xs).val.2 = old.val.2 ∧ (startU κ q U N w xs).cost = (slotT N).cost + (numsT κ.k κ.e q (slotN N + 1) (U + 1)).cost + old.cost := by
  obtain ⟨z1, z2⟩ := startU_at κ q U N w xs
  have y1 : (startU κ q U N w xs).val.1.2 = (startAt κ q U N (slotN N) w xs).val.1 := congrArg Prod.fst z1
  have y2 : (startU κ q U N w xs).val.2 = (startAt κ q U N (slotN N) w xs).val.2 := congrArg Prod.snd z1
  rw [y1, y2, z2]
  obtain ⟨e1, e2⟩ := preU_eq κ q (U + 1) (Nat.succ_pos (slotN N)) w (Gap.frontS U (slotN N) (GapList.layS N xs).val.2).val
  intro old
  have o1 : old.val = ((Whole.cubePreW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (q * lg (slotN N + 1)) (coins q (slotN N + 1) (U + 1) w) (Gap.frontS U (slotN N) (GapList.layS N xs).val.2).val).val.1, (GapList.layS N xs).val.1,
      (Whole.cubePreW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (q * lg (slotN N + 1)) (coins q (slotN N + 1) (U + 1) w) (Gap.frontS U (slotN N) (GapList.layS N xs).val.2).val).val.2) := by
    simp only [old, GapList.preW, Gap.preW, val_bind, val_pure]
  have o2 : old.cost = (GapList.layS N xs).cost + ((Gap.frontS U (slotN N) (GapList.layS N xs).val.2).cost +
      (Whole.cubePreW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (q * lg (slotN N + 1)) (coins q (slotN N + 1) (U + 1) w) (Gap.frontS U (slotN N) (GapList.layS N xs).val.2).val).cost) := by
    simp only [old, GapList.preW, Gap.preW, cost_bind, val_bind, cost_pure, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [o1]; exact congrArg Prod.fst e1
  · rw [o1]; exact congrArg (fun T : Whole.CubeStateW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (q * lg (slotN N + 1)) => ((GapList.layS N xs).val.1, T.2)) e1
  · rw [o2, Nat.add_assoc]
    refine congrArg ((slotT N).cost + ·) ?_
    have r : ∀ x y z w : ℕ, x + (y + (w + z + 0)) = w + (x + (y + z)) := by omega
    simp only [startAt, cost_bind, cost_pure]
    exact (congrArg (fun c => (GapList.layS N xs).cost + ((Gap.frontS U (slotN N) (GapList.layS N xs).val.2).cost + (c + 0))) e2).trans (r _ _ _ _)

theorem numsL_le' (κ : Price) (q U : ℕ) (hN : 2 ≤ N) {C : ℕ} (hC : 1 ≤ C) : ((numsT κ.k κ.e q (slotN N + 1) (U + 1)).cost : ℝ) ≤ 6 * (300 + 2 * κ.e) * 2 ^ C * N * Real.log (N + U) ^ C := by
  have hs : slotN N ≤ 12 * N := slotN_le' (by omega)
  have h2 := hN.trans (GapList.le_slotN N)
  obtain ⟨b1, -⟩ := nums_log κ q (U + 1) (n := slotN N + 1) (by omega)
  have x2 : (2 : ℝ) ≤ (N : ℝ) + U := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                        have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
                                        linarith
  have l1 : Real.log (((slotN N + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ≤ 6 * Real.log (N + U) := by
    have e : 6 * Real.log ((N : ℝ) + U) = Real.log (((N : ℝ) + U) ^ 6) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have hs' : (slotN N : ℝ) ≤ 12 * N := by exact_mod_cast hs
    have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have p5 : (32 : ℝ) ≤ ((N : ℝ) + U) ^ 5 := by calc (32 : ℝ) = 2 ^ 5 := by norm_num
                                                   _ ≤ _ := pow_le_pow_left₀ (by norm_num) x2 5
    push_cast
    calc (slotN N : ℝ) + 1 + (U + 1) ≤ 32 * ((N : ℝ) + U) := by linarith
      _ ≤ ((N : ℝ) + U) ^ 5 * ((N : ℝ) + U) := mul_le_mul_of_nonneg_right p5 (by linarith)
      _ = _ := by ring
  have e0 : (0 : ℝ) ≤ κ.e := Nat.cast_nonneg _
  have L2 : 1 ≤ 2 * Real.log ((N : ℝ) + U) := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) x2; linarith
  have b2 := log_pow L2 hC
  set L := Real.log ((N : ℝ) + U)
  have L0 : 0 ≤ L := by linarith
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  calc _ ≤ (300 + 2 * (κ.e : ℝ)) * (6 * L) := b1.trans (mul_le_mul_of_nonneg_left l1 (by linarith))
    _ = 6 * (300 + 2 * (κ.e : ℝ)) * L := by ring
    _ ≤ 6 * (300 + 2 * (κ.e : ℝ)) * (2 ^ C * L ^ C) := mul_le_mul_of_nonneg_left b2 (by linarith)
    _ ≤ 6 * (300 + 2 * (κ.e : ℝ)) * (2 ^ C * L ^ C) * N := le_mul_of_one_le_right (by positivity) n1
    _ = _ := by ring

/-- The parameters for a list cost less than the rest. -/
theorem numsL_le (κ : Price) (q U : ℕ) (hN : 2 ≤ N) {C : ℕ} (hC : 1 ≤ C) : (((slotT N).cost + (numsT κ.k κ.e q (slotN N + 1) (U + 1)).cost : ℕ) : ℝ) ≤ (6 * (300 + 2 * κ.e) + 10) * 2 ^ C * N * Real.log (N + U) ^ C := by
  have h1 := (slotT_spec N).2
  have h2 : PivotAlg.lg N ≤ N + 2 := by have := Nat.log_lt_self 2 (x := N + 2) (by omega); rw [PivotAlg.lg]; omega
  have h3 : ((slotT N).cost : ℝ) ≤ 10 * N := by exact_mod_cast (by omega : (slotT N).cost ≤ 10 * N)
  have L1 : 1 ≤ 2 * Real.log ((N : ℝ) + U) := by
    have := Real.log_two_gt_d9
    have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ N + U by linarith)
    linarith
  have h4 : (10 : ℝ) * N ≤ 10 * N * (2 ^ C * Real.log (N + U) ^ C) := le_mul_of_one_le_right (by positivity) (by rw [← mul_pow]; exact one_le_pow₀ L1)
  rw [Nat.cast_add]
  exact (add_le_add (h3.trans h4) (numsL_le' κ q U hN hC)).trans_eq (by ring)

end RangeLIS.PaperText.Cube.Uniform

namespace RangeLIS.PaperText

open Finset RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform
open DynLIS.CubeOuter (lg)

/-- **Theorem 1.1 of paper 1 for lists, for one program that computes its parameters.** The statement is that of `thm_cube_list`, for the program `startU`, `stepU`. It gets `n`, `U`, the list, the random bits (any `m ≥ K log² n` of them), and three natural numbers: `κ = (k, e)`, which depend on nothing, and `q`, which depends on `B₀`
only. -/
theorem thm_cube_list_uniform : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → ((q * lg (slotN n + 1) * bits (Gap.par (slotN n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ m : ℕ, q * lg (slotN n + 1) * bits (Gap.par (slotN n) U).M ≤ m →
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := startU κ q U n (GrowList.stream ω) xs
        let assign := stepU pre.val.1
        let reports := (GapList.runS U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (GapList.ed U assign pre.val.2 adv i) → (GapList.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U assign pre.val.2 adv t', GapList.ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U assign pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  obtain ⟨C, hC, h⟩ := list_at
  refine ⟨thePrice, C, fun B0 hB => ?_⟩
  obtain ⟨q, K, hK, h⟩ := h B0 hB
  set K' : ℝ := (6 * (300 + 2 * thePrice.e) + 10) * 2 ^ C with hK'
  have k0 : 0 ≤ K' := by positivity
  refine ⟨q, K + K', by linarith, fun n U hn => ?_⟩
  obtain ⟨q1, h⟩ := h n U hn
  refine ⟨q1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), fun m hm xs hx hU adv hadv t ht => ?_⟩
  refine (Pr_coins_row hm (h xs hx hU adv hadv t ht)).trans (Pr_mono fun ω hω => ?_)
  obtain ⟨w1, w2, w3, w4⟩ := hω
  obtain ⟨e1, e2, e3⟩ := startU_eq thePrice q U n (GrowList.stream ω) xs
  have p := numsL_le thePrice q U hn hC
  have L0 : 0 ≤ Real.log ((n : ℝ) + U) ^ C := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    exact pow_nonneg (Real.log_nonneg (by linarith)) _
  have up : K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C ≤ (K + K') * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by gcongr; linarith
  dsimp only at e1 e2 e3 w1 w2 w3 w4 ⊢
  rw [stepU_eq, e1, e2]
  refine ⟨w1, ?_, fun i hi hs => (w3 i hi hs).trans up, fun t' h' => (w4 t' h').trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))⟩
  rw [e3, Nat.cast_add]
  exact (add_le_add p w2).trans_eq (by ring)

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_cube_list_uniform
