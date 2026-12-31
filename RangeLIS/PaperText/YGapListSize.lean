import RangeLIS.PaperText.YGapList
import RangeLIS.PaperText.YGapSize

/-!
# The numbers that the program of `thm_cube_list` stores

* **The layout** (`GapNums`): its four numbers, the number of places in every node, and the codes of the contents are at most `max (12 n) (U + 1)`. This is for every outcome of the random bits, since the layout does not depend on them otherwise than through the reports (`runS_nums`).
* **The structure below**: as in `YGapSize.lean`, for `slotN n + 1` positions and `U + 1`. What "all numbers" means there, and what is left out, is written in `MSizeBack.lean`.

Not in the statements, as there: numbers that exist only during an operation (the two lists of its assignments: cell numbers up to `12 n + 1`, values up to `U + 1`), and lengths of lists and arrays.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit Holds cellsOf code)

namespace Cube.GapList

/-- All numbers in the tree are at most `X`. -/
def LayNums (X : ℕ) : RangeLIS.Gap.Lay → Prop
  | .leaf m xs => m ≤ X ∧ ∀ x ∈ xs, |x| ≤ X
  | .node m l r => m ≤ X ∧ LayNums X l ∧ LayNums X r

/-- All numbers in the layout are at most `X`. -/
def GapNums (X : ℕ) (G : GapSt) : Prop := G.n ≤ X ∧ G.s ≤ X ∧ G.H ≤ X ∧ G.w ≤ X ∧ LayNums X G.lay

theorem layNums_of {X s : ℕ} : ∀ {j : ℕ} {t : RangeLIS.Gap.Lay}, Good s j t → t.cnt ≤ X → (∀ x ∈ elems t, |x| ≤ X) → LayNums X t
  | 0, .leaf m xs, _, h1, h2 => ⟨h1, h2⟩
  | j+1, .node m l r, h, h1, h2 => by
    have h3 : m = l.cnt + r.cnt := h.1
    have h1 : m ≤ X := h1
    exact ⟨h1, layNums_of h.2.2.1 (by omega) fun x hx => h2 x (List.mem_append_left _ hx), layNums_of h.2.2.2 (by omega) fun x hx => h2 x (List.mem_append_right _ hx)⟩
  | _+1, .leaf _ _, h, _, _ => h.elim
  | 0, .node _ _ _, h, _, _ => h.elim

theorem code_small {U : ℕ} {c : Option ℤ} (h : ∀ v, c = some v → |v| ≤ U) : |code c| ≤ ((U + 1 : ℕ) : ℤ) := by
  cases c with
  | none => rw [code, abs_zero]; exact Nat.cast_nonneg _
  | some v =>
    have := abs_le.1 (h v rfl)
    unfold code
    push_cast
    split_ifs <;> exact abs_le.2 ⟨by omega, by omega⟩

/-- **The numbers of a layout** that holds a list. -/
theorem holds_nums {n U : ℕ} (hn : 1 ≤ n) {ys : List (Option ℤ)} {G : GapSt} (h : Holds n ys G) (hU : ∀ v, some v ∈ ys → |v| ≤ U) : GapNums (max (12 * n) (U + 1)) G := by
  have h1 := lg_le n
  have h2 := slotH_le n
  have h3 := slotN_le' hn
  have h4 := two_le_lg n
  have h5 : 12 * n ≤ max (12 * n) (U + 1) := le_max_left _ _
  have h6 : 2 ^ slotH n ≤ slotN n := Nat.le_mul_of_pos_left _ (by unfold slotS; omega)
  have h7 : slotS n ≤ slotN n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h8 := h.len_le
  refine ⟨by rw [h.n_eq]; omega, by rw [h.s_eq]; omega, by rw [h.H_eq]; omega, by rw [h.w_eq]; omega, layNums_of h.good (by rw [h.cnt, List.length_map]; omega) fun x hx => ?_⟩
  rw [h.elems_eq] at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact (code_small fun v hv => hU v (hv ▸ hc)).trans (by exact_mod_cast le_max_right _ _)

/-- **The layout during a run**, over any program below. -/
theorem runS_nums {n U : ℕ} (hn : 1 ≤ n) {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : GapSt} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ} (h0 : Holds n xs G0)
    (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (i : ℕ) : GapNums (max (12 * n) (U + 1)) (runS U B (G0, T0) adv i).val.1.1 :=
  holds_nums hn (runS_holds h0 i) (listAt_small hx ha _ i)

/-- The state below, after `i` operations, is a state of the old program after at most `t · slotN n` assignments. -/
theorem runS_state {n U t i : ℕ} (hn : 1 ≤ n) {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : GapSt} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ} (h0 : Holds n xs G0)
    (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hi : i ≤ t) : ∃ s ≤ t * slotN n, (runS U B (G0, T0) adv i).val.1.2 = (Gap.runL B T0 (Gap.advB U (advL G0 adv)) s).val.1 := by
  have hs := Gap.sim (U := U) (B := B) (T0 := T0) (adv := advL G0 adv) i
  refine ⟨Gap.num U (advL G0 adv) (Gap.runO U B T0 (advL G0 adv) i).val.2 i, (Gap.num_le_mul (hn.trans (le_slotN n)) (advL_ok h0 hx ha) _ i).trans (Nat.mul_le_mul_right _ hi), ?_⟩
  rw [simL, hs.st]

/-- **Inside an operation**: the state after its first `k` assignments is a state of the old program, too. -/
theorem runS_inside {n U t i k : ℕ} (hn : 1 ≤ n) {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : GapSt} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ} (h0 : Holds n xs G0)
    (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hi : i < t) (hk : k ≤ (Gap.inner U ((XGap.editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).length) :
    ∃ s ≤ t * slotN n, (Gap.seqS B ((Gap.inner U ((XGap.editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).take k) (runS U B (G0, T0) adv i).val.1.2 0).val.1 =
      (Gap.runL B T0 (Gap.advB U (advL G0 adv)) s).val.1 := by
  have hs := Gap.sim (U := U) (B := B) (T0 := T0) (adv := advL G0 adv) i
  have hl : (Gap.runO U B T0 (advL G0 adv) i).val.2.length = i := hs.len
  have e : (XGap.editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up = advL G0 adv (Gap.runO U B T0 (advL G0 adv) i).val.2 := by rw [ed, simL, advL, hl]
  have s2 : (runS U B (G0, T0) adv i).val.1.2 = (Gap.runO U B T0 (advL G0 adv) i).val.1 := by rw [simL]
  rw [e] at hk ⊢
  rw [s2, ← hs.st]
  have hN := Gap.num_succ hs
  refine ⟨_, ?_, congrArg Prod.fst (Gap.seqS_spec (Gap.advB U (advL G0 adv)) ((Gap.inner U (advL G0 adv (Gap.runO U B T0 (advL G0 adv) i).val.2)).take k) _ 0 fun u hu => ?_).choose_spec.2.1.symm⟩
  · rw [List.length_take, min_eq_left hk]
    exact (Nat.add_le_add_left hk _).trans (hN.symm.le.trans ((Gap.num_le_mul (hn.trans (le_slotN n)) (advL_ok h0 hx ha) _ (i+1)).trans (Nat.mul_le_mul_right _ hi)))
  · rw [List.length_take] at hu
    rw [hs.nx, Gap.next_in (by omega), List.getElem_take]

/-- What is stored for one operation besides the structure: the old layout, everything that `editG` writes, and two lists of assignments. -/
theorem extra_le {n U : ℕ} (hn : 2 ≤ n) {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : GapSt} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ} (h0 : Holds n xs G0) (i : ℕ) :
    (runS U B (G0, T0) adv i).val.1.1.lay.cells + (XGap.editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).cost +
      (2 * (Gap.inner U ((XGap.editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).length + 2) ≤ 270 * n := by
  have hh := runS_holds (U := U) (B := B) (T0 := T0) (adv := adv) h0 i
  obtain ⟨-, -, -, h4, -, h6⟩ := XGap.editG_cells hh (ed U B (G0, T0) adv i)
  rw [List.length_map] at h4 h6
  have h1 := hh.words_le (by omega)
  have h2 := slotN_le' (by omega : 1 ≤ n)
  have h3 := lg_le n
  have h5 := (Gap.inner_pos (U := U) ((XGap.editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).2
  rw [List.length_map] at h5
  omega

end Cube.GapList

/-- **`thm_cube_list` with the size of the stored numbers.** `states` are all whole states of the structure below: after preprocessing, and after every single event of `t · slotN n` assignments, more than the `t` operations make. (1) For every outcome of the random bits, after each of the `t` operations the structure is in one of these states;
all numbers of the layout are at most `max (12 n) (U+1)`; and all numbers in `states`, but for the numbers `unpaid` of the cost model, are at most `(slotN n + U + 4)^c'`, where `slotN n ≤ 12 n`. (2) With probability at least `1-n^{-B₀}` all that `thm_cube_list` says holds, and all numbers in `states`,
`unpaid` included, have this bound. -/
theorem thm_cube_list_small : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ (K : ℝ) (c' : ℕ), ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par (slotN n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      let states := fun ω : Coins (Gap.par (slotN n) U).M Q => let pre := (GapList.preW n partsT U Q ω xs).val
        Whole.cubeStatesW (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q (pre.1, pre.2.2) (Gap.advB U (GapList.advL pre.2.1 adv)) (t * slotN n)
      (∀ ω : Coins (Gap.par (slotN n) U).M Q, let pre := (GapList.preW n partsT U Q ω xs).val
        let assign := Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.1
        (∀ i ≤ t, (GapList.runS U assign pre.2 adv i).val.1.2 ∈ states ω ∧ GapList.GapNums (max (12 * n) (U + 1)) (GapList.runS U assign pre.2 adv i).val.1.1) ∧
        ∀ T ∈ states ω, Whole.Sizes.stateW ((slotN n + U + 4) ^ c') ⊤ (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q (pre.1, T)) ∧
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par (slotN n) U).M Q =>
        let pre := GapList.preW n partsT U Q ω xs
        let assign := Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.val.1
        let reports := (GapList.runS U assign pre.val.2 adv t).val.2
        ((reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (GapList.ed U assign pre.val.2 adv i) → (GapList.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U assign pre.val.2 adv t', GapList.ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U assign pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C)) ∧
        ∀ T ∈ states ω, Whole.Sizes.stateW ((slotN n + U + 4) ^ c') (((slotN n + U + 4) ^ c' : ℕ) : ℕ∞) (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q (pre.val.1, T) := by
  obtain ⟨C, h⟩ := cubeTW_stored_small
  refine ⟨C + 2, fun B0 hB => ?_⟩
  obtain ⟨K, c', h⟩ := h (B0 + 1) (by linarith)
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := Gap.constE_ge K C; have := abs_nonneg K; linarith
  refine ⟨GapList.constL (5 * Gap.constE K C) C, c', fun n U hn => ?_⟩
  have hN : 2 ≤ slotN n := hn.trans (GapList.le_slotN n)
  obtain ⟨Q, q1, q2, h⟩ := h (slotN n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hN C q1 q2
  obtain ⟨m1, m2, -⟩ := Gap.five_le hN U K C
  obtain ⟨q1, q2⟩ := GapList.grow_bits hn C hK0 (q1.trans m1) (q2.trans m2)
  refine ⟨Q, q1, q2, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := GapList.horizon_list hn hB ht
  obtain ⟨g0, -, ga, -⟩ := GapList.layS_spec hn U hx
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ga
  obtain ⟨s1, s2⟩ := h _ (Gap.front_small (GapList.start_small (U := U) g0 hU)) _ f1 (Gap.cell_zero ga) _ (Gap.advB_ok (GapList.advL_ok g0 hU hadv)) (t * slotN n) t1
  have e : slotN n + 1 + (U + 1) + 2 = slotN n + U + 4 := by omega
  rw [e] at s1 s2
  have p : ∀ ω : Coins (Gap.par (slotN n) U).M Q, (GapList.preW n partsT U Q ω xs).val =
      ((Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (GapList.layS n xs).val.2).val).val.1, (GapList.layS n xs).val.1,
        (Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (GapList.layS n xs).val.2).val).val.2) := fun ω => by
    simp only [GapList.preW, Gap.preW, val_bind, val_pure]
  intro states
  have q : ∀ ω, states ω = Whole.cubeStatesW (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q (Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (GapList.layS n xs).val.2).val).val
      (Gap.advB U (GapList.advL (GapList.layS n xs).val.1 adv)) (t * slotN n) := fun ω => by
    change Whole.cubeStatesW _ _ Q ((GapList.preW n partsT U Q ω xs).val.1, (GapList.preW n partsT U Q ω xs).val.2.2) (Gap.advB U (GapList.advL (GapList.preW n partsT U Q ω xs).val.2.1 adv)) _ = _
    rw [p]
  refine ⟨fun ω => ?_, t2.trans (s2.trans (Pr_mono fun ω hω => ?_))⟩
  · rw [q, p]
    refine ⟨fun i hi => ⟨?_, GapList.runS_nums (by omega) g0 hU hadv i⟩, s1 ω⟩
    obtain ⟨s, hs, e⟩ := GapList.runS_state (B := Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q
      (Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (GapList.layS n xs).val.2).val).val.1)
      (T0 := (Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (GapList.layS n xs).val.2).val).val.2) (by omega) g0 hU hadv hi
    rw [e, ← Gap.runW_runL]
    exact Whole.cubeStatesW_run _ _ Q _ _ hs
  · obtain ⟨⟨g1, g2, g3, -⟩, g4⟩ := hω
    refine ⟨GapList.goodL hn hx hU hadv ⟨g1.2, g2, g3⟩, ?_⟩
    rw [q, p]; exact g4

end RangeLIS.PaperText
