import RangeLIS.PaperText.SweepGrow
import RangeLIS.PaperText.YGapListSize

/-!
# The states between and inside the operations, and what the layout needs of memory

Counterparts of `runS_state`, `runS_inside`, `extra_le` (`YGapListSize.lean`) for the array of the sweeps.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Sweep.Whole

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit)
open RangeLIS.PaperText.Cube
open RangeLIS.PaperText.Cube.Gap (runO runL advB)
open RangeLIS.PaperText.Cube.GapList (up listAt IsAdvL lg_log)

variable {n U t i : ℕ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : SwSt} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ}

/-- What is stored of the layout: the words of the tree, four parameters, `n` and the length. -/
def store (G : SwSt) : ℕ := words G.p.h G.t + 6

theorem runR_holds (h0 : SHolds n xs G0) (i : ℕ) : SHolds n (listAt n xs adv (runO U B T0 (advR G0 adv) i).val.2 i) (runR U B (G0, T0) adv i).val.1.1 := by
  rw [simR]; exact holds h0 _ i

/-- The state below, after `i` operations, is a state of the old program after at most `t · sizeW n` assignments. -/
theorem runR_state (h0 : SHolds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hi : i ≤ t) :
    ∃ s ≤ t * sizeW n, (runR U B (G0, T0) adv i).val.1.2 = (runL B T0 (advB U (advR G0 adv)) s).val.1 := by
  have hs := Gap.sim (U := U) (B := B) (T0 := T0) (adv := advR G0 adv) i
  have hN : 1 ≤ sizeW n := by have := le_sizeW n; omega
  refine ⟨Gap.num U (advR G0 adv) (runO U B T0 (advR G0 adv) i).val.2 i, (Gap.num_le_mul hN (advR_ok h0 hx ha) _ i).trans (Nat.mul_le_mul_right _ hi), ?_⟩
  rw [simR, hs.st]

/-- **Inside an operation**: the state after its first `k` assignments is a state of the old program, too. -/
theorem runR_inside {k : ℕ} (h0 : SHolds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hi : i < t)
    (hk : k ≤ (Gap.inner U ((editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).length) :
    ∃ s ≤ t * sizeW n, (Gap.seqS B ((Gap.inner U ((editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).take k) (runR U B (G0, T0) adv i).val.1.2 0).val.1 =
      (runL B T0 (advB U (advR G0 adv)) s).val.1 := by
  have hs := Gap.sim (U := U) (B := B) (T0 := T0) (adv := advR G0 adv) i
  have hN1 : 1 ≤ sizeW n := by have := le_sizeW n; omega
  have hl : (runO U B T0 (advR G0 adv) i).val.2.length = i := hs.len
  have e : (editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up = advR G0 adv (runO U B T0 (advR G0 adv) i).val.2 := by rw [ed, simR, advR, hl]
  have s2 : (runR U B (G0, T0) adv i).val.1.2 = (runO U B T0 (advR G0 adv) i).val.1 := by rw [simR]
  rw [e] at hk ⊢
  rw [s2, ← hs.st]
  have hN := Gap.num_succ hs
  refine ⟨_, ?_, congrArg Prod.fst (Gap.seqS_spec (advB U (advR G0 adv)) ((Gap.inner U (advR G0 adv (runO U B T0 (advR G0 adv) i).val.2)).take k) _ 0 fun u hu => ?_).choose_spec.2.1.symm⟩
  · rw [List.length_take, min_eq_left hk]
    exact (Nat.add_le_add_left hk _).trans (hN.symm.le.trans ((Gap.num_le_mul hN1 (advR_ok h0 hx ha) _ (i+1)).trans (Nat.mul_le_mul_right _ hi)))
  · rw [List.length_take] at hu
    rw [hs.nx, Gap.next_in (by omega), List.getElem_take]

/-- What is stored between the operations. -/
theorem store_le {G : SwSt} (h : SHolds n xs G) : store G ≤ 4 * sizeW n + 6 := Nat.add_le_add_right h.words_le 6

/-- What is stored for one operation besides the structure: the old layout, everything that `editT` writes, and two lists of assignments. -/
theorem inside_le (h0 : SHolds n xs G0) (i : ℕ) :
    store (runR U B (G0, T0) adv i).val.1.1 + (editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).cost +
      (2 * (Gap.inner U ((editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).length + 2) ≤ 4 * sizeW n + 760000 * lg n ^ 6 := by
  have hh := runR_holds (U := U) (B := B) (T0 := T0) (adv := adv) h0 i
  obtain ⟨g6, g7⟩ := editT_cost hh (ed U B (G0, T0) adv i)
  have h1 := store_le hh
  have h5 := (Gap.inner_pos (U := U) ((editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up)).2
  rw [List.length_map] at h5
  have l1 : 1 ≤ lg n := by have := two_le_lg n; omega
  have l2 : lg n ^ 4 ≤ lg n ^ 6 := Nat.pow_le_pow_right l1 (by norm_num)
  have l3 : 1 ≤ lg n ^ 6 := Nat.one_le_pow _ _ l1
  omega

/-- **The constants for the memory.** -/
theorem grow_extra (hn : 2 ≤ n) (U C : ℕ) {K x y : ℝ} (hK : 0 ≤ K) (h1 : 1 ≤ K * Real.log (n + U) ^ C) (hy : y ≤ 800000 * (lg n : ℝ) ^ 6 + 100 * sizeW n) (hx : x ≤ K * sizeW n * Real.log (sizeW n + U) ^ C) :
    x + y ≤ constT K C * n * Real.log (n + U) ^ (C + 7) := by
  obtain ⟨l0, l1⟩ := log_size hn U
  have g1 := lg_log hn U
  have s := size_log hn U
  have hL := log_half hn U
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log (n + U)
  have L0 : 0 ≤ L := by linarith
  have u2 := up_log hL (show 2 ≤ 7 by norm_num)
  have u6 := up_log hL (show 6 ≤ 7 by norm_num)
  norm_num at u2 u6
  have b6 : (lg n : ℝ) ^ 6 ≤ 15625 * L ^ 6 := (pow_le_pow_left₀ (Nat.cast_nonneg _) g1 6).trans (le_of_eq (by ring))
  have p7 : 0 ≤ L ^ 7 := by positivity
  have e6 : L ^ 7 * 2 ≤ L ^ 7 * n := mul_le_mul_of_nonneg_left n2 p7
  have e2 : L ^ 2 * n ≤ 32 * (L ^ 7 * n) := by nlinarith
  have L7 : 0 ≤ L ^ 7 * n := by positivity
  have y1 : y ≤ 13000000000 * (L ^ 7 * n) := by linarith
  have one : (1 : ℝ) ≤ 16 ^ C := one_le_pow₀ (by norm_num)
  have y2 : L ^ 7 * n ≤ 16 ^ C * K * n * L ^ (C + 7) := by
    calc L ^ 7 * n = 1 * 1 * (L ^ 7 * n) := by ring
      _ ≤ 16 ^ C * (K * L ^ C) * (L ^ 7 * n) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have x1 : x ≤ 921600 * (16 ^ C * K * n * L ^ (C + 7)) := by
    calc x ≤ K * (28800 * L ^ 2 * n) * (16 * L) ^ C := hx.trans (by gcongr)
      _ = 28800 * 16 ^ C * K * L ^ C * (L ^ 2 * n) := by rw [mul_pow]; ring
      _ ≤ 28800 * 16 ^ C * K * L ^ C * (32 * (L ^ 7 * n)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have nn : 0 ≤ 16 ^ C * K * n * L ^ (C + 7) := by positivity
  have e : constT K C * n * L ^ (C + 7) = 10 ^ 12 * (16 ^ C * K * n * L ^ (C + 7)) := by unfold constT; ring
  rw [e]; linarith

end RangeLIS.PaperText.Sweep.Whole
