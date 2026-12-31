module

public import RangeLIS.GapRun
public import RangeLIS.SqrtIndelComp
public import RangeLIS.TreeAlgNodeSide

/-!
# The capped structure `TT` under insertions and deletions: correctness, steps, memory

A part of a larger file of the development: only what the theorems and tests of this project use, `start`, `size_eq`,
`slotNums_spec`, `gapStart_val`, `start_s`, `startArr`, `start_inv`, `length_startArr`, `cells_start`, `prep_le`.
-/

@[expose] public section

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg TreeAlg

section
variable (τ : ℕ) {n : ℕ} {xs : List ℤ}

/-- The slots after preprocessing. -/
def start (n : ℕ) (xs : List ℤ) : GapSt := (gapBuild n (slotS n) (slotH n) xs).val

theorem size_eq {m : ℕ} (h : 1 ≤ m) : Nat.size m = Nat.log 2 m + 1 := by
  refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) m)) ?_
  exact Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))

theorem slotNums_spec (n : ℕ) : (slotNums n).val = (slotS n, slotH n) ∧ (slotNums n).cost ≤ 2 * lg n + 5 := by
  obtain ⟨a1, a2⟩ := digitsS_spec (n + 2)
  have hL : Nat.size (n + 2) = lg n := size_eq (by omega)
  rw [hL] at a1 a2
  obtain ⟨b1, b2⟩ := digitsS_spec (n / lg n)
  have hs : max 1 (Nat.size (n / lg n)) = slotH n := by
    rcases Nat.eq_zero_or_pos (n / lg n) with h | h
    · simp [slotH, h]
    · rw [size_eq h]; unfold slotH; omega
  have h1 := slotH_le n
  simp only [slotNums, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, b1, hs]
  exact ⟨rfl, by omega⟩

theorem gapStart_val (n : ℕ) (xs : List ℤ) : (gapStart n xs).val = start n xs := by
  simp only [gapStart, val_bind, (slotNums_spec n).1]; rfl

theorem start_s (n : ℕ) (xs : List ℤ) : (start n xs).s = slotS n := rfl

/-- The array after preprocessing. -/
def startArr (n : ℕ) (xs : List ℤ) : Arr := slots (slotS n) (start n xs).lay

theorem start_inv (hx : xs.length ≤ n) : GInv n (slotS n) (slotH n) xs (start n xs) := (gapBuild_spec (fits n) hx).1

theorem length_startArr (hx : xs.length ≤ n) : (startArr n xs).length = slotN n := slotLen (start_inv hx)

theorem cells_start (hx : xs.length ≤ n) : (cellsLay (slotS n) (start n xs).lay []).val = startArr n xs := by
  rw [(cellsLay_spec [] (start_inv hx).good).1, List.append_nil]; rfl

/-- Preprocessing the slots and the array. -/
theorem prep_le (hx : xs.length ≤ n) :
    (gapStart n xs).cost + (cellsLay (slotS n) (start n xs).lay []).cost + 1 ≤ 3 * n + 9 * slotN n := by
  have h0 : (gapStart n xs).cost ≤ 2 * lg n + 6 + (gapBuild n (slotS n) (slotH n) xs).cost := by
    have := (slotNums_spec n).2
    simp only [gapStart, cost_bind, cost_tick, (slotNums_spec n).1]; omega
  have h7 : 2 * lg n ≤ slotN n := Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := (gapBuild_spec (fits n) hx).2.2
  have h2 := (cellsLay_spec [] (start_inv hx).good).2
  have h3 := two_le_lg n
  have h4 : slotH n < 2 ^ slotH n := Nat.lt_two_pow_self
  have h5 : 4 * 2 ^ slotH n ≤ slotN n := Nat.mul_le_mul_right _ (by unfold slotS; omega)
  have h6 : (slotS n + 3) * 2 ^ slotH n = slotN n + 3 * 2 ^ slotH n := by unfold slotN; ring
  omega

end

end RangeLIS.Gap
