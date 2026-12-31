module

public import RangeLIS.LowerWhole.ThresholdHammingVector

/-!
# Exact end and marker counts

Each end slot has a genuine active value below the sentinel. Changing the row changes
exactly the slots between the two prices in every bin. The unique marker is always
written, including the first move from the last line to line one.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

variable (b : Block) {j k : ℤ}

def rowDiff (j k : ℤ) (c : Cell) :=
  decide (b.cellVal zeros j 1 c ≠ b.cellVal zeros k 1 c)

theorem slots_in_bin (hj : b.row j) (hk : b.row k) (f : ℤ → ℤ)
    (hf : ∀ i ∈ ints 1 b.base.capacity, f i < b.base.cap) :
    (((ints 1 b.base.capacity).map (fun i => Cell.slot i (f i) b.base.cap)).countP
      (b.rowDiff j k) : ℤ) =
    max (8 * j + 4) (8 * k + 4) - min (8 * j + 4) (8 * k + 4) := by
  let L := min (8 * j + 4) (8 * k + 4)
  let U := max (8 * j + 4) (8 * k + 4)
  let c := fun i : ℤ => decide (L < i ∧ i ≤ U)
  have he : ((ints 1 b.base.capacity).map (fun i => Cell.slot i (f i) b.base.cap)).countP
      (b.rowDiff j k) = (ints 1 b.base.capacity).countP c := by
    rw [List.countP_map]
    apply List.countP_congr
    intro i hi
    have := hf i hi
    simp only [Function.comp_apply, rowDiff, cellVal, c, L, U, decide_eq_true_eq]
    split_ifs <;> simp [this.ne, this.ne'] <;> omega
  have hl : 1 ≤ L := by have := hj.1; have := hk.1; unfold L; omega
  have hu : U ≤ b.base.capacity := by
    change U ≤ 8 * b.C + 4
    have := hj.2
    have := hk.2
    unfold U; omega
  have heq (i : ℤ) : i ∈ (ints 1 b.base.capacity).filter c ↔ i ∈ ints (L + 1) U := by
    simp only [List.mem_filter, c, mem_ints, decide_eq_true_eq]
    omega
  have he' : ((ints 1 b.base.capacity).filter c).length = (ints (L + 1) U).length :=
    Nat.le_antisymm (((ord_ints _ _).nodup.filter _).length_le_of_subset
      fun x hx => (heq x).mp hx) ((ord_ints _ _).nodup.length_le_of_subset
      fun x hx => (heq x).mpr hx)
  rw [he, List.countP_eq_length_filter, he', len_ints (by unfold L U; omega)]
  unfold L U; omega

theorem end_count (hj : b.row j) (hk : b.row k) (f : ℤ → ℤ → ℤ)
    (hf : ∀ z ∈ ints 1 b.base.Z, ∀ i ∈ ints 1 b.base.capacity, f z i < b.base.cap) :
    ((b.stopCells f).countP (b.rowDiff j k) : ℤ) =
      b.bins * (max (8 * j + 4) (8 * k + 4) - min (8 * j + 4) (8 * k + 4)) := by
  let d := max (8 * j + 4) (8 * k + 4) - min (8 * j + 4) (8 * k + 4)
  let l := fun z => (ints 1 b.base.capacity).map (fun i => Cell.slot i (f z i) b.base.cap)
  have hz : ((ints 1 b.base.Z).length : ℤ) = b.bins := len_pos (by have := b.base.zp; omega)
  have hn : (ints 1 b.base.Z).map (List.countP (b.rowDiff j k) ∘ l) =
      (ints 1 b.base.Z).map (fun _ => d.toNat) := by
    apply List.map_congr_left
    intro z h
    have e : ((l z).countP (b.rowDiff j k) : ℤ) = d := b.slots_in_bin hj hk _ (hf z h)
    exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat e)
  rw [stopCells, List.countP_flatMap, hn]
  simp [hz, d]

theorem end_keys {z i : ℤ} (hz : z ∈ ints 1 b.base.Z) (hi : i ∈ ints 1 b.base.capacity) :
    b.base.leftKeys z i < b.base.cap ∧ b.base.rightKeys z i < b.base.cap := by
  let d := b.data zeros b.last b.lastLine
  have e : d.End z i := by
    have h : i ≤ 8 * b.C + 4 := (mem_ints.mp hi).2
    exact ⟨(mem_ints.mp hz).1, (mem_ints.mp hz).2, (mem_ints.mp hi).1,
      by change i ≤ 8 * b.C + 4 + 0; omega⟩
  exact ⟨d.key_lt_cap (x := .L z i) e, d.key_lt_cap (x := .R z i) e⟩

theorem setRow_exact (hj : b.row j) (hk : b.row k) :
    ((b.setRow j k).length : ℤ) =
      2 * b.bins * (max (8 * j + 4) (8 * k + 4) - min (8 * j + 4) (8 * k + 4)) := by
  have hL := b.end_count hj hk b.base.leftKeys (fun _ hz _ hi => (b.end_keys hz hi).1)
  have hR := b.end_count hj hk b.base.rightKeys (fun _ hz _ hi => (b.end_keys hz hi).2)
  unfold setRow
  rw [b.at_cells _ hj b.first_group, b.at_cells _ hk b.first_group, changes_length]
  change (b.cells.countP (b.rowDiff j k) : ℤ) = _
  have mid : (Cell.mark :: (b.runCells 0 ++ (ints 1 b.A).flatMap b.stageCells)).countP
      (b.rowDiff j k) = 0 := by
    simp [rowDiff, cellVal, runCells, stageCells, List.countP_flatMap, Function.comp_def]
  rw [cells, List.countP_append, List.countP_append, List.countP_append, mid]
  have tail : [Cell.fixed b.base.cap].countP (b.rowDiff j k) = 0 := by simp [rowDiff, cellVal]
  rw [tail]
  push_cast
  linarith

theorem setLine_exact {ℓ : ℤ} (hl : b.group ℓ) : (b.setLine ℓ).length = 1 := by
  have hw : 20 * width b.C * 1 ≠ 20 * width b.C * b.w := by
    have h : 0 < 20 * width b.C := by have := b.cp; unfold width; omega
    exact fun e => absurd (Int.eq_of_mul_eq_mul_left h.ne' e) (by have := b.w_ge; omega)
  unfold setLine
  rw [b.at_cells _ b.first b.first_group, b.at_cells _ b.first b.lastLine,
    b.at_cells _ b.first hl, changes_length]
  simp [cells, cellVal, stopCells, runCells, stageCells, List.countP_flatMap, Function.comp_def,
    show 20 * width b.C ≠ 20 * width b.C * b.w by simpa only [mul_one] using hw]

end Block
end RangeLIS.Lower.Whole
