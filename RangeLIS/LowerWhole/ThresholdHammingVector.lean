module

public import RangeLIS.LowerWhole.ThresholdHammingDefs

/-!
# Exact candidate writes

For each real list, sending a column to its bin gives a bijection from changed bits
to changed cells. Padded candidates and static cells contribute nothing.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

theorem changes_length {α : Type} (f g h : α → ℤ) : ∀ (l : List α) (i : ℕ),
    (changes i (l.map f) (l.map g) (l.map h)).length =
      l.countP (fun x => decide (f x ≠ g x))
  | [], _ => rfl
  | x :: l, i => by
    by_cases he : f x = g x <;>
      simp [changes, he, changes_length f g h l (i + 1)]

namespace Block

variable (b : Block) (v₀ v : Vector) {i r z : ℤ}

def binOf (i r : ℤ) := 2 * r + i * (2 * b.C + 1)

theorem bin_col (hp : proper i z) : b.binOf i (b.col i z) = z := by
  have he : i * (2 * b.C + 1) = 2 * (i * b.C) + i := by ring
  unfold proper at hp
  unfold binOf col
  rw [he]; omega

theorem col_bin (i r : ℤ) : b.col i (b.binOf i r) = r := by
  unfold col binOf; omega

theorem bin_mem (h : b.real i r) : b.binOf i r ∈ b.base.gateBins i := by
  obtain ⟨hi, ha, hr, hb⟩ := h
  have hc := b.cp
  have hm := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ b.C)
  have ht := Int.mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ i)
  have he : i * (2 * b.C + 1) = 2 * (i * b.C) + i := by ring
  have hp : proper i (b.binOf i r) := by unfold proper binOf; rw [he]; omega
  have lo : 2 + i ≤ b.binOf i r := by unfold binOf; linarith
  have up : b.binOf i r ≤ 2 * b.w + i * (2 * b.C - 1) := by unfold binOf w; linarith
  rw [Data.gateBins, List.mem_filter, List.mem_reverse, mem_ints, decide_eq_true_eq]
  change (_ ∧ _ ≤ b.bins) ∧ proper _ _ ∧ _ ∧ _ ≤ 2 * b.w + i * (2 * b.C - 1)
  exact ⟨⟨by omega, by unfold bins; linarith⟩, hp, lo, up⟩

theorem candidate_diff (i z : ℤ) :
    (b.base.num z 0 + b.base.q * b.get v₀ i z ≠
      b.base.num z 0 + b.base.q * b.get v i z) ↔
      b.real i (b.col i z) ∧ v₀ i (b.col i z) ≠ v i (b.col i z) := by
  have hp : 0 < b.base.q := by change 0 < 2 * b.C + 2; have := b.cp; omega
  by_cases hr : b.real i (b.col i z)
  · simp only [get, hr, ite_true, true_and, asInt]
    cases v₀ i (b.col i z) <;> cases v i (b.col i z) <;> simp [hp.ne']
  · simp [get, hr]

theorem stage_count (hi : 1 ≤ i) (ha : i ≤ b.A) :
    (b.base.gateBins i).countP (fun z => decide
      (b.base.num z 0 + b.base.q * b.get v₀ i z ≠ b.base.num z 0 + b.base.q * b.get v i z)) =
    (ints 1 b.B).countP (fun r => decide (v₀ i r ≠ v i r)) := by
  let p := fun z => decide
    (b.base.num z 0 + b.base.q * b.get v₀ i z ≠ b.base.num z 0 + b.base.q * b.get v i z)
  let q := fun r => decide (v₀ i r ≠ v i r)
  let l := (b.base.gateBins i).filter p
  let t := ((ints 1 b.B).filter q).map (b.binOf i)
  have hn : l.Nodup := by
    unfold l Data.gateBins
    exact ((List.nodup_reverse.mpr (ord_ints _ _).nodup).filter _).filter _
  have hn' : t.Nodup := ((ord_ints _ _).nodup.filter _).map
    (Function.LeftInverse.injective (b.col_bin i))
  have eq (z : ℤ) : z ∈ l ↔ z ∈ t := by
    simp only [l, t, p, q, List.mem_filter, List.mem_map, mem_ints, decide_eq_true_eq,
      candidate_diff]
    constructor
    · rintro ⟨hz, hr, hv⟩
      have hp := (of_decide_eq_true (List.mem_filter.mp hz).2).1
      exact ⟨b.col i z, ⟨hr.2.2, hv⟩, b.bin_col hp⟩
    · rintro ⟨r, ⟨hr, hv⟩, rfl⟩
      have h : b.real i r := ⟨hi, ha, hr⟩
      rw [col_bin]
      exact ⟨b.bin_mem h, h, hv⟩
  have he : l.length = t.length :=
    Nat.le_antisymm (hn.length_le_of_subset (fun x hx => (eq x).mp hx))
      (hn'.length_le_of_subset (fun x hx => (eq x).mpr hx))
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact he.trans (List.length_map _)

theorem delta_count : (b.delta v₀ v).length = b.ham v₀ v := by
  unfold delta
  simp only [b.at_cells _ b.last b.lastLine]
  rw [changes_length]
  simp [cells, stopCells, runCells, stageCells, cellVal, List.countP_flatMap,
    Function.comp_def, ham]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simpa using b.stage_count v₀ v (mem_ints.mp hi).1 (mem_ints.mp hi).2

theorem delta_fills : fill (b.at' v₀ b.C b.w) (b.delta v₀ v) = b.at' v b.C b.w := by
  unfold delta
  simp only [b.at_cells _ b.last b.lastLine]
  exact fill_changes _ fun _ _ => ⟨id, fun _ => rfl⟩

end Block
end RangeLIS.Lower.Whole
