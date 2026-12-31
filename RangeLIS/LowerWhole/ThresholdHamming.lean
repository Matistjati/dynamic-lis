module

public import RangeLIS.LowerWhole.ThresholdHammingRows

/-!
# The exact number of assignments in the marker sweep

`paper_count` includes the reset from row `C` to row one. It holds without a relation
between the three block dimensions.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

variable (b : Block) (v₀ v : Vector)

theorem markers_exact : ∀ m : ℕ, (m : ℤ) ≤ b.w → nAssign (b.oldMarks m) = m
  | 0, _ => rfl
  | m + 1, h => by
    have ih := markers_exact m (by omega)
    have hl : b.group ((m : ℤ) + 1) := ⟨by omega, by omega⟩
    rw [oldMarks, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      nAssign_append, nAssign_append, nAssign_writes, b.setLine_exact hl]
    rw [oldMarks] at ih
    rw [ih]
    rfl

theorem rowOps_exact (m : ℕ) (hm : (m : ℤ) + 1 ≤ b.C) :
    (nAssign (b.rowOps m) : ℤ) =
      2 * b.bins * (if m = 0 then 8 * (b.C - 1) else 8) + b.w := by
  let j : ℤ := if m = 0 then b.C else m
  let k : ℤ := m + 1
  have hj : b.row j := by
    unfold j
    split
    · exact b.last
    · exact ⟨by omega, by omega⟩
  have hk : b.row k := ⟨by unfold k; omega, hm⟩
  have hd : max (8 * j + 4) (8 * k + 4) - min (8 * j + 4) (8 * k + 4) =
      if m = 0 then 8 * (b.C - 1) else 8 := by
    unfold j k
    split <;> omega
  have hw := b.w_ge
  change (nAssign (writeOps (b.setRow j k) ++ b.oldMarks b.w.toNat) : ℤ) = _
  rw [nAssign_append, nAssign_writes, b.markers_exact _ (by omega), Nat.cast_add,
    b.setRow_exact hj hk, hd, Int.toNat_of_nonneg (by omega)]

theorem rows_exact : ∀ m : ℕ, (m : ℤ) + 1 ≤ b.C →
    (nAssign ((List.range (m + 1)).flatMap b.rowOps) : ℤ) =
      2 * b.bins * (8 * (b.C - 1) + 8 * m) + (m + 1 : ℤ) * b.w
  | 0, h => by
    simpa [List.range_succ] using b.rowOps_exact 0 h
  | m + 1, h => by
    have ih := rows_exact m (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, nAssign_append,
      Nat.cast_add, ih, b.rowOps_exact _ h, ite_eq_right (by omega)]
    push_cast
    ring

theorem sweep_exact :
    (nAssign ((List.range b.C.toNat).flatMap b.rowOps) : ℤ) =
      4 * b.bins * ((8 * b.C + 4) - (8 * 1 + 4)) + b.C * b.w := by
  have hc := b.cp
  let m := b.C.toNat - 1
  have h : (m : ℤ) = b.C - 1 := by unfold m; omega
  rw [show b.C.toNat = m + 1 by omega, b.rows_exact _ (by omega), h]
  ring

theorem paper_count : b.PaperCount v₀ v := by
  unfold PaperCount paperOps
  rw [nAssign_append, nAssign_writes, b.delta_count, Nat.cast_add, b.sweep_exact, add_assoc]

theorem same_sweep : b.SameSweep v₀ v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [b.at_length v₀ b.last b.lastLine]
    refine wholeOps_append.mpr ⟨?_, b.rows_small b.C.toNat b.toNat_le⟩
    exact Block.changes_small (b.at_length v b.last b.lastLine)
      (fun y hy => b.at_small v b.last b.lastLine hy)
  · have h := parProg_good.final b v₀ v
    simp only [parProg, paperOps, after_append, after_writes, delta_fills, fill_vec] at h ⊢
    exact h
  · simp only [paperOps, parProg, lengths_append, lengths_writes, after_writes,
      delta_fills, fill_vec]

end Block
end RangeLIS.Lower.Whole
