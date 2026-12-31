module

public import RangeLIS.LowerWhole.ThresholdProgram

/-!
# Counting the assignments for one threshold

The active tail starts empty. It grows once and then shrinks monotonically to zero,
so at most twice its capacity is changed. Clearing and installing doubles this count
and the assignments of the parity program.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Threshold

theorem interval_patch (lo hi : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i, i < lo ∨ hi ≤ i → f i = g i) (hl : lo ≤ hi) :
    ∀ m : ℕ, Patch ((List.range m).map f) ((List.range m).map g)
      ((min m hi : ℕ) - (min m lo : ℕ) : ℤ)
  | 0 => .nil (by simp)
  | m + 1 => by
    have ih := interval_patch lo hi f g h hl m
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    by_cases hm : m < lo ∨ hi ≤ m
    · rw [h m hm]
      exact (ih.append (Patch.same [g m])).weaken (by omega)
    · exact (ih.append (Patch.edit (f m) (g m) (.nil (k := 0) le_rfl))).weaken (by omega)

end Threshold

namespace Block

variable (b : Block)

theorem tail_patch (j k : ℤ) :
    Patch (b.tailRun j) (b.tailRun k)
      ((max (b.active j) (b.active k) : ℕ) - (min (b.active j) (b.active k) : ℕ) : ℤ) := by
  let f (j : ℤ) (i : ℕ) : ℤ :=
    if i < b.active j then b.base.cap + i + 1 else b.ceilingVal
  refine (Threshold.interval_patch (min (b.active j) (b.active k)) (max (b.active j) (b.active k))
    (f j) (f k) ?_ (by omega) b.height).weaken (by omega)
  intro i hi
  dsimp only [f]
  split <;> split <;> first | rfl | omega

theorem switch_count (ws : Writes) : (b.switch ws).length = 2 * ws.length := by
  simp [switch, two_mul]

def oldMarks (m : ℕ) :=
  (List.range m).flatMap (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])

theorem mark_count : ∀ m : ℕ,
    nAssign (b.markOps m) = 2 * nAssign (b.oldMarks m) ∧
    nReport (b.markOps m) = nReport (b.oldMarks m)
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    obtain ⟨ha, hr⟩ := mark_count m
    unfold markOps oldMarks writeLine at *
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, nAssign_append,
      nReport_append, nAssign_writes, nReport_writes, switch_count, ha, hr, nAssign, and_true]
    omega

/-- After entering row `m`, the still active cells can only be removed. -/
theorem row_count : ∀ m : ℕ, (m : ℤ) ≤ b.C →
    nAssign ((List.range m).flatMap b.thresholdRow) +
        2 * b.active (if m = 0 then b.C else m) ≤
      2 * nAssign ((List.range m).flatMap b.rowOps) + 4 * b.height ∧
    nReport ((List.range m).flatMap b.thresholdRow) =
      nReport ((List.range m).flatMap b.rowOps)
  | 0, _ => by simp [nAssign, nReport, active, height]
  | m + 1, hm => by
    let j : ℤ := if m = 0 then b.C else m
    let k : ℤ := m + 1
    obtain ⟨ha, hr⟩ := row_count m (by omega)
    obtain ⟨la, lr⟩ := b.mark_count b.w.toNat
    have e : (b.thresholdRow m) =
        writeOps (b.switch (b.rowEdits j k)) ++ b.markOps b.w.toNat := rfl
    have e' : b.rowOps m = writeOps (b.setRow j k) ++ b.oldMarks b.w.toNat := rfl
    have hc := changes_count (b.tail_patch j k) (b.tailRun k) (b.at' zeros b.C b.w).length
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      nAssign_append, nReport_append, e, e', nAssign_writes, nReport_writes, switch_count,
      rowEdits, List.length_append, la, lr, hr, Nat.succ_ne_zero, ite_false,
      Nat.cast_succ, and_true]
    change nAssign _ + 2 * b.active j ≤ _ at ha
    change _ + 2 * b.active k ≤ _
    by_cases hm0 : m = 0
    · have h₀ : b.active j = 0 := by simp [j, hm0, active, height]
      have h₁ : b.active k ≤ b.height := Nat.sub_le _ _
      rw [hm0, List.range_zero, List.flatMap_nil, List.flatMap_nil, nAssign]
      omega
    · have hj : b.row j := by simp only [j, ite_eq_right hm0]; exact ⟨by omega, by omega⟩
      have hk : b.row k := ⟨by unfold k; omega, by unfold k; omega⟩
      have he := b.target_mono hj (k := k) (by simp [j, k, hm0])
      have := b.active_eq hj
      have := b.active_eq hk
      omega

theorem ops_count (v : Vector) :
    nAssign (thresholdProg.ops b v) ≤ 2 * nAssign (parProg.ops b v) + 4 * b.height ∧
      nReport (thresholdProg.ops b v) = nReport (parProg.ops b v) := by
  obtain ⟨ha, hr⟩ := b.row_count b.C.toNat b.toNat_le
  simp only [thresholdProg, parProg, nAssign_append, nReport_append, nAssign_writes,
    nReport_writes, writeVector, switch_count, hr, and_true]
  omega

end Block
end RangeLIS.Lower.Whole
