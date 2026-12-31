module

public import RangeLIS.LowerWhole.ThresholdPath

/-!
# The threshold edits

Candidate and marker edits leave the tail unchanged. A row edit uses two disjoint
sets of positions, one in the original array and the other in the tail.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

open Threshold

variable (b : Block) (v : Vector) {j k ℓ ℓ' : ℤ}

theorem old_small {x : ℤ} (h : SmallVal (b.at' zeros b.C b.w).length x) :
    SmallVal b.totalN x := by unfold SmallVal totalN at *; omega

theorem plain_edit (v' : Vector) (hj : b.row j) (hl : b.group ℓ) (hl' : b.group ℓ')
    (ws : Writes) (hu : Unique ws) (hw : fill (b.at' v j ℓ) ws = b.at' v' j ℓ')
    (hs : WholeOps (b.at' zeros b.C b.w).length (writeOps ws)) :
    Passage b (b.protectedArr v j ℓ) (writeOps (b.switch ws)) (b.protectedArr v' j ℓ') [] := by
  have hp (p : ℕ × ℤ) (h : p ∈ ws) := hs p.1 p.2 (mem_writes.mpr h)
  have legal : Legal (b.at' v j ℓ).length ws := by
    rw [b.at_length v hj hl]
    exact fun p h => (hp p h).1
  refine b.passage_switch (b.protected_len v hj hl) (b.ready_middle v hj hl)
    (b.ready_middle v' hj hl') ?_ hu ?_ (fun p h => b.old_small (hp p h).2)
  · rw [middle, left_fill _ legal, hw]; rfl
  · intro p h
    exact (legal p h).trans_le (by rw [middle, List.length_append]; omega)

theorem vector_edit (v' : Vector) :
    Passage b (b.protectedArr v b.C b.w) (writeOps (b.writeVector v'))
      (b.protectedArr v' b.C b.w) [] := by
  refine b.plain_edit v v' b.last b.lastLine b.lastLine _ (changes_unique _ _ _ _)
    (b.fill_vec v v') ?_
  exact changes_small (b.at_length v' b.last b.lastLine)
    (fun _ hx => b.at_small v' b.last b.lastLine hx)

theorem line_edit (hj : b.row j) (hl : b.group ℓ) (hl' : b.group ℓ') :
    Passage b (b.protectedArr v j ℓ) (writeOps (b.writeLine ℓ') ++ [.report])
      (b.protectedArr v j ℓ') [lis (b.protectedArr v j ℓ')] := by
  have hp := b.plain_edit v v hj hl hl' (b.setLine ℓ') (changes_unique _ _ _ _)
    (b.fill_line v hj hl hl') (changes_small (b.at_length zeros b.first hl')
      (fun _ hx => b.at_small zeros b.first hl' hx))
  exact hp.append (Passage.report (b.fits_protected v hj hl'))

theorem old_row_writes (j : ℤ) (hk : b.row k) :
    WholeOps (b.at' zeros b.C b.w).length (writeOps (b.setRow j k)) :=
  changes_small (b.at_length zeros hk b.first_group)
    (fun _ hx => b.at_small zeros hk b.first_group hx)

theorem old_row_legal (j : ℤ) (hk : b.row k) :
    Legal (b.at' zeros b.C b.w).length (b.setRow j k) :=
  fun p hp => (b.old_row_writes j hk p.1 p.2 (mem_writes.mpr hp)).1

theorem row_unique (j : ℤ) (hk : b.row k) : Unique (b.rowEdits j k) := by
  refine List.pairwise_append.mpr ⟨changes_unique _ _ _ _, changes_unique _ _ _ _, ?_⟩
  intro p hp q hq
  exact ne_of_lt ((b.old_row_legal j hk p hp).trans_le (changes_from hq))

theorem row_fill (hj : b.row j) (hk : b.row k) (hl : b.group ℓ) :
    fill (b.middle v j ℓ) (b.rowEdits j k) = b.middle v k ℓ := by
  have hleg : Legal (b.at' v j ℓ).length (b.setRow j k) := by
    rw [b.at_length v hj hl]
    exact b.old_row_legal j hk
  have htail : fill (b.tailRun j) (changes 0 (b.tailRun j) (b.tailRun k) (b.tailRun k)) =
      b.tailRun k := by
    unfold tailRun
    exact fill_changes _ fun _ _ => ⟨id, fun _ => rfl⟩
  rw [rowEdits, middle, fill_append, left_fill _ hleg, b.fill_row v hj hk hl,
    ← b.at_length v hk hl, right_changes, htail]
  rfl

theorem row_edit (hj : b.row j) (hk : b.row k) (hl : b.group ℓ) :
    Passage b (b.protectedArr v j ℓ) (writeOps (b.switch (b.rowEdits j k)))
      (b.protectedArr v k ℓ) [] := by
  have both : ∀ p ∈ b.rowEdits j k,
      p.1 < (b.middle v j ℓ).length ∧ SmallVal b.totalN p.2 := by
    rintro ⟨i, y⟩ hp
    rw [middle, List.length_append, b.at_length v hj hl]
    rcases List.mem_append.mp hp with hp | hp
    · have h := b.old_row_writes j hk i y (mem_writes.mpr hp)
      exact ⟨h.1.trans_le (Nat.le_add_right _ _), b.old_small h.2⟩
    · obtain ⟨hi, hy⟩ := mem_changes hp
      have hh : (b.tailRun j).length = (b.tailRun k).length := by simp [tailRun]
      have h := b.middle_range v hk hl (List.mem_append_right _ hy)
      exact ⟨by rw [hh]; exact hi, h.1, h.2.trans b.ceiling_small.2⟩
  exact b.passage_switch (b.protected_len v hj hl) (b.ready_middle v hj hl)
    (b.ready_middle v hk hl) (b.row_fill v hj hk hl) (b.row_unique j hk)
    (fun p hp => (both p hp).1) (fun p hp => (both p hp).2)

end Block
end RangeLIS.Lower.Whole
