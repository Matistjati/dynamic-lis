module

public import RangeLIS.LowerWhole.ThresholdEdits

/-!
# Threshold script and promise

The marker finishes each row on the last line. The final state of a vector is therefore
the initial state for the next one, with only the old vector changed. The proof covers
all assignment answers, even the ones discarded by the reduction.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

open Threshold

variable (b : Block) (v : Vector) {j : ℤ}

def markOps (m : ℕ) :=
  (List.range m).flatMap (fun l : ℕ => writeOps (b.writeLine (l + 1)) ++ [WOp.report])

def markAnswers (j : ℤ) (m : ℕ) :=
  (List.range m).map (fun l : ℕ => lis (b.protectedArr v j (l + 1)))

theorem marks_pass (hj : b.row j) : ∀ m : ℕ, (m : ℤ) ≤ b.w →
    Passage b (b.protectedArr v j b.w) (b.markOps m)
      (b.protectedArr v j (if m = 0 then b.w else m)) (b.markAnswers v j m)
  | 0, _ => Passage.nil (b.fits_protected v hj b.lastLine)
  | m + 1, hm => by
    have hg : b.group (if m = 0 then b.w else (m : ℤ)) := by
      split
      · exact b.lastLine
      · exact ⟨by omega, by omega⟩
    have hg' : b.group ((m : ℤ) + 1) := ⟨by omega, by omega⟩
    have t := (marks_pass hj m (by omega)).append (b.line_edit v hj hg hg')
    rw [markOps, markAnswers, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, ite_eq_right (by omega : m + 1 ≠ 0), Nat.cast_succ]
    exact t

def rowAnswersK (m : ℕ) :=
  (List.range m).flatMap fun i : ℕ => b.markAnswers v (i + 1) b.w.toNat

theorem rows_pass : ∀ m : ℕ, (m : ℤ) ≤ b.C →
    Passage b (b.protectedArr v b.C b.w) ((List.range m).flatMap b.thresholdRow)
      (b.protectedArr v (if m = 0 then b.C else m) b.w) (b.rowAnswersK v m)
  | 0, _ => Passage.nil (b.fits_protected v b.last b.lastLine)
  | m + 1, hm => by
    have hj : b.row (if m = 0 then b.C else (m : ℤ)) := by
      split
      · exact b.last
      · exact ⟨by omega, by omega⟩
    have hk : b.row ((m : ℤ) + 1) := ⟨by omega, by omega⟩
    have hw := b.w_ge
    have lines := b.marks_pass v hk b.w.toNat (by omega)
    rw [show (if b.w.toNat = 0 then b.w else (b.w.toNat : ℤ)) = b.w by split <;> omega] at lines
    have t := (rows_pass m (by omega)).append ((b.row_edit v hj hk b.lastLine).append lines)
    rw [rowAnswersK, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_append,
      List.flatMap_singleton, ite_eq_right (by omega : m + 1 ≠ 0), Nat.cast_succ]
    exact t

def stateK := b.protectedArr v b.C b.w

theorem vector_pass (v₀ : Vector) : Passage b (b.stateK v₀) (thresholdProg.ops b v)
    (b.stateK v) (b.rowAnswersK v b.C.toNat) := by
  have hr := b.rows_pass v b.C.toNat b.toNat_le
  have := b.cp
  rw [show (if b.C.toNat = 0 then b.C else (b.C.toNat : ℤ)) = b.C by split <;> omega] at hr
  exact (b.vector_edit v₀ v).append hr

theorem rows_decode :
    thresholdProg.read b (b.rowAnswersK v b.C.toNat) = b.answers v b.C.toNat := by
  refine List.map_congr_left (fun i hi => ?_)
  have hi := List.mem_range.mp hi
  have hj : b.row ((i : ℤ) + 1) := ⟨by omega, by omega⟩
  have hw := b.w_ge
  have hit {ℓ : ℤ} (hg : b.group ℓ) :
      lis (b.protectedArr v (i + 1) ℓ) < b.level ↔ b.hit v (i + 1) ℓ := by
    rcases b.protected_score v hj hg with ⟨h, e⟩ | ⟨h, e⟩
    · exact iff_of_true (by rw [e, level]; omega) h
    · exact iff_of_false (by rw [e]; omega) h
  change (((b.rowAnswersK v b.C.toNat).drop (i * b.w.toNat)).take b.w.toNat).any
    (fun r => decide (r < b.level)) = _
  rw [rowAnswersK, piece _ b.w.toNat (fun _ => by simp [markAnswers]) _ _ hi]
  apply Bool.eq_iff_iff.mpr
  rw [b.bitAnswer_iff, b.product_iff v hj]
  simp only [markAnswers, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, h⟩
    have hg : b.group ((l : ℤ) + 1) := ⟨by omega, by omega⟩
    exact ⟨_, hg, (b.parity v hj hg).mp ((hit hg).mp h)⟩
  · rintro ⟨ℓ, hg, h⟩
    have he : ((ℓ - 1).toNat : ℤ) + 1 = ℓ := by have := hg.1; omega
    refine ⟨(ℓ - 1).toNat, by have := hg.1; have := hg.2; omega, ?_⟩
    rw [he]
    exact (hit hg).mpr ((b.parity v hj hg).mpr h)

theorem stateK_len : (b.stateK v).length = b.totalN := b.protected_len v b.last b.lastLine

theorem level_le : b.level ≤ b.totalN := by unfold level totalN; omega

theorem stream_path : ∀ (vs : List Vector) (v₀ : Vector),
    Threshold.Path (Fits b) (b.stateK v₀) (asg (thresholdProg.all b vs))
  | [], v₀ => b.fits_protected v₀ b.last b.lastLine
  | v :: vs, v₀ => by
    have e : thresholdProg.all b (v :: vs) =
        thresholdProg.ops b v ++ thresholdProg.all b vs := List.flatMap_cons
    rw [e, asg_append]
    refine (b.vector_pass v v₀).path.append ?_
    rw [asg_fill, (b.vector_pass v v₀).last]
    exact stream_path vs v

theorem path_lengths {a : List ℤ} {ws : Writes} (h : Threshold.Path (Fits b) a ws) :
    ∀ l ∈ lis a :: lengthsA a ws, l = b.height ∨ l = b.level := by
  induction ws generalizing a with
  | nil => simpa [lengthsA, Fits] using h.start
  | cons p ws ih =>
    obtain ⟨i, y⟩ := p
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h.start
    · exact ih h.2 l hl

/-- The extra assignment during the build also stays inside the promise. -/
theorem threshold_promise (vs : List Vector) :
    TwoLengths b.level (thresholdProg.init b)
      (asg₀ (thresholdProg.init b) (thresholdProg.all b vs)) := by
  have he : thresholdProg.init b = b.stateK zeros := rfl
  have hn := b.stateK_len zeros
  have hu := b.level_le
  have hp : b.stateK zeros ≠ [] := List.length_pos_iff.mp (by rw [hn]; unfold totalN; omega)
  rw [he]
  refine ⟨Nat.succ_pos _, by omega, b.path_lengths ?_⟩
  rw [asg₀, Threshold.Path, set_head hp]
  exact ⟨b.fits_protected zeros b.last b.lastLine, b.stream_path vs zeros⟩

end Block
end RangeLIS.Lower.Whole
