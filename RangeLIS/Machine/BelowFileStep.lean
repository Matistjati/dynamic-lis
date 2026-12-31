import RangeLIS.Machine.BelowFileGap
import RangeLIS.BelowHalf.SizeMain

/-!
# The conditions of the file, 2: one assignment

**`assign_file_safe`**: if the file is right for an array of `n ≥ 1` numbers (`FileInv`) and all numbers up to `27 n` fit, the conditions of `assignS` hold, for every index and every value. Values are only compared and copied, so
nothing is asked of them.

* `Kept n F`: what the proof needs of the file: at most `n` in every count, at most `n` elements, `s w ≤ 12 n`, `s ≤ 12 n`. `kept_of`: a right file has it. `Kept.rewrite`: a deletion keeps it.
* `rank_safe`, `rewrite_safe`: the search for a key; one insertion or deletion with its phases.

What this does NOT say: that the file is right after an assignment (`assignS_spec`, `FileStep.lean`), or anything about the building of the file (`buildS`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowFile

open RangeLIS.Steps RangeLIS.Gap RangeLIS.BelowHalf

variable {σ : Setting} {Z n : ℕ}

/-- What is needed of the file, for `n` cells. -/
structure Kept (n : ℕ) (F : File) : Prop where
  few : Few n F.gap.lay
  size : (elems F.gap.lay).length ≤ n
  slots : F.gap.s * F.gap.w ≤ 12 * n
  leaf : F.gap.s ≤ 12 * n

theorem few_of : ∀ {t : Lay}, Frame.LayIn n t → Few n t
  | .leaf .., h => h.1
  | .node .., h => ⟨h.1, few_of h.2.1, few_of h.2.2⟩

/-- **A right file.** -/
theorem kept_of {A : List ℤ} {F : File} (hA : 1 ≤ A.length) (h : FileInv A F) : Kept A.length F := by
  have z := Frame.file_size hA h
  obtain ⟨ks, k, -⟩ := h
  refine ⟨few_of z.tree, by rw [k.gap.elems_eq]; exact k.gap.len, ?_, z.params.2.1⟩
  rw [k.gap.s_eq, k.gap.w_eq]
  exact slotN_le' hA

theorem Kept.keys {F : File} (h : Kept n F) (own : Array (Option ℕ)) (ks : Array ℤ) : Kept n ⟨F.gap, own, ks⟩ := ⟨h.few, h.size, h.slots, h.leaf⟩

/-- **After a deletion.** -/
theorem Kept.rewrite {F : File} (h : Kept n F) (k : ℕ) : Kept n (rewriteS F (.del k)).val.1 := by
  have e : (rewriteS F (.del k)).val.1.gap = (gapStep F.gap (.del k)).val.1 := rfl
  have d := del_few F.gap.s F.gap.lay F.gap.w 0 k h.few
  have g : (gapStep F.gap (.del k)).val.1 = F.gap ∨ (gapStep F.gap (.del k)).val.1 = ⟨F.gap.n, F.gap.s, F.gap.H, F.gap.w, (delLay F.gap.s F.gap.w 0 k F.gap.lay).val.1⟩ := by
    simp only [gapStep, val_bind, val_ite]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [← e] at g
  rcases g with g | g
  · exact ⟨g ▸ h.few, g ▸ h.size, g ▸ h.slots, g ▸ h.leaf⟩
  · exact ⟨by rw [g]; exact d.1, by rw [g]; exact d.2.trans h.size, by rw [g]; exact h.slots, by rw [g]; exact h.leaf⟩

/-! ### Phases: no number is made -/

theorem fills_safe (own : Array (Option ℕ)) (ws : Moves) (acc : List Phase) : C.RangeLIS.BelowHalf.fillsS.Safe σ own ws acc :=
  ⟨fun _ _ _ => True, trivial, fun _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩⟩

theorem clears_safe (own : Array (Option ℕ)) (ws : Moves) (acc : List Phase) : C.RangeLIS.BelowHalf.clearsS.Safe σ own ws acc :=
  ⟨fun _ _ _ => True, trivial, fun _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩⟩

theorem own_safe (own : Array (Option ℕ)) (ws : Moves) : C.RangeLIS.BelowHalf.ownS.Safe σ own ws :=
  ⟨fun _ _ => True, trivial, fun _ _ _ => ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩⟩

/-! ### Search and change -/

section
variable (small : ∀ m : ℕ, m ≤ Z → σ.fits m = true)
include small

/-- Binary search in the numbers below `c`. -/
theorem search_safe {P : ℕ → Steps Bool} {D : ℕ → Prop} {c : ℕ} (hZ : 2 * c ≤ Z) (hD : ∀ m < c, D m) : C.RangeLIS.TreeAlg.searchS.Safe σ P 0 c D := by
  refine ⟨fun _ hi => hi ≤ c, le_rfl, fun lo hi h => ⟨fun _ => small _ (by omega), fun _ => hD _ (by omega), fun _ => by omega, fun _ => small _ (by omega), fun _ _ _ _ => h, fun _ _ _ _ => small _ (by omega),
    fun _ _ _ _ => small _ (by omega)⟩⟩

/-- **The rank of a key.** -/
theorem rank_safe {F : File} (h : Kept n F) (hZ : 14 * n ≤ Z) (v : ℤ) (p : ℕ) : C.RangeLIS.BelowHalf.rankS.Safe σ F v p := by
  have c := h.few.cnt; have s := h.slots
  exact search_safe small (by omega) fun m hm => find_safe small (by omega)

/-- **One insertion or deletion.** -/
theorem rewrite_safe {F : File} (h : Kept n F) (hZ : 27 * n ≤ Z) (hn : 1 ≤ n) (o : SqrtIndel.Op) : C.RangeLIS.BelowHalf.rewriteS.Safe σ F o := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨⟨fun i y _ _ => ins_safe small a (by omega), fun i _ _ => del_safe small (by omega)⟩, fun _ _ => fills_safe _ _ _, fun _ _ _ _ => clears_safe _ _ _, fun _ _ => own_safe _ _⟩

/-- **One assignment.** -/
theorem assign_file_safe {A : List ℤ} (hA : 1 ≤ A.length) (hZ : 27 * A.length ≤ Z) {F : File} (h : FileInv A F) (x : ℕ) (v : ℤ) : C.RangeLIS.BelowHalf.assignS.Safe σ F x v := by
  have k := kept_of hA h
  refine ⟨rank_safe small k (by omega) _ _, fun _ _ => rewrite_safe small k hZ hA _, ?_, ?_⟩
  · rintro r - _ rfl ks -
    exact rank_safe small ((k.rewrite r).keys _ ks) (by omega) _ _
  · rintro r - _ rfl ks - _ -
    exact rewrite_safe small ((k.rewrite r).keys _ ks) hZ hA _

end

end RangeLIS.Machine.BelowFile
