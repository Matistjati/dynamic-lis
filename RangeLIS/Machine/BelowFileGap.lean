import RangeLIS.Machine.BelowTop

/-!
# The conditions of the file, 1: the slots

The programs of `GapDefs.lean` (elements in slots with gaps, under a tree) compute only with offsets of slots, counts of elements and the sizes `s`, `w`. If all numbers up to `Z` fit, their conditions follow from one inequality,
`off + s * w + …  ≤ Z`; the shape of the tree is not needed. `Few c t`: the counts in the tree `t` are at most `c`.

* `find_safe`: the slot of an element. `ins_safe`, `del_safe`: one insertion, one deletion. `write_safe`, `spread_safe`: slots are written again.
* `del_few`: a deletion keeps `Few`, and makes no element.

What this does NOT say: that the programs do what they should (`GapLay.lean`, `GapRun.lean`), or that the tree of a real file has small counts.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowFile

open RangeLIS.Steps RangeLIS.Gap
open RangeLIS.SqrtIndel (insL delL)

variable {σ : Setting} {Z : ℕ}

/-- Half of the leaves need at most half of the slots. -/
theorem half (s w : ℕ) : s * (w / 2) + s * (w / 2) ≤ s * w := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

/-- The counts of a tree are at most `c`. -/
def Few (c : ℕ) : Lay → Prop
  | .leaf m _ => m ≤ c
  | .node m l r => m ≤ c ∧ Few c l ∧ Few c r

theorem Few.cnt {c : ℕ} : ∀ {t : Lay}, Few c t → t.cnt ≤ c
  | .leaf .., h => h
  | .node .., h => h.1

theorem insL_length (y : ℤ) : ∀ (i : ℕ) (l : List ℤ), (insL y i l).val.length ≤ l.length + 1
  | _, [] => by cases ‹ℕ› <;> simp [insL]
  | 0, z :: l => by simp [insL]
  | i + 1, z :: l => by have := insL_length y i l; simp only [insL, val_bind, val_pure, List.length_cons]; omega

theorem delL_length : ∀ (i : ℕ) (l : List ℤ), (delL i l).val.2.length ≤ l.length
  | _, [] => by cases ‹ℕ› <;> simp [delL]
  | 0, z :: l => by simp [delL]
  | i + 1, z :: l => by have := delL_length i l; simp only [delL, val_bind, val_pure, List.length_cons]; omega

theorem flat_val : ∀ (t : Lay) (acc : List ℤ), (flatLay t acc).val = elems t ++ acc
  | .leaf _ xs, acc => by simp [flatLay, elems]
  | .node _ l r, acc => by simp only [flatLay, val_bind]; rw [flat_val l, flat_val r, elems, List.append_assoc]

theorem mk_elems : ∀ (j m : ℕ) (xs : List ℤ), elems (mkLay j m xs).val.1 ++ (mkLay j m xs).val.2 = xs
  | 0, m, xs => by simp [mkLay, elems]
  | j + 1, m, xs => by
    simp only [mkLay, val_bind, val_pure, elems, List.append_assoc]
    rw [mk_elems j, mk_elems j]

/-! ### Writing slots -/

section
variable (small : ∀ m : ℕ, m ≤ Z → σ.fits m = true)
include small

theorem blank_safe {off k : ℕ} {acc : Moves} (h : off + k ≤ Z) : C.RangeLIS.Gap.blankS.Safe σ off k acc :=
  ⟨fun a k _ => a + k ≤ Z, h, fun a k _ h => ⟨fun x e => by omega, fun x e => small _ (by omega)⟩⟩

theorem leaf_safe {off k : ℕ} {xs : List ℤ} {acc : Moves} (h : off + k + xs.length ≤ Z) : C.RangeLIS.Gap.leafS.Safe σ off k xs acc := by
  refine ⟨fun a k xs _ => a + k + xs.length ≤ Z, h, fun a k xs acc h => ⟨fun _ => blank_safe small (by omega), ?_, ?_⟩⟩
  · rintro x l rfl; rw [List.length_cons] at h; omega
  · rintro x l rfl; rw [List.length_cons] at h; exact small _ (by omega)

theorem write_safe {s w off : ℕ} {t : Lay} {acc : Moves} (h : off + s * w + s + (elems t).length ≤ Z) : C.RangeLIS.Gap.writeLay.Safe σ s w off t acc := by
  refine ⟨fun s' w off t _ => s' = s ∧ off + s * w + s + (elems t).length ≤ Z, ⟨rfl, h⟩, ?_⟩
  rintro s w off t acc ⟨rfl, h⟩
  have hf := half s w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro m xs rfl; simp only [elems] at h; exact leaf_safe small (by omega)
  all_goals rintro m l r rfl; simp only [elems, List.length_append] at h
  · exact ⟨rfl, by omega⟩
  · exact small _ (by omega)
  · exact small _ (by omega)
  · intro _ _; exact ⟨rfl, by omega⟩

theorem spread_safe {s j w off m i : ℕ} {y : ℤ} {t : Lay} (hm : m + 1 ≤ Z) (h : off + s * w + s + (elems t).length + 1 ≤ Z) : C.RangeLIS.Gap.spread.Safe σ s j w off m i y t := by
  refine ⟨small _ hm, ?_⟩
  rintro _ rfl _ rfl _ rfl
  refine write_safe small ?_
  have a := congrArg List.length (mk_elems j (m + 1) (insL y i (flatLay t []).val).val)
  have b := insL_length y i (flatLay t []).val
  rw [flat_val, List.append_nil] at a b
  rw [List.length_append] at a
  rw [flat_val, List.append_nil]
  omega

/-! ### One element -/

theorem find_safe {s w off i : ℕ} {t : Lay} (h : off + s * w + i ≤ Z) : C.RangeLIS.Gap.findLay.Safe σ s w off i t := by
  refine ⟨fun s' w off i _ => s' = s ∧ off + s * w + i ≤ Z, ⟨rfl, h⟩, ?_⟩
  rintro s w off i t ⟨rfl, h⟩
  have hf := half s w
  exact ⟨fun _ _ _ => small _ (by omega), fun _ _ _ _ _ => ⟨rfl, by omega⟩, fun _ _ _ _ _ => ⟨rfl, by omega⟩, fun _ _ _ _ _ => small _ (by omega), fun _ _ _ _ _ => small _ (by omega)⟩

theorem ins_safe {s j w off i c : ℕ} {y : ℤ} {t : Lay} (hc : Few c t) (h : off + s * w + s + (elems t).length + c + 1 ≤ Z) : C.RangeLIS.Gap.insLay.Safe σ s y j w off i t := by
  refine ⟨fun s' _ _ w off _ t => s' = s ∧ Few c t ∧ off + s * w + s + (elems t).length + c + 1 ≤ Z, ⟨rfl, hc, h⟩, ?_⟩
  rintro s y j w off i t ⟨rfl, hc, h⟩
  have hf := half s w
  have hp : w / 2 * (s - (j - 1)) ≤ s * (w / 2) := by rw [Nat.mul_comm s]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m xs rfl _ rfl
    have := insL_length y i xs
    simp only [elems] at h
    exact leaf_safe small (by omega)
  · rintro m xs rfl; have : m ≤ c := hc; exact small _ (by omega)
  all_goals
    rintro m l r rfl
    have e : (elems (.node m l r)).length = (elems l).length + (elems r).length := by simp only [elems, List.length_append]
    obtain ⟨c1, c2, c3⟩ := hc
    intros
    first
      | exact small _ (by omega)
      | exact ⟨rfl, c2, by omega⟩
      | exact ⟨rfl, c3, by omega⟩
      | exact spread_safe small (by omega) (by omega)

theorem del_safe {s w off i : ℕ} {t : Lay} (h : off + s * w + s + (elems t).length ≤ Z) : C.RangeLIS.Gap.delLay.Safe σ s w off i t := by
  refine ⟨fun s' w off _ t => s' = s ∧ off + s * w + s + (elems t).length ≤ Z, ⟨rfl, h⟩, ?_⟩
  rintro s w off i t ⟨rfl, h⟩
  have hf := half s w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro m xs rfl _ rfl
    have := delL_length i xs
    simp only [elems] at h
    exact leaf_safe small (by omega)
  all_goals
    rintro m l r rfl
    simp only [elems, List.length_append] at h
    intros
    first
      | exact small _ (by omega)
      | exact ⟨rfl, by omega⟩

end

/-- **A deletion** makes no count greater, and no element. -/
theorem del_few {c : ℕ} (s : ℕ) : ∀ (t : Lay) (w off i : ℕ), Few c t → Few c (delLay s w off i t).val.1 ∧ (elems (delLay s w off i t).val.1).length ≤ (elems t).length
  | .leaf m xs, w, off, i, h => by
    have a : m ≤ c := h
    simp only [delLay, val_bind, val_pure, elems]
    exact ⟨show m - 1 ≤ c by omega, delL_length i xs⟩
  | .node m l r, w, off, i, h => by
    have hl := del_few s l (w / 2) off i h.2.1
    have hr := del_few s r (w / 2) (off + s * (w / 2)) (i - l.cnt) h.2.2
    have a := h.1
    simp only [delLay, val_bind, val_ite]
    split_ifs
    · simp only [val_pure, elems, List.length_append]; exact ⟨⟨by omega, hl.1, h.2.2⟩, by omega⟩
    · simp only [val_pure, elems, List.length_append]; exact ⟨⟨by omega, h.2.1, hr.1⟩, by omega⟩

end RangeLIS.Machine.BelowFile
