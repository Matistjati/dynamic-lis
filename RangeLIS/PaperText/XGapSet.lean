import RangeLIS.PaperText.XGapLayDefs
import RangeLIS.PaperText.XGapBot
import RangeLIS.GapTT

/-!
# A new content for one place, without moving anything

For `XGapLay.lean`: `decode` undoes `code`; `setLay` changes one element of the tree and one slot, and leaves all numbers in the nodes (`setLay_spec`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap SqrtIndel

variable {s : ℕ}

/-! ### The code -/

theorem decode_code (c : Option ℤ) : decode (code c) = c := by
  cases c with
  | none => rfl
  | some v =>
    by_cases h : 0 ≤ v
    · rw [show code (some v) = v + 1 from ite_eq_left h, decode, ite_eq_right (by omega), ite_eq_left (by omega), Int.add_sub_cancel]
    · rw [show code (some v) = v from ite_eq_right h, decode, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem vals_cell (S : Arr) : vals (S.map cell) = (vals S).filterMap decode := by
  rw [vals, vals, List.filterMap_map, List.filterMap_filterMap]
  exact List.filterMap_congr fun c _ => by cases c <;> rfl

theorem decode_codes (xs : Arr) : (xs.map code).filterMap decode = vals xs := by
  rw [List.filterMap_map, vals]
  exact List.filterMap_congr fun c _ => decode_code c

theorem mem_vals {a : Arr} {v : ℤ} : v ∈ vals a ↔ some v ∈ a := by simp [vals]

/-! ### A new content for one place -/

theorem setL_spec (y : ℤ) : ∀ (i : ℕ) (l : List ℤ), (setL y i l).val = l.set i y ∧ (setL y i l).cost ≤ l.length + 1
  | _, [] => by simp [setL]
  | 0, _ :: l => by simp [setL]
  | i + 1, z :: l => by
    obtain ⟨h1, h2⟩ := setL_spec y i l
    simp only [setL, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, List.set_cons_succ, List.length_cons, true_and]
    omega

theorem setLay_spec (y : ℤ) : ∀ {t : Lay} {j : ℕ} (off i : ℕ), Good s j t → i < t.cnt →
    let R := setLay s y (2 ^ j) off i t
    Good s j R.val.1 ∧ elems R.val.1 = (elems t).set i y ∧ R.val.1.cnt = t.cnt ∧ Turns off (slots s t) (slots s R.val.1) [(R.val.2, some y)] ∧
      pot s j R.val.1 = pot s j t ∧ R.cost ≤ s + j + 2
  | .leaf m xs, 0, off, i, hg, hi => by
    have hm : m = xs.length := hg.1
    have hi' : i < xs.length := hm ▸ hi
    have hs : m ≤ s := hg.2
    obtain ⟨b1, b2⟩ := setL_spec y i xs
    simp only [setLay, val_bind, val_pure, cost_bind, cost_tick, cost_pure, b1]
    refine ⟨⟨by rw [List.length_set]; exact hm, hs⟩, rfl, rfl, ?_, rfl, by omega⟩
    refine ⟨(xs.take i).map some, [some xs[i]], [some y], (xs.drop (i + 1)).map some ++ List.replicate (s - xs.length) none, ?_, ?_, rfl, ?_⟩
    · have e : xs.take i ++ xs[i] :: xs.drop (i + 1) = xs := by rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
      conv_lhs => rw [slots, leafCells, ← e]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [e]
    · rw [slots, leafCells, List.set_eq_take_append_cons_drop, ite_eq_left hi']
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_take, List.length_drop]
      rw [show min i xs.length + (xs.length - (i + 1) + 1) = xs.length by omega]
    · simp only [wr, List.length_map, List.length_take]
      rw [show min i xs.length = i by omega]
  | .node m l r, j + 1, off, i, hg, hi => by
    have hm : m = l.cnt + r.cnt := hg.1
    have hi' : i < m := hi
    have hll := hg.2.2.1.cnt_eq
    simp only [setLay, half_pow]
    by_cases h1 : i < l.cnt
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setLay_spec y off i hg.2.2.1 h1
      simp only [h1, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨by rw [a3]; exact hm, hg.2.1, a1, hg.2.2.2⟩, ?_, rfl, a4.left _, ?_, by omega⟩
      · rw [elems, elems, a2, List.set_append_left _ _ (by omega)]
      · simp only [pot, a3, a5]
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setLay_spec y (off + s * 2 ^ j) (i - l.cnt) hg.2.2.2 (by omega)
      simp only [h1, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨by rw [a3]; exact hm, hg.2.1, hg.2.2.1, a1⟩, ?_, rfl, ?_, ?_, by omega⟩
      · rw [elems, elems, a2, List.set_append_right _ _ (by omega), hll]
      · refine Turns.right _ ?_
        rwa [hg.2.2.1.length_slots]
      · simp only [pot, a3, a5]
  | .leaf .., j + 1, _, _, h, _ => h.elim
  | .node .., 0, _, _, h, _ => h.elim

end RangeLIS.PaperText.XGap
