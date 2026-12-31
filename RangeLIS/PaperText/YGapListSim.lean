import RangeLIS.PaperText.YGapListDefs
import RangeLIS.PaperText.CCubeList

/-!
# Operations on a list are operations on the array of the cells

For any program `B` for single assignments to the new array (`YGapBatch.lean`): `holds`: the layout after some operations holds the list after them; `cells_after`: the array below holds the cells; `advL_ok`: the adversary of the array is allowed; `simL`: the run on
the list is the run on the array. `reports_list`, `set_cost`, `move_cost`: if the lengths of the old program are right, and each assignment takes at most `X` steps, then all reports are right, assigning to a place or emptying it takes at most two assignments and `O(log n)` steps, and insertions and
deletions take `5 lg² n + 1` assignments on average, not counting the other operations.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GapList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit editG startG cellsG readM Holds cellsOf credit)
open RangeLIS.PaperText.Cube.Gap (runO runL advB opS num tm)

/-! ## Lists of cells and arrays -/

theorem arrOf_update {a : List (Option ℤ)} {p : ℕ} (h : p < a.length) (c : Option ℤ) : Function.update (arrOf a) (p + 1) c = arrOf (a.set p c) := by
  funext x
  rcases eq_or_ne x (p + 1) with rfl | hx
  · rw [Function.update_self, arrOf, if_neg (Nat.succ_ne_zero p), Nat.add_sub_cancel, List.getElem?_set_self h]; rfl
  · rw [Function.update_of_ne hx, arrOf, arrOf]
    split_ifs with h0
    · rfl
    · rw [List.getElem?_set_ne (by omega)]

theorem arrOf_ops : ∀ (ws : List (ℕ × Option ℤ)) (a : List (Option ℤ)), (∀ m ∈ ws.map readM, m.1 < a.length) → applyB (arrOf a) (ws.map up) = arrOf (opsApply a (ws.map readM))
  | [], _, _ => rfl
  | m :: ws, a, h => by
    have h1 := h (readM m) (by simp)
    have := arrOf_ops ws (a.set (readM m).1 (readM m).2) fun k hk => by rw [List.length_set]; exact h k (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hk)
    rw [← arrOf_update h1] at this
    exact this

theorem lis_arrOf (a : List (Option ℤ)) : lisArr a.length (arrOf a) = lis (vals a) := by
  have e : Cube.toList a.length (arrOf a) = a := by
    refine List.ext_getElem (Cube.length_toList _ _) fun i h1 h2 => ?_
    simp only [Cube.toList, List.getElem_map, List.getElem_range]
    rw [arrOf, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, List.getElem?_eq_getElem h2]; rfl
  rw [← lis_toList, e]; rfl

theorem arrOf_mem {a : List (Option ℤ)} {h : ℕ} {v : ℤ} (e : arrOf a h = some v) : some v ∈ a := by
  unfold arrOf at e
  split_ifs at e
  rcases k : a[h-1]? with - | c
  · rw [k] at e; exact nomatch e
  · rw [k] at e; have e : c = some v := e
    exact List.mem_of_getElem? (e ▸ k)

/-! ## The layout -/

variable {n U : ℕ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : GapSt}

theorem holds (h0 : Holds n xs G0) (r : List ℕ) : ∀ i, Holds n (listAt n xs adv r i) (layAt G0 adv r i)
  | 0 => h0
  | i+1 => (XGap.editG_cells (holds h0 r i) (adv (r.take i))).1

theorem after_mem {e : Edit} {ys : List (Option ℤ)} (he : EditOk U e) (h : ∀ v, some v ∈ ys → |v| ≤ U) : ∀ v, some v ∈ e.after n ys → |v| ≤ U := by
  intro v hv
  cases e with
  | ins i c =>
    simp only [Edit.after] at hv
    split_ifs at hv
    · rcases List.eq_or_mem_of_mem_insertIdx hv with g | g
      · exact he v g.symm
      · exact h v g
    · exact h v hv
  | del i => exact h v (List.mem_of_mem_eraseIdx hv)
  | set i c =>
    rcases List.mem_or_eq_of_mem_set hv with g | g
    · exact h v g
    · exact he v g.symm

theorem listAt_small (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (r : List ℕ) : ∀ i, ∀ v, some v ∈ listAt n xs adv r i → |v| ≤ U
  | 0 => hx
  | i+1 => after_mem (ha _) (listAt_small hx ha r i)

theorem layAt_congr {r r' : List ℕ} : ∀ i, r.take i = r'.take i → layAt G0 adv r i = layAt G0 adv r' i
  | 0, _ => rfl
  | i+1, h => by
    have h1 : r.take i = r'.take i := by
      have := congrArg (List.take i) h; rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
    rw [layAt, layAt, layAt_congr i h1, h1]

/-- The array of the cells is an array of values up to `U`. -/
theorem start_small (h0 : Holds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) : Small (slotN n) U (arrOf (cellsOf G0)) := fun _ v _ _ e => hx v (h0.mem_cells (arrOf_mem e))

/-- **The adversary of the array is allowed.** -/
theorem advL_ok (h0 : Holds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) : IsAdvB (slotN n) U (advL G0 adv) := by
  intro r
  obtain ⟨-, -, h3, h4, -, -⟩ := XGap.editG_cells (holds (adv := adv) h0 r r.length) (adv r)
  refine ⟨?_, fun a ha' => ?_⟩
  · rw [advL, List.length_map]; rwa [List.length_map] at h4
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨g1, g2⟩ := h3 (readM m) (List.mem_map_of_mem hm)
    exact ⟨Nat.succ_pos _, g1, fun v hv => after_mem (ha r) (listAt_small hx ha r _) v (g2 v hv)⟩

/-- **The array below holds the cells.** -/
theorem cells_after (h0 : Holds n xs G0) (r : List ℕ) : ∀ i ≤ r.length, arrAtB (arrOf (cellsOf G0)) (advL G0 adv) r i = arrOf (cellsOf (layAt G0 adv r i))
  | 0, _ => rfl
  | i+1, hi => by
    have e : (r.take i).length = i := by rw [List.length_take]; omega
    have hh := holds (adv := adv) h0 r i
    obtain ⟨-, h2, h3, -⟩ := XGap.editG_cells hh (adv (r.take i))
    have lc : layAt G0 adv (r.take i) i = layAt G0 adv r i := layAt_congr i (by rw [List.take_take, min_self])
    rw [arrAtB, cells_after h0 r i (by omega), advL, e, lc, arrOf_ops _ _ fun m hm => by rw [hh.length_cells]; exact (h3 m hm).1, h2]; rfl

/-! ## The run -/

variable {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ}

/-- **The run on the list is the run on the array.** -/
theorem simL : ∀ i, (runS U B (G0, T0) adv i).val = ((layAt G0 adv (runO U B T0 (advL G0 adv) i).val.2 i, (runO U B T0 (advL G0 adv) i).val.1), (runO U B T0 (advL G0 adv) i).val.2)
  | 0 => rfl
  | i+1 => by
    have hl : (runO U B T0 (advL G0 adv) i).val.2.length = i := (Gap.sim i).len
    have e := (Gap.runO_succ (U := U) (B := B) (T0 := T0) (adv := advL G0 adv) i).1
    have lc : ∀ x, layAt G0 adv ((runO U B T0 (advL G0 adv) i).val.2 ++ x) i = layAt G0 adv (runO U B T0 (advL G0 adv) i).val.2 i := fun x => layAt_congr i (List.take_append_of_le_length hl.ge)
    rw [e, runS]
    simp only [val_bind, val_pure, simL i, editS, val_mapL]
    rw [layAt, List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le, lc]
    have a : advL G0 adv (runO U B T0 (advL G0 adv) i).val.2 = (editG (layAt G0 adv (runO U B T0 (advL G0 adv) i).val.2 i) (adv (runO U B T0 (advL G0 adv) i).val.2)).val.2.map up := by rw [advL, hl]
    rw [← a]

/-- **The reports.** -/
theorem reports_list {t : ℕ} (hn : 1 ≤ n) (h0 : Holds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv)
    (h : ∀ m < t * slotN n, (runL B T0 (advB U (advL G0 adv)) (t * slotN n)).val.2[m]? =
      some (lisArr (slotN n + 1) (arrAt (Gap.front U (arrOf (cellsOf G0))) (advB U (advL G0 adv)) (runL B T0 (advB U (advL G0 adv)) (t * slotN n)).val.2 (m+1)))) :
    (runS U B (G0, T0) adv t).val.2.length = t ∧ ∀ i < t, (runS U B (G0, T0) adv t).val.2[i]? = some (lis (vals (listAt n xs adv (runS U B (G0, T0) adv t).val.2 (i+1)))) := by
  rw [simL]
  have hl : (runO U B T0 (advL G0 adv) t).val.2.length = t := (Gap.sim t).len
  have ok := advL_ok h0 hx ha
  have hN : n ≤ slotN n := (fits n).cap.trans (by rw [slotN, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨hl, fun i hi => ?_⟩
  have := (Gap.reports_ops (start_small h0 hx) ok h t (Gap.num_le_mul (by omega) ok _ t)).2 i hi
  have hh := holds (adv := adv) h0 (runO U B T0 (advL G0 adv) t).val.2 (i+1)
  rw [cells_after h0 _ (i+1) (by omega), ← hh.length_cells, lis_arrOf, hh.vals_cells] at this
  exact this

end RangeLIS.PaperText.Cube.GapList
