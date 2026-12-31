import RangeLIS.PaperText.GFileRun

/-!
# `lem:file` (a section of an earlier version of the text) for the program of the text, `buildT` and `assignT`

Slots `1..X` and positions `1..n`, as in the text; the programs count both from 0 (`E.ev`, `E.cont`, `E.low` translate).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.E (Ev Cont SortedFile All arr arrAfter ev cont low length_arr IsHeight)

/-- **`lem:file`**: "There is a deterministic file with `X ≤ 12n` slots with the following properties. It is built in `Õ(n)` time. An assignment is carried out by a sequence of events. After each event the occupied slots contain different positions, sorted by their present
keys; a key changes only while its position is in no slot. Between two assignments all positions are in the file. For every `t` the first `t` assignments need `Õ(t)` time and events together. A single one needs at most `4X` events."

`as` are any `t` assignments, so they are every prefix of a sequence; `F` is the file after them and `A'` the array.  `cont F.slots` says what is in each slot.  The events of the next assignment are `v₁` and then `v₂`: after `v₁` its position is in no slot; until then its
key is the old one, from then on the new one.  All steps are those of the counted programs `buildT`, `assignT` (`GFileDefs.lean`).

From the proof in the text, also stated here: `h ≥ 1` is the least integer with `2^h Lg > n`, and `X = 2^{h+1} Lg`; what is stored (the slots, the array, the numbers of the nodes) and that a leaf with `k` elements has them in its first `k` slots (`Stands`), with at most
`58n` words; the time of a single assignment, `Õ(n)` (a section of an earlier version of the text, "Space").  And `assignM M`: no access outside of an array (`GFileMem.lean`). -/
theorem lem_file_T {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) :
    ∃ h X, IsHeight n h ∧ X = 2 ^ (h + 1) * lg n ∧ n ≤ X ∧ X ≤ 12 * n ∧ (buildT (arr n A)).cost ≤ 200 * n * lg n ∧
      ∀ as : List (ℕ × ℤ), (∀ a ∈ as, 1 ≤ a.1 ∧ a.1 ≤ n) →
        let F := fileRunT (buildT (arr n A)).val (as.map low)
        let A' := arrAfter A as
        (SortedFile n X A' (cont F.slots) ∧ All n (cont F.slots)) ∧
        (F.keys = (arr n A').toArray ∧ F.own.size = X ∧ F.tree.num = n ∧ Stands (2 * lg n) F.own h 0 F.tree ∧ F.cells ≤ 58 * n) ∧
        fileCostT (buildT (arr n A)).val (as.map low) ≤ 1200 * lg n ^ 2 * as.length ∧
        (eventsT (buildT (arr n A)).val (as.map low)).length ≤ 20 * lg n ^ 2 * as.length ∧
        ∀ (p : ℕ) (y : ℤ), 1 ≤ p → p ≤ n → let R := assignT F (p - 1) y
          (R.val.2.map ev).length ≤ 4 * X ∧ R.cost ≤ 1640 * n * lg n ^ 2 ∧ (∀ M : Mem, M.Ok → assignM M F (p - 1) y = R) ∧
          Ev.run (cont F.slots) (R.val.2.map ev) = cont R.val.1.slots ∧
          (∀ x v z, R.val.2.map ev = x ++ v :: z → v.Ok n X (Ev.run (cont F.slots) x)) ∧
          ∃ v₁ v₂, R.val.2.map ev = v₁ ++ v₂ ∧ (∀ j, Ev.run (cont F.slots) v₁ j ≠ some p) ∧ (∀ x z, v₁ = x ++ z → SortedFile n X A' (Ev.run (cont F.slots) x)) ∧
            ∀ x z, v₂ = x ++ z → SortedFile n X (Function.update A' p y) (Ev.run (cont F.slots) (v₁ ++ x)) := by
  have build := buildT_spec (arr n A)
  have build0 := (buildS_spec (arr n A)).1
  rw [length_arr] at build
  have eX : slotN n = 2 ^ (slotH n + 1) * lg n := by unfold slotN slotS; rw [pow_succ]; ring
  have big : n ≤ slotN n := by
    have h1 := build0.length_slots
    have h2 := build0.holds.1.length_eq
    rw [length_arr] at h1
    rw [length_arr, List.length_range] at h2
    have h3 : (owners (buildS (arr n A)).val.slots).length ≤ (buildS (arr n A)).val.slots.length := List.length_filterMap_le ..
    omega
  refine ⟨slotH n, slotN n, E.slotH_isHeight n, eX, big, slotN_le' hn, build.2.trans (Nat.mul_le_mul_right _ (by omega)), fun as has => ?_⟩
  intro F A'
  have has' : ∀ a ∈ as.map low, a.1 < (arr n A).length := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [length_arr]; simp only [low]; have := has b hb; omega
  set G := fileRun (buildS (arr n A)).val (as.map low) with hG
  have eF : F = thin G := by change fileRunT _ _ = _; rw [(buildT_eq _).1]; exact (runT_eq _ build0 has').1
  have inv : FileInv (arr n A') G := by rw [E.arr_run as A fun a ha => (has a ha).1]; exact (file_run (arr n A) _ has').1
  have st := FileInvT.stands ⟨G, eF, inv⟩
  have cells := file_cells_T ⟨G, eF, inv⟩
  have cost := file_cost_T (arr n A) _ has'
  have phases := file_phases_T (arr n A) _ has'
  rw [List.length_map, length_arr, Nat.mul_comm] at cost phases
  rw [length_arr] at st cells
  have len : G.slots.length = slotN n := by rw [inv.length_slots, length_arr]
  have pr : Proper n G.slots := by
    refine ⟨inv.holds.1.nodup_iff.2 List.nodup_range, fun p hp => ?_⟩
    have := List.mem_range.1 (inv.holds.1.subset hp)
    rwa [length_arr] at this
  have eS : F.slots = G.slots := by rw [eF]; rfl
  refine ⟨by rw [eS]; exact ⟨E.sorted_cont len pr (.of_owners inv.holds.2), E.all_cont inv.holds⟩, ⟨st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ?_, by omega⟩, cost, phases, fun p y p1 p2 => ?_⟩
  · have := st.2.2.2.2.2.2
    rw [st.1, st.2.1] at this; exact this
  intro R
  have hp : p - 1 < (arr n A').length := by rw [length_arr]; omega
  obtain ⟨t1, -⟩ := assignT_eq inv hp y
  have t0 : R.val = (thin (assignS G (p - 1) y).val.1, (assignS G (p - 1) y).val.2) := by change (assignT F _ _).val = _; rw [eF]; exact t1
  have once := file_once_T ⟨G, eF, inv⟩ hp y
  rw [length_arr] at once
  rw [eS, t0]
  set Q := (assignS G (p - 1) y).val with hQ
  obtain ⟨s1, s2, s3⟩ := assignS_spec inv hp y
  rw [length_arr] at s2
  obtain ⟨z₁, z₂, e, no, st1, st2⟩ := E.assign_sorted inv hp y
  rw [← hQ] at s2 s3 e
  have legal : ∀ x z, Q.2 = x ++ z → Legal n G.slots x := fun x z q => by rw [q] at s2; exact (E.Legal.left s2).1
  have proper : ∀ x z, Q.2 = x ++ z → Proper n (after G.slots x) := fun x z q => by
    have := (legal x z q).proper pr x.length
    rwa [List.take_length] at this
  refine ⟨?_, once, fun M hM => ?_, ?_, fun x v z q => ?_, z₁.map ev, z₂.map ev, by rw [← List.map_append]; exact congrArg _ e, fun j q => ?_, fun x z q => ?_, fun x z q => ?_⟩
  · have := (assignS_phases inv hp y).1
    rw [length_arr, ← hQ] at this
    rw [List.length_map]; exact this.trans (Nat.mul_le_mul_left 4 big)
  · change assignM M F _ _ = assignT F _ _
    rw [eF]; exact assign_mem hM inv hp y
  · rw [← E.cont_after _ _ s2]; exact congrArg _ s3
  · obtain ⟨x', w, q1, rfl, q2⟩ := List.map_eq_append_iff.1 q
    obtain ⟨v', z', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 q2
    rw [← E.cont_after _ _ (legal x' _ q1)]
    dsimp only at q1
    rw [q1] at s2
    exact E.ok_ev (by rw [E.length_after, len]) (E.Legal.left s2).2.1 (proper x' _ q1)
  · rw [← E.cont_after _ _ (legal z₁ z₂ e)] at q
    obtain ⟨i, p', -, e2, g⟩ := E.cont_some.1 q
    exact no (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? g, by simp only [id]; congr 1; omega⟩)
  · obtain ⟨x', w, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 q
    have e' : Q.2 = x' ++ (w ++ z₂) := by rw [← List.append_assoc]; exact e
    rw [← E.cont_after _ _ (legal x' _ e')]
    exact E.sorted_cont (by rw [E.length_after, len]) (proper x' _ e') (st1 x' w rfl)
  · obtain ⟨x', w, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 q
    have e' : Q.2 = (z₁ ++ x') ++ w := by rw [List.append_assoc]; exact e
    rw [← List.map_append, ← E.cont_after _ _ (legal _ _ e')]
    refine E.sorted_cont (by rw [E.length_after, len]) (proper _ _ e') ?_
    rw [E.arr_update p1]; exact st2 x' w rfl

end RangeLIS.PaperText.Below.TextFile
