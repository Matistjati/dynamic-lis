import RangeLIS.PaperText.EFileList

/-!
# `E*.lean`, part 28: `lem:file` (a section of an earlier version of the text), in the coordinates of the text

Slots `1..X`, positions `1..n`. The library counts both from 0: `ev` and `cont` are the translation.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)

/-- "An *event* empties one slot or fills one empty slot": the slot, its position, and whether it is filled -/
structure Ev where
  slot : ℕ
  pos : ℕ
  fill : Bool

/-- what the slots contain: slot `↦` position -/
abbrev Cont := ℕ → Option ℕ

def Ev.act (c : Cont) (v : Ev) : Cont := Function.update c v.slot (if v.fill then some v.pos else none)

/-- the event can be done: it empties a slot that has this position, or fills an empty slot with a position -/
def Ev.Ok (n X : ℕ) (c : Cont) (v : Ev) : Prop := (1 ≤ v.slot ∧ v.slot ≤ X) ∧ (1 ≤ v.pos ∧ v.pos ≤ n) ∧ if v.fill then c v.slot = none else c v.slot = some v.pos

/-- the slots after some events -/
def Ev.run (c : Cont) (vs : List Ev) : Cont := vs.foldl Ev.act c

/-- the key `(A[h], -h)` is less than the key of `h'` -/
def KeyLess (A : ℕ → ℤ) (h h' : ℕ) : Prop := A h < A h' ∨ (A h = A h' ∧ h' < h)

/-- "the occupied slots contain different positions, sorted by their present keys" -/
def SortedFile (n X : ℕ) (A : ℕ → ℤ) (c : Cont) : Prop :=
  (∀ j h, c j = some h → (1 ≤ j ∧ j ≤ X) ∧ 1 ≤ h ∧ h ≤ n) ∧ ∀ j j' h h', j < j' → c j = some h → c j' = some h' → h ≠ h' ∧ KeyLess A h h'

/-- all positions are in the file -/
def All (n : ℕ) (c : Cont) : Prop := ∀ h, 1 ≤ h → h ≤ n → ∃ j, c j = some h

/-- the array `A[1..n]` as a list -/
def arr (n : ℕ) (A : ℕ → ℤ) : List ℤ := (List.range n).map fun i => A (i + 1)

/-- the array after the assignments `as` (position, value) -/
def arrAfter (A : ℕ → ℤ) (as : List (ℕ × ℤ)) : ℕ → ℤ := as.foldl (fun A a => Function.update A a.1 a.2) A

def ev (z : Phase) : Ev := ⟨z.slot + 1, z.idx + 1, z.fill⟩
def cont (f : BelowHalf.Slots) : Cont
  | 0 => none
  | j + 1 => (f.getD j none).map (· + 1)
/-- an assignment in the numbers of the library -/
def low (a : ℕ × ℤ) : ℕ × ℤ := (a.1 - 1, a.2)

variable {n : ℕ} {A : ℕ → ℤ}

theorem length_arr : (arr n A).length = n := by simp [arr]
theorem getD_arr {i : ℕ} (h : i < n) : (arr n A).getD i 0 = A (i + 1) := by simp [arr, h]

theorem arr_update {p : ℕ} (hp : 1 ≤ p) (v : ℤ) : arr n (Function.update A p v) = (arr n A).set (p - 1) v := by
  refine List.ext_getElem (by simp [arr]) fun i h1 h2 => ?_
  rw [List.getElem_set]
  simp only [arr, List.getElem_map, List.getElem_range, Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem arr_run : ∀ (as : List (ℕ × ℤ)) (A : ℕ → ℤ), (∀ a ∈ as, 1 ≤ a.1) → arr n (arrAfter A as) = arrayRun (arr n A) (as.map low)
  | [], _, _ => rfl
  | a :: as, A, h => by
    change arr n (arrAfter (Function.update A a.1 a.2) as) = arrayRun ((arr n A).set (a.1 - 1) a.2) (as.map low)
    rw [arr_run as _ fun b hb => h b (by simp [hb]), arr_update (h a (by simp))]

theorem cont_some {f : BelowHalf.Slots} {j h : ℕ} : cont f j = some h ↔ ∃ i p, j = i + 1 ∧ h = p + 1 ∧ f[i]? = some (some p) := by
  cases j with
  | zero => simp [cont]
  | succ i =>
    simp only [cont, List.getD_eq_getElem?_getD, Option.map_eq_some_iff]
    constructor
    · rintro ⟨p, e, rfl⟩
      refine ⟨i, p, rfl, rfl, ?_⟩
      cases g : f[i]? with
      | none => rw [g] at e; simp at e
      | some c => rw [g] at e; simpa using e
    · rintro ⟨i', p, e, rfl, g⟩
      obtain rfl : i' = i := by omega
      exact ⟨p, by rw [g]; rfl, rfl⟩

/-- one event is one phase -/
theorem cont_act {f : BelowHalf.Slots} {z : Phase} (h : z.slot < f.length) : cont (Phase.act f z) = Ev.act (cont f) (ev z) := by
  obtain ⟨k, q, b⟩ := z
  funext j
  rw [Ev.act, Function.update_apply]
  cases j with
  | zero => rw [ite_eq_right (by simp [ev])]; rfl
  | succ i =>
    change k < f.length at h
    simp only [cont, Phase.act, ev, List.getD_eq_getElem?_getD, List.getElem?_set, Nat.add_right_cancel_iff]
    by_cases e : k = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left h, ite_eq_left rfl]
      cases b <;> rfl
    · rw [ite_eq_right e, ite_eq_right fun q => e q.symm]

theorem ok_lt {f : BelowHalf.Slots} {z : Phase} (h : z.Ok n f) : z.slot < f.length := by
  unfold Phase.Ok at h
  split_ifs at h
  · exact (List.getElem?_eq_some_iff.1 h.1).1
  · exact (List.getElem?_eq_some_iff.1 h).1

theorem length_after (f : BelowHalf.Slots) (zs : List Phase) : (after f zs).length = f.length := by
  induction zs generalizing f with
  | nil => rfl
  | cons z zs ih => exact (ih _).trans (List.length_set ..)

theorem cont_after : ∀ (zs : List Phase) (f : BelowHalf.Slots), Legal n f zs → cont (after f zs) = Ev.run (cont f) (zs.map ev)
  | [], _, _ => rfl
  | z :: zs, f, h => by
    change cont (after (Phase.act f z) zs) = Ev.run (Ev.act (cont f) (ev z)) (zs.map ev)
    rw [cont_after zs _ h.2, cont_act (ok_lt h.1)]

theorem ok_ev {X : ℕ} {f : BelowHalf.Slots} {z : Phase} (hX : f.length = X) (h : z.Ok n f) (pr : Proper n f) : (ev z).Ok n X (cont f) := by
  have lt := ok_lt h
  unfold Phase.Ok at h
  refine ⟨⟨Nat.le_add_left .., by simp only [ev]; omega⟩, ?_⟩
  simp only [ev, cont, List.getD_eq_getElem?_getD]
  by_cases c : z.fill = true
  · rw [ite_eq_left c] at h
    rw [ite_eq_left c, h.1]
    exact ⟨⟨by omega, by omega⟩, rfl⟩
  · rw [ite_eq_right c] at h
    rw [ite_eq_right c, h]
    have := pr.2 z.idx (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? h, rfl⟩)
    exact ⟨⟨by omega, by omega⟩, rfl⟩

theorem sorted_cont {X : ℕ} {f : BelowHalf.Slots} (hX : f.length = X) (pr : Proper n f) (s : SortedL (arr n A) f) : SortedFile n X A (cont f) := by
  have lt : ∀ {i p : ℕ}, f[i]? = some (some p) → p < n := fun h => pr.2 _ (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? h, rfl⟩)
  refine ⟨fun j h e => ?_, fun j j' h h' jj e e' => ?_⟩
  · obtain ⟨i, p, rfl, rfl, g⟩ := cont_some.1 e
    have := (List.getElem?_eq_some_iff.1 g).1
    have := lt g
    omega
  · obtain ⟨i, p, rfl, rfl, g⟩ := cont_some.1 e
    obtain ⟨i', p', rfl, rfl, g'⟩ := cont_some.1 e'
    have k := s i i' p p' (by omega) g g'
    have ne : p ≠ p' := fun q => by subst q; exact KeyLt.irrefl _ p k
    unfold KeyLt at k
    rw [getD_arr (lt g), getD_arr (lt g')] at k
    exact ⟨by omega, by unfold KeyLess; omega⟩

theorem all_cont {f : BelowHalf.Slots} (h : Holds (arr n A) f) : All n (cont f) := by
  intro q q1 q2
  have : q - 1 ∈ owners f := h.1.symm.subset (List.mem_range.2 (by rw [length_arr]; omega))
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 this
  obtain ⟨i, hi, g⟩ := List.getElem_of_mem hc
  exact ⟨i + 1, cont_some.2 ⟨i, q - 1, rfl, by omega, by rw [List.getElem?_eq_getElem hi, g]; exact congrArg _ e⟩⟩

/-- **`lem:file`**: "There is a deterministic file with `X ≤ 12n` slots with the following properties. It is built in `Õ(n)` time. An assignment is carried out by a sequence of events. After each event the occupied slots
contain different positions, sorted by their present keys. For every `t` the first `t` assignments need `Õ(t)` time and events together. A single one needs at most `4X` events."

`F` is the file after the assignments `as`, built from `A`; `as` is any list, so it is every prefix of a sequence. `cont F.slots` are its slots. `Lg = ⌊log₂(n+2)⌋+1`. "Present keys": the events of an assignment are `v₁` and then `v₂`.
After `v₁` the assigned position is in no slot. Until then its key is the old one, from then on the new one. The steps are those of the counted program `buildS`, `assignS`. Difference: none in the statement; said in addition: before and after every assignment all positions are in the file.
(In the program a deletion also moves the other elements of its leaf, and the text only empties the slot.) -/
theorem _root_.RangeLIS.PaperText.lem_file {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) :
    ∃ X, n ≤ X ∧ X ≤ 12 * n ∧ (buildS (arr n A)).cost ≤ 100 * n * lg n ∧
      ∀ as : List (ℕ × ℤ), (∀ a ∈ as, 1 ≤ a.1 ∧ a.1 ≤ n) →
        let F := fileRun (buildS (arr n A)).val (as.map low)
        let A' := arrAfter A as
        (SortedFile n X A' (cont F.slots) ∧ All n (cont F.slots)) ∧
        fileCost (buildS (arr n A)).val (as.map low) ≤ 240 * lg n ^ 2 * as.length ∧
        (filePhases (buildS (arr n A)).val (as.map low)).length ≤ 20 * lg n ^ 2 * as.length ∧
        ∀ (p : ℕ) (y : ℤ), 1 ≤ p → p ≤ n → let R := (assignS F (p - 1) y).val
          (R.2.map ev).length ≤ 4 * X ∧ Ev.run (cont F.slots) (R.2.map ev) = cont R.1.slots ∧
          (∀ x v z, R.2.map ev = x ++ v :: z → v.Ok n X (Ev.run (cont F.slots) x)) ∧
          ∃ v₁ v₂, R.2.map ev = v₁ ++ v₂ ∧ (∀ j, Ev.run (cont F.slots) v₁ j ≠ some p) ∧ (∀ x z, v₁ = x ++ z → SortedFile n X A' (Ev.run (cont F.slots) x)) ∧
            ∀ x z, v₂ = x ++ z → SortedFile n X (Function.update A' p y) (Ev.run (cont F.slots) (v₁ ++ x)) := by
  have build := buildS_spec (arr n A)
  rw [length_arr] at build
  have big : n ≤ slotN n := by
    have h1 := build.1.length_slots
    have h2 := build.1.holds.1.length_eq
    rw [length_arr] at h1
    rw [length_arr, List.length_range] at h2
    have h3 : (owners (buildS (arr n A)).val.slots).length ≤ (buildS (arr n A)).val.slots.length := List.length_filterMap_le ..
    omega
  refine ⟨slotN n, big, slotN_le' hn, build.2.2.trans (Nat.mul_le_mul_right _ (by omega)), fun as has => ?_⟩
  intro F A'
  have has' : ∀ a ∈ as.map low, a.1 < (arr n A).length := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [length_arr]; simp only [low]; have := has b hb; omega
  have inv : FileInv (arr n A') F := by rw [arr_run as A fun a ha => (has a ha).1]; exact (file_run (arr n A) _ has').1
  have cost := file_cost (arr n A) _ has'
  have phases := file_phases (arr n A) _ has'
  rw [List.length_map, length_arr, Nat.mul_comm] at cost phases
  have len : F.slots.length = slotN n := by rw [inv.length_slots, length_arr]
  have pr : Proper n F.slots := by
    refine ⟨inv.holds.1.nodup_iff.2 List.nodup_range, fun p hp => ?_⟩
    have := List.mem_range.1 (inv.holds.1.subset hp)
    rwa [length_arr] at this
  refine ⟨⟨sorted_cont len pr (.of_owners inv.holds.2), all_cont inv.holds⟩, cost, phases, fun p y p1 p2 => ?_⟩
  intro R
  have hp : p - 1 < (arr n A').length := by rw [length_arr]; omega
  obtain ⟨s1, s2, s3⟩ := assignS_spec inv hp y
  rw [length_arr] at s2
  obtain ⟨z₁, z₂, e, no, st1, st2⟩ := assign_sorted inv hp y
  have legal : ∀ x z, R.2 = x ++ z → Legal n F.slots x := fun x z q => by
    change Legal n F.slots R.2 at s2
    rw [q] at s2; exact (Legal.left s2).1
  have proper : ∀ x z, R.2 = x ++ z → Proper n (after F.slots x) := fun x z q => by
    have := (legal x z q).proper pr x.length
    rwa [List.take_length] at this
  refine ⟨?_, ?_, fun x v z q => ?_, z₁.map ev, z₂.map ev, by rw [← List.map_append]; exact congrArg _ e, fun j q => ?_, fun x z q => ?_, fun x z q => ?_⟩
  · have := (assignS_phases inv hp y).1
    rw [length_arr] at this
    rw [List.length_map]; exact this.trans (Nat.mul_le_mul_left 4 big)
  · rw [← cont_after _ _ s2]; exact congrArg _ s3
  · obtain ⟨x', w, q1, rfl, q2⟩ := List.map_eq_append_iff.1 q
    obtain ⟨v', z', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 q2
    rw [← cont_after _ _ (legal x' _ q1)]
    change Legal n F.slots R.2 at s2
    rw [q1] at s2
    exact ok_ev (by rw [length_after, len]) (Legal.left s2).2.1 (proper x' _ q1)
  · rw [← cont_after _ _ (legal z₁ z₂ e)] at q
    obtain ⟨i, p', -, e2, g⟩ := cont_some.1 q
    exact no (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? g, by simp only [id]; congr 1; omega⟩)
  · obtain ⟨x', w, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 q
    have e' : R.2 = x' ++ (w ++ z₂) := by rw [← List.append_assoc]; exact e
    rw [← cont_after _ _ (legal x' _ e')]
    exact sorted_cont (by rw [length_after, len]) (proper x' _ e') (st1 x' w rfl)
  · obtain ⟨x', w, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 q
    have e' : R.2 = (z₁ ++ x') ++ w := by rw [List.append_assoc]; exact e
    rw [← List.map_append, ← cont_after _ _ (legal _ _ e')]
    refine sorted_cont (by rw [length_after, len]) (proper _ _ e') ?_
    rw [arr_update p1]; exact st2 x' w rfl

end E
end RangeLIS.PaperText
