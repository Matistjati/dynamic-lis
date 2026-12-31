import RangeLIS.PaperText.FSmall

/-!
# The numbers that the program of the text stores are small after every single event

An assignment first changes the file, which gives a list of events, and then the index gets these events one after the other.  So during one assignment the state changes many times, and an epoch can end more than once.  `text_stored_small` speaks only of the states between two operations.

**`text_stored_small_events`**: the same bounds after every prefix of the list of events of the next assignment, whatever this assignment is.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Scale (side)

/-- The statement for any epochs `E` and any condition `Φ`.  Only for the proof, as `AfterOps`. -/
def EveryEvent (E : EpochOps) (K e a c : ℕ) (π : Policy) (s : ℕ) (bits : List Bool) (A : List ℤ) (p : ℕ) (v : ℤ) (B : ℤ) (Φ : File × Frame E.State → Prop) : Prop :=
  AfterOps (service (index E K e a c)) π s bits A fun σ h => (∀ z ∈ (assignS σ.1 p v).val.2, Small.event B z) ∧ (assignS σ.1 p v).val.1.keys = (arrayRun A (h ++ [(p, v)])).toArray ∧
    ∀ zs, zs <+: (assignS σ.1 p v).val.2 → Φ ((assignS σ.1 p v).val.1, ((index E K e a c).pushS σ.2 zs).val)

theorem every_event (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    EveryEvent (epochOps (joinT leafTerms lowW highW)) K e a c π s bits A p v (2 ^ 64 * ((A.length : ℤ) + 2) ^ 5)
      (Small.state (2 ^ 64 * ((A.length : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg A.length ^ e * A.length))) := by
  obtain ⟨F, Q, G⟩ := frame_events K e a c A hA bits hπ s hp v (termT_ok (std_large hA (slots_le hA) (Odds.drawS a c A.length bits).val))
  refine ⟨fun z hz => ?_, F.keys, fun zs hz => ?_⟩
  · obtain ⟨z1, z2⟩ := Q z hz
    have big : (12 * A.length : ℤ) ≤ 2 ^ 64 * ((A.length : ℤ) + 2) ^ 5 := by
      have h : (1 : ℤ) ≤ ((A.length : ℤ) + 2) ^ 4 := one_le_pow₀ (by omega)
      calc (12 * A.length : ℤ) ≤ 2 ^ 64 * (((A.length : ℤ) + 2) * 1) := by omega
        _ ≤ 2 ^ 64 * (((A.length : ℤ) + 2) * ((A.length : ℤ) + 2) ^ 4) := by gcongr
        _ = _ := by ring
    exact ⟨by omega, by omega⟩
  · obtain ⟨f, hf, g⟩ := G zs hz
    exact state_of K e a c hA bits F (fun p hp => by obtain ⟨i, h⟩ := List.getElem?_of_mem hp; exact hf.2 p (mem_owners.2 ⟨i, h⟩)) g

/-- The body of `EveryEvent`, for `textS`. -/
abbrev Events (K e a c p : ℕ) (v : ℤ) (A : List ℤ) (B : ℤ) (C : ℕ) (σ : (textS K e a c).State) (h : List (ℕ × ℤ)) : Prop := (∀ z ∈ (assignS σ.1 p v).val.2, Small.event B z) ∧ (assignS σ.1 p v).val.1.keys = (arrayRun A (h ++ [(p, v)])).toArray ∧
    ∀ zs, zs <+: (assignS σ.1 p v).val.2 → Small.state B C ((assignS σ.1 p v).val.1, ((index epochW K e a c).pushS σ.2 zs).val)

theorem to_text {K e a c : ℕ} {A : List ℤ} (B : ℤ) (C : ℕ) {bits : List Bool} {π : Policy} {s p : ℕ} {v : ℤ} (h : EveryEvent epochW K e a c π s bits A p v B (Small.state B C)) :
    AfterOps (textS K e a c) π s bits A (Events K e a c p v A B C) := h

theorem of_every {K e a c : ℕ} {A : List ℤ} (B : ℤ) (C : ℕ) {bits : List Bool} {π : Policy} {s p : ℕ} {v : ℤ} (h : AfterOps (textS K e a c) π s bits A (Events K e a c p v A B C)) :
    let S := textS K e a c
    let r := S.reach π s (S.start bits A).val []
    let R := (assignS r.1.1 p v).val
    (∀ z ∈ R.2, Small.event B z) ∧ R.1.keys = (arrayRun A (r.2 ++ [(p, v)])).toArray ∧ ∀ zs, zs <+: R.2 → Small.state B C (R.1, ((index epochW K e a c).pushS r.1.2 zs).val) := h

/-- An assignment of the service: the file is changed, and the index gets the events. -/
theorem assign_val {τ : Type} (I : Index τ) (σ : (service I).State) (p : ℕ) (v : ℤ) : ((service I).assign σ p v).val = ((assignS σ.1 p v).val.1, (I.pushS σ.2 (assignS σ.1 p v).val.2).val) := by
  simp only [service, val_bind, val_pure]

/-- **All numbers that `textS` stores are small after every single event** of the next assignment `A[p] := v`, on every tape, after any number `s` of operations of any policy, with the bounds of `text_stored_small`.
The index of `textS K e a c` is `index epochW K e a c`.

`R` is what the assignment makes first: the file after the assignment and the list of its events, which waits (its numbers are small, too).  For every prefix `zs` of this list, `(R.1, … pushS r.1.2 zs)` is the whole state when the index has got the events `zs`: for `zs = []` only the file is new, and for the whole list it is
the state after the assignment (first part).  An event is everything that `pushF` does, also the stop at a limit, and the end of an epoch with the start of the next one.

**What is left**: numbers that exist only inside of one event or of one query, or while the file is changed (`assignS`).  Lengths: as in `text_stored_small`. -/
theorem text_stored_small_events (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    let n := A.length
    let S := textS K e a c
    let r := S.reach π s (S.start bits A).val []
    let R := (assignS r.1.1 p v).val
    let B := 2 ^ 64 * ((n : ℤ) + 2) ^ 5
    (S.assign r.1 p v).val = (R.1, ((index epochW K e a c).pushS r.1.2 R.2).val) ∧ (∀ z ∈ R.2, Small.event B z) ∧ R.1.keys = (arrayRun A (r.2 ++ [(p, v)])).toArray ∧
      ∀ zs, zs <+: R.2 → Small.state B (2 ^ 9 * (K * lg n ^ e * n)) (R.1, ((index epochW K e a c).pushS r.1.2 zs).val) := by
  intro n S r R B
  exact ⟨assign_val (index epochW K e a c) _ _ _, of_every _ _ (to_text _ _ (every_event K e a c A hA bits hπ s hp v))⟩

end RangeLIS.PaperText.Below
