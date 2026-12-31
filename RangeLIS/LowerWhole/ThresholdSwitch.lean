module

public import RangeLIS.LowerWhole.ThresholdScore

/-!
# Clearing and reinstalling a set of positions

For any property closed under clearing a single cell, it suffices to check both
endpoints. During installation every intermediate state is a partially cleared
version of the destination. The edit positions must be distinct.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Threshold

abbrev Unique (ws : Writes) := ws.Pairwise (fun p q => p.1 ≠ q.1)

def clearAt (g : ℤ) (ws : Writes) : Writes := ws.map (fun p => (p.1, g))

/-- The invariant holds initially and after every assignment. -/
def Path (P : List ℤ → Prop) : List ℤ → Writes → Prop
  | xs, [] => P xs
  | xs, (i, y) :: ws => P xs ∧ Path P (xs.set i y) ws

variable {P : List ℤ → Prop} {xs : List ℤ} {ws ts : Writes}

theorem Path.start (h : Path P xs ws) : P xs := by
  cases ws with
  | nil => exact h
  | cons p _ => cases p; exact h.1

theorem Path.append (h : Path P xs ws) (k : Path P (fill xs ws) ts) :
    Path P xs (ws ++ ts) := by
  induction ws generalizing xs with
  | nil => exact k
  | cons p ws ih => cases p; exact ⟨h.1, ih h.2 k⟩

theorem commute {i : ℕ} (y : ℤ) (h : ∀ p ∈ ws, i ≠ p.1) :
    fill (xs.set i y) ws = (fill xs ws).set i y := by
  induction ws generalizing xs with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨j, z⟩ := p
    have he : i ≠ j := h _ List.mem_cons_self
    rw [fill, List.set_comm _ _ he, fill]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem restore_one (xs : List ℤ) (g : ℤ) {i : ℕ} (y : ℤ)
    (h : ∀ p ∈ ws, i ≠ p.1) :
    (fill xs (clearAt g ((i,y) :: ws))).set i y = fill (xs.set i y) (clearAt g ws) := by
  have hn : ∀ p ∈ clearAt g ws, i ≠ p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h q hq
  change (fill (xs.set i g) (clearAt g ws)).set i y = _
  rw [commute g hn, List.set_set, commute y hn]

theorem cleared (xs : List ℤ) (g : ℤ) (hw : Unique ws) :
    fill (fill xs (clearAt g ws)) ws = fill xs ws := by
  induction ws generalizing xs with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨i, y⟩ := p
    obtain ⟨h, hw⟩ := List.pairwise_cons.mp hw
    rw [fill, restore_one _ _ _ h, ih _ hw]
    rfl

theorem path_clear (g : ℤ) (closed : ∀ l i, P l → P (l.set i g))
    (h : P xs) (ws : Writes) : Path P xs (clearAt g ws) := by
  induction ws generalizing xs with
  | nil => exact h
  | cons p ws ih => cases p; exact ⟨h, ih (closed _ _ h)⟩

theorem path_install (g : ℤ) (closed : ∀ l i, P l → P (l.set i g))
    (hw : Unique ws) (h : P (fill xs ws)) : Path P (fill xs (clearAt g ws)) ws := by
  induction ws generalizing xs with
  | nil => exact h
  | cons p ws ih =>
    obtain ⟨i, y⟩ := p
    obtain ⟨hn, hw⟩ := List.pairwise_cons.mp hw
    rw [Path, restore_one _ _ _ hn]
    have tail := ih (xs := xs.set i y) hw h
    refine ⟨?_, tail⟩
    have hs := closed _ i tail.start
    rw [← restore_one _ _ _ hn, List.set_set] at hs
    change P ((fill xs (clearAt g ((i, g) :: ws))).set i g) at hs
    rw [restore_one _ _ g hn] at hs
    exact hs

theorem changes_from {a b c : List ℤ} {i : ℕ} {p : ℕ × ℤ}
    (h : p ∈ changes i a b c) : i ≤ p.1 := by
  induction a generalizing b c i with
  | nil => simp [changes] at h
  | cons x a ih =>
    cases b with
    | nil => simp [changes] at h
    | cons y b =>
      cases c with
      | nil => simp [changes] at h
      | cons z c =>
        rw [changes] at h
        split at h
        · exact Nat.le_of_succ_le (ih h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact le_rfl
          · exact Nat.le_of_succ_le (ih h)

theorem changes_unique (i : ℕ) (a b c : List ℤ) : Unique (changes i a b c) := by
  induction a generalizing b c i with
  | nil => exact List.Pairwise.nil
  | cons x a ih =>
    cases b with
    | nil => exact List.Pairwise.nil
    | cons y b =>
      cases c with
      | nil => exact List.Pairwise.nil
      | cons z c =>
        rw [changes]
        split
        · exact ih _ _ _
        · exact List.pairwise_cons.mpr ⟨fun p hp => ne_of_lt (changes_from hp), ih _ _ _⟩

theorem left_fill {xs : List ℤ} (ys : List ℤ) (hl : Legal xs.length ws) :
    fill (xs ++ ys) ws = fill xs ws ++ ys := by
  induction ws generalizing xs with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨i, y⟩ := p
    have hi : i < xs.length := hl _ List.mem_cons_self
    rw [fill, List.set_append_left _ _ hi, fill]
    apply ih
    rw [List.length_set]
    exact fun p hp => hl p (List.mem_cons_of_mem _ hp)

theorem right_changes (xs ys a b c : List ℤ) :
    fill (xs ++ ys) (changes xs.length a b c) = xs ++ fill ys (changes 0 a b c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, changes_succ, List.cons_append, fill_cons, ih, List.cons_append]

/-- Setting one entry to the sentinel deletes at most one element from the filtered list. -/
theorem sub_clear (xs : List ℤ) (i : ℕ) (g : ℤ) :
    ((xs.set i g).filter (fun x => decide (x < g))).Sublist
      (xs.filter fun x => decide (x < g)) := by
  induction xs generalizing i with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.filter_cons, lt_self_iff_false, decide_false,
        Bool.false_eq_true,
        ↓reduceIte]
      split
      · exact List.Sublist.cons _ (List.Sublist.refl _)
      · exact List.Sublist.refl _
    | succ i =>
      rw [List.set_cons_succ, List.filter_cons, List.filter_cons]
      split
      · exact List.Sublist.cons_cons _ (ih _)
      · exact ih _

end Threshold
end RangeLIS.Lower.Whole
