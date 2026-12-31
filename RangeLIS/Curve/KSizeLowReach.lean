import RangeLIS.Curve.KSizeLowVer
import RangeLIS.Curve.ORep

/-!
# The size of the stored numbers, openings 4: what a table holds

**Paper:** `sec:formal`, "The size of the numbers".

`Table.Is` says what the reads give, not that nothing else is stored.  `Tidy`: every stored entry can be read (`tidy_start`, `tidy_put`).  So a tidy table that represents a list holds only members of the list, and a fact about the members is a fact about all stored entries (`rep_tab`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Table)
open DynLIS.CubeBlock.K3 (mid)
open RangeLIS.Curve.Low

variable {α : Type}

/-- Nothing is stored at a place that no read reaches. -/
def NoStray : RangeLIS.BelowHalf.Store.Arr α → ℤ → ℤ → Prop
  | .nil, _, _ => True
  | .leaf _, _, _ => True
  | .node l r, a, b => (NoStray l a (mid a b) ∧ NoStray r (mid a b) b) ∧ (b ≤ mid a b → r.leaves = [])

theorem NoStray.halves {t : RangeLIS.BelowHalf.Store.Arr α} {a b : ℤ} (h : NoStray t a b) : (NoStray t.left a (mid a b) ∧ NoStray t.right (mid a b) b) ∧ (b ≤ mid a b → t.right.leaves = []) := by
  cases t with
  | nil => exact ⟨⟨trivial, trivial⟩, fun _ => rfl⟩
  | leaf x => exact ⟨⟨trivial, trivial⟩, fun _ => rfl⟩
  | node l r => exact h

theorem noStray_put (i : ℤ) (x : α) : ∀ (d : ℕ) (a b : ℤ) (t : RangeLIS.BelowHalf.Store.Arr α), a ≤ i → i < b → NoStray t a b → NoStray (RangeLIS.BelowHalf.Store.Arr.put i x d a b t).val a b
  | 0, _, _, _, _, _, _ => trivial
  | d + 1, a, b, t, h1, h2, h => by
    obtain ⟨⟨l, r⟩, e⟩ := h.halves
    simp only [RangeLIS.BelowHalf.Store.Arr.put, val_bind, val_ite, val_pure]
    split_ifs with c
    · exact ⟨⟨noStray_put i x d a _ _ h1 c l, r⟩, e⟩
    · exact ⟨⟨l, noStray_put i x d _ b _ (by omega) h2 r⟩, fun q => by omega⟩

theorem leaf_look : ∀ (t : RangeLIS.BelowHalf.Store.Arr α) (a b : ℤ), NoStray t a b → a < b → ∀ x ∈ t.leaves, ∃ i, a ≤ i ∧ i < b ∧ (t.look i a b).val = some x
  | .nil, _, _, _, _, _, hx => absurd hx List.not_mem_nil
  | .leaf y, a, b, _, hab, x, hx => by
    obtain rfl : x = y := by simpa [RangeLIS.BelowHalf.Store.Arr.leaves] using hx
    exact ⟨a, le_rfl, hab, rfl⟩
  | .node l r, a, b, h, hab, x, hx => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have m : a < mid a b := by unfold mid; omega
    have mb : mid a b ≤ b := by unfold mid; omega
    rcases List.mem_append.1 (show x ∈ l.leaves ++ r.leaves from hx) with hx | hx
    · obtain ⟨i, i1, i2, e⟩ := leaf_look l a _ h1 m x hx
      exact ⟨i, i1, by omega, by simp only [RangeLIS.BelowHalf.Store.Arr.look, val_bind, val_ite]; rw [ite_eq_left i2]; exact e⟩
    · rcases lt_or_ge (mid a b) b with q | q
      · obtain ⟨i, i1, i2, e⟩ := leaf_look r _ b h2 q x hx
        exact ⟨i, by omega, i2, by simp only [RangeLIS.BelowHalf.Store.Arr.look, val_bind, val_ite]; rw [ite_eq_right (by omega)]; exact e⟩
      · rw [h3 q] at hx; exact absurd hx List.not_mem_nil

/-! ### Tables -/

def Tidy (T : Table α) : Prop := NoStray T.t T.lo (T.hi + 1)

theorem tidy_start (lo hi : ℤ) : Tidy (Table.start (α := α) lo hi).val := trivial

theorem tidy_put {T : Table α} (h : Tidy T) {i : ℤ} (h1 : T.lo ≤ i) (h2 : i ≤ T.hi) (x : α) : Tidy (T.put i x).val := noStray_put i x _ _ _ _ h1 (by omega) h

variable {T : Table α} {c : ℕ} {L L' : List α}

theorem Tidy.at (h : Tidy T) (r : Rep T c L) {k : ℕ} (hk : k ≤ c) (x : α) : Tidy (T.put k x).val := tidy_put h (by rw [r.is.lo_eq]; omega) (by rw [r.is.hi_eq]; omega) x

theorem rep_leaves (t : Tidy T) (h : Rep T c L) : ∀ x ∈ T.t.leaves, x ∈ L := fun x hx => by
  unfold Tidy at t
  rw [h.is.lo_eq, h.is.hi_eq] at t
  obtain ⟨i, i1, i2, e⟩ := leaf_look T.t 0 ((c : ℤ) + 1) t (by omega) x hx
  rw [h.is.val i i1 (by omega)] at e
  exact List.mem_of_getElem? e

/-- **A fact about the members is a fact about all stored entries.** -/
theorem rep_tab (t : Tidy T) (h : Rep T c L) {B : ℤ} (hB : (c : ℤ) + 3 ≤ B) {P : α → Prop} (hP : ∀ x ∈ L, P x) : TabIn B P T := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => hP x (rep_leaves t h x hx)⟩
  · rw [h.is.lo_eq, abs_zero]; omega
  · rw [h.is.hi_eq, abs_of_nonneg (by positivity)]; omega
  · have := h.is.small c (by omega)
    have := lg_small c
    omega

/-- Two lists of one table. -/
theorem rep_same (h : Rep T c L) (h' : Rep T c L') : L = L' := by
  refine List.ext_getElem? fun k => ?_
  rcases Nat.lt_or_ge c k with q | q
  · rw [List.getElem?_eq_none (by have := h.len; omega), List.getElem?_eq_none (by have := h'.len; omega)]
  · rw [← (h.get le_rfl q).1, (h'.get le_rfl q).1]

theorem tidy_fill (hc : c ≤ c) : ∀ (R L : List α) (T : Table α), Tidy T → Rep T c L → L.length + R.length ≤ c + 1 → Tidy (Low.fillT L.length R T).val
  | [], _, _, t, _, _ => t
  | x :: R, L, T, t, h, hl => by
    rw [List.length_cons] at hl
    have := tidy_fill hc R (L ++ [x]) _ (t.at h (k := L.length) (by omega) x) (h.push le_rfl (by omega) x).1 (by simp; omega)
    simp only [Low.fillT, val_bind]
    simpa using this

end RangeLIS.Curve.Size
