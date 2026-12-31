module

public import DynLIS.Cube.DirectPulse

/-!
# An update of stored profiles by deletion and insertion

A part of a larger file of the development: only what the theorems and tests of this project use, `present`, `clear`,
`absent`, `point_erase`, `point_before`, `point_after`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

variable {κ : Type} {P : κ → ℕ} {R T c i : ℕ} {ω : Tape κ R}
  {a : Arr} {y : ℤ} {F : Frame κ} {C : Storage}

def present (a : Arr) (i : ℕ) : Option ℤ := a[i]?.join

def clear (a : Arr) (i : ℕ) : Arr := a.set i none

theorem absent (h : present a i = none) : clear a i = a := by
  induction a generalizing i with
  | nil => simp [clear]
  | cons u a ih =>
    cases i with
    | zero =>
      have e : u = none := by simpa [present] using h
      simp [clear,e]
    | succ i =>
      have e := ih (i := i) (by simpa [present] using h)
      exact congrArg (List.cons u) e

theorem point_erase (h : present a i = some y) (x : ℤ) :
    (x+i,y) ∈ pointList x a ∧
    (pointList x a).erase (x+i,y) = pointList x (clear a i) := by
  induction a generalizing i x with
  | nil => simp [present] at h
  | cons u a ih =>
    cases i with
    | zero =>
      have e : u = some y := by simpa [present] using h
      simp [clear,e,pointList]
    | succ i =>
      obtain ⟨m,e⟩ := ih (i := i) (by simpa [present] using h) (x+1)
      rw [show x + ((i+1 : ℕ) : ℤ) = x+1+i by omega]
      cases u with
      | none => exact ⟨m,e⟩
      | some v =>
        have ne : ¬ ((x,v) == (x+1+i,y)) := by simp; omega
        refine ⟨List.mem_cons_of_mem _ m, ?_⟩
        rw [pointList,List.erase_cons_tail ne,e]
        rfl

theorem point_before (h : present a i = some y) :
    ((i:ℤ),y) ∈ points a ∧ (points a).erase (i,y) = points (clear a i) := by
  simpa only [points,zero_add] using point_erase h 0

theorem point_after (h : i < a.length) (y : ℤ) :
    ((i:ℤ),y) ∈ points (assign a i y) ∧ (points (assign a i y)).erase (i,y) = points (clear a i) := by
  have eq : present (assign a i y) i = some y := by simp [assign,present,h]
  have same : clear (assign a i y) i = clear a i := by simp [assign,clear]
  simpa only [same] using point_before eq

end DirectLIS
