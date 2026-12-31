module

public import DynLIS.Cube.DirectAssign

/-!
# Passing a corrected profile to the next assignment

A part of a larger file of the development: only what the theorems and tests of this project use, `trueStore`,
`project`, `project_mem`, `project_test`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

variable {κ : Type} {P : κ → ℕ} {M T : ℕ} {x t u i lo : ℤ} {S : Finset ℤ}
  {a : Arr} {F : Frame κ} {C : Storage}

def trueStore (a : Arr) : Storage := fun x j =>
  (lis (((points a).filter (fun z => decide (z.1 ≤ x ∧ z.2 ≤ j))).map Prod.snd) : ℤ)

def project (S : Finset ℤ) (j : ℤ) : ℤ :=
  if (Vertical.feasible S j).Nonempty then right (Vertical.feasible S j) else left S

theorem project_mem (ne : S.Nonempty) (j : ℤ) : project S j ∈ S := by
  unfold project
  split_ifs with h
  · exact (Finset.mem_filter.mp (mem_right h)).1
  · exact mem_left ne

theorem project_test (m : i ∈ S) (base : lo ∈ S) (h : lo < i) (j : ℤ) :
    i ≤ project S j ↔ i ≤ j := by
  unfold project
  split_ifs with ne
  · constructor
    · exact fun a => a.trans (Finset.mem_filter.mp (mem_right ne)).2
    · exact fun le => le_right (show i ∈ Vertical.feasible S j from Finset.mem_filter.mpr ⟨m,le⟩)
  · exact iff_of_false (fun g => h.not_ge (g.trans (left_le base)))
      (fun le => ne ⟨i,Finset.mem_filter.mpr ⟨m,le⟩⟩)

end DirectLIS
