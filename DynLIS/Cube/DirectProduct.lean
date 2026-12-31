module

public import DynLIS.Cube.DirectCover
public import DynLIS.Cube.WaveVertical

/-!
# Two weighted maximizations

A part of a larger file of the development: only what the theorems and tests of this project use, `Weights`,
`offered_iff`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

abbrev Weights := ℤ → ℤ

namespace Block

variable {κ : Type} {R : ℕ} (B : Block κ)

variable {B} {X : Grid} {T c : ℕ} {S : Finset ℤ} {D : Weights}
  {i j k v : ℤ} {ω : Tape κ R}

private theorem mem_if {p : Prop} [Decidable p] {x : ℤ} {s : Finset ℤ} :
    (x ∈ (if p then s else ∅)) ↔ p ∧ x ∈ s := by
  by_cases hp : p <;> simp [hp]

theorem offered_iff :
    k ∈ B.offered T c X ω i j ↔
      ∃ w ∈ B.windows, w.a ≤ i ∧ j ≤ w.b ∧
        ((w.scale = T ∧ k = (B.H X i j : ℤ)) ∨
          ∃ s : Fin R, ∃ z ∈ B.anchors w c (ω w.tag s),
            (B.l,i) ≤ z ∧ z ≤ (B.r,j) ∧ B.viaPoint X i j z = k) := by
  simp only [offered, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and,
    Finset.mem_image, visible, Finset.mem_filter, Finset.mem_singleton,
    mem_if, and_assoc]

end Block

end DirectLIS
