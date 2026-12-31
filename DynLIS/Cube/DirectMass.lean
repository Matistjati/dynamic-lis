module

public import DynLIS.Cube.DirectIncidence

/-!
# Retained layer size and weighted source count

The bound on the number of sources uses the cutoff on every draw,
independently of correctness. A scale T·2^k contributes weight 1+2^k
per retained pivot. This counts the repetitions of a pivot across the
rank groups used in DIRECT to within an absolute factor.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open DynLIS WaveLIS Shared

variable {Y : Grid} {T M cap : ℕ} {l r : ℤ}

def strip (Y : Grid) (l r : ℤ) := Y.toFinset.filter (fun z => l < z.1 ∧ z.1 ≤ r)

theorem strip_size (hY : Sorted Y) (l r : ℤ) :
    (strip Y l r).card ≤ (r-l).toNat := by
  have into : Set.MapsTo (fun z : Point => z.1) (strip Y l r) (Finset.Ioc l r : Finset ℤ) := by
    intro z m
    obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp m
    exact Finset.mem_Ioc.mpr ⟨lo,hi⟩
  have inj : Set.InjOn (fun z : Point => z.1) (strip Y l r) := by
    intro x h z m e
    have a := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
    have b := List.mem_toFinset.mp (Finset.mem_filter.mp m).1
    rcases pairwise_total hY a b with eq | s | t
    · exact eq
    · exact False.elim (s.ne e)
    · exact False.elim (t.ne e.symm)
  exact (Finset.card_le_card_of_injOn Prod.fst into inj).trans_eq (Int.card_Ioc _ _)

theorem mass_windows (hY : Sorted Y) (hc : 0 < cap) (l r : ℤ) :
    ∑ u ∈ pairs Y l r cap, (dots Y (l,u.1) (r,u.2)).card ≤ 2*(r-l).toNat := by
  let U := pairs Y l r cap
  let V := strip Y l r
  have ch := greedy_chunks (l := l) (r := r) hY hc (span Y)
    (Finset.card_filter_le (labels Y) (fun u => bottom Y < u))
  have eq (u : ℤ × ℤ) : dots Y (l,u.1) (r,u.2) = V.filter (fun z => scored z.2 u) := by
    ext z
    simp [V,strip,mem_dots,scored,Dom,Prod.le_def]
    tauto
  calc
    _ = ∑ u ∈ U, ∑ z ∈ V, if scored z.2 u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_filter,eq]
      simp
    _ = ∑ z ∈ V, ∑ u ∈ U, if scored z.2 u then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _z ∈ V, 2 := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      rw [← Finset.sum_filter]
      simpa [U,pairs] using (scored_bound ch z.2).1
    _ ≤ _ := by
      simp only [Finset.sum_const,smul_eq_mul]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (strip_size hY l r)

end DirectLIS.Fixed
