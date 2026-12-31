module

public import RangeLIS.LowerWhole.ThresholdDimensionsDefs

/-!
# Counting the entries of a segment

A run is the union of two disjoint intervals with total length `8t+8`, including
in the signed variant. Sum first over bins and then over the rising and falling
halves of a segment.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Dimensions

/-- Twice the sum over `1..m` of the lengths `a i + c`. -/
theorem affine {α : Type} (f : ℤ → List α) (m a c : ℤ) (hm : 0 ≤ m)
    (hf : ∀ i ∈ ints 1 m, ((f i).length : ℤ) = a * i + c) :
    2 * (((ints 1 m).flatMap f).length : ℤ) = a * m * (m + 1) + 2 * c * m := by
  let g := fun i : ℕ => f (1 + i)
  have he : ∀ n : ℕ, (n : ℤ) ≤ m →
      2 * (((List.range n).flatMap g).length : ℤ) = a * n * (n + 1 : ℤ) + 2 * c * n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      have hd : ((g n).length : ℤ) = a * (1 + n) + c := hf _ (mem_ints.mpr (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, Nat.cast_add, hd]
      push_cast
      linarith
  rw [ints, show m + 1 - 1 = m by omega, List.flatMap_map]
  simpa only [Int.toNat_of_nonneg hm] using he m.toNat (by omega)

theorem twice_range (m : ℤ) (hm : 0 ≤ m) :
    ints 1 (2 * m) = ints 1 m ++ (ints 1 m).map (fun i => m + i) := by
  simp only [ints, add_sub_cancel_right]
  rw [show (2 * m).toNat = m.toNat + m.toNat by omega, List.range_add, List.map_append,
    List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.cast_add, Int.toNat_of_nonneg hm]
  omega

theorem two_intervals (x y a b c e : ℤ) (p : ℤ → Bool)
    (h : x ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ e ∧ e ≤ y)
    (hp : ∀ t, p t ↔ (a ≤ t ∧ t ≤ b) ∨ (c ≤ t ∧ t ≤ e)) :
    (((ints x y).filter p).length : ℤ) = (b - a + 1) + (e - c + 1) := by
  have hn : (ints a b ++ ints c e).Nodup := by
    refine List.nodup_append.mpr ⟨(ord_ints _ _).nodup, (ord_ints _ _).nodup, ?_⟩
    intro i hi j hj
    have := mem_ints.mp hi
    have := mem_ints.mp hj
    omega
  have he (t : ℤ) : t ∈ (ints x y).filter p ↔ t ∈ ints a b ++ ints c e := by
    simp only [List.mem_append, List.mem_filter, mem_ints, hp]
    omega
  have hh : ((ints x y).filter p).length = (ints a b ++ ints c e).length :=
    Nat.le_antisymm (((ord_ints _ _).nodup.filter p).length_le_of_subset
      fun t ht => (he t).mp ht) (hn.length_le_of_subset fun t ht => (he t).mpr ht)
  rw [hh, List.length_append, Nat.cast_add, len_ints (by omega), len_ints (by omega)]

end Dimensions

namespace Data

open Dimensions

variable (d : Data)

theorem run_exact (a s z : ℤ) (hs : 1 ≤ s) (ht : s ≤ 2 * d.C) :
    ((d.runList a s z).length : ℤ) = width (d.layer s) := by
  have hl := d.layer_bounds hs ht
  have hm := d.m_bounds a z (d.layer s)
  unfold runList
  rw [List.length_map]
  by_cases hp : proper a z
  · rw [two_intervals _ _ 1 (d.middle a z (d.layer s)) (d.q + 1)
      (d.q + width (d.layer s) - d.middle a z (d.layer s))]
    · omega
    · unfold q width; omega
    · intro t
      simp only [decide_eq_true_eq, InRun, hp, ite_true]
      omega
  · rw [two_intervals _ _ (-(width (d.layer s) - 2 * d.layer s)) (-1) 1 (2 * d.layer s)]
    · omega
    · unfold width; omega
    · intro t
      simp only [decide_eq_true_eq, InRun, hp, ite_false]
      omega

theorem layer_exact (a s : ℤ) (h : 1 ≤ s ∧ s ≤ 2 * d.C) :
    ((d.layerList a s).length : ℤ) = d.Z * width (d.layer s) := by
  conv => rhs; lhs; rw [← d.len_bins]
  exact le_antisymm (len_flat (fun z _ => (d.run_exact a s z h.1 h.2).le))
    (len_flat_ge (fun z _ => (d.run_exact a s z h.1 h.2).ge))

theorem body_exact (a : ℤ) :
    ((d.body a).length : ℤ) = d.Z * (8 * d.C ^ 2 + 24 * d.C) := by
  have hc : 0 ≤ d.C := by have := d.cpos; omega
  have up := affine (d.layerList a) d.C (8 * d.Z) (8 * d.Z) hc (by
    intro s hs
    have := mem_ints.mp hs
    rw [d.layer_exact _ _ (by omega), layer, min_eq_left (by omega), width]
    ring)
  have down := affine (d.layerList a ∘ (d.C + ·)) d.C (-8 * d.Z)
    (d.Z * (8 * d.C + 16)) hc (by
      intro s hs
      have := mem_ints.mp hs
      rw [Function.comp_apply, d.layer_exact _ _ (by omega), layer, min_eq_right (by omega),
        width]
      ring)
  simp only [Function.comp_def] at down
  rw [body, twice_range _ hc, List.flatMap_append, List.flatMap_map, List.length_append,
    Nat.cast_add]
  linarith

end Data
end RangeLIS.Lower.Whole
