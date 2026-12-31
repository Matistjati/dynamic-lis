module

public import RangeLIS.TTreeKernel

/-!
# Theorem U on the transposed tree's own kernels: positions, any element sets, no universe

No new statement-level definition.

This file proves the node step of the REAL structure at the level where it needs no universe:

* `posC_product` (F3 for a key split, on positions): for a node whose elements `D` are split by
  key into `c` (all keys below) and `u`, the τ-capped position matrix is the capped (max,+)
  product `posC D (a, b] = min(τ, max_{a ≤ m ≤ b} posC c (a, m] + posC u (m, b])`. Any element
  sets: no universe, no slots, no tree.

So every node of a transposed tree of ANY shape whose nodes are key intervals of the CURRENT elements (leaves
split and removed online) is updated correctly by Theorem U on position kernels, per node, with logs in `n`.
-/

@[expose] public section

namespace RangeLIS

/-- The LIS of a sequence of positions restricted to the window `a .. b−1` (proof-only). -/
def vlis (L : List ℤ) (a b : ℕ) : ℕ := lis (L.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < b)))

/-- `posC` through the positions in key order. -/
theorem posC_eq_vlis (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (a b : ℕ) :
    posC τ D a b = min (vlis ((keySort D).map (fun q => (q.1 : ℤ))) a b) τ := by
  unfold posC vlis
  rw [← lis_keySort_filter hD, List.filter_map]
  congr 3
  exact List.filter_congr fun q _ => by simp [inPos]

/-- One side of F3 on sequences: concatenating chains of `L₁` in `[a, m)` and `L₂` in `[m, b)`. -/
theorem vlis_glue (L₁ L₂ : List ℤ) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    vlis L₁ a m + vlis L₂ m b ≤ vlis (L₁ ++ L₂) a b := by
  unfold vlis
  obtain ⟨s₁, hs₁, hi₁, hl₁⟩ := exists_lis (L₁.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < m)))
  obtain ⟨s₂, hs₂, hi₂, hl₂⟩ := exists_lis (L₂.filter (fun p => decide ((m : ℤ) ≤ p ∧ p < b)))
  have w₁ : ∀ x ∈ s₁, (a : ℤ) ≤ x ∧ x < m := fun x hx => by
    simpa using List.of_mem_filter (hs₁.subset hx)
  have w₂ : ∀ x ∈ s₂, (m : ℤ) ≤ x ∧ x < b := fun x hx => by
    simpa using List.of_mem_filter (hs₂.subset hx)
  have hsub : (s₁ ++ s₂).Sublist ((L₁ ++ L₂).filter (fun p => decide ((a : ℤ) ≤ p ∧ p < b))) := by
    rw [List.filter_append]
    refine List.Sublist.append (hs₁.trans (filter_sublist_of_imp L₁ fun p hp => ?_))
      (hs₂.trans (filter_sublist_of_imp L₂ fun p hp => ?_))
    · simp only [decide_eq_true_eq] at hp ⊢; omega
    · simp only [decide_eq_true_eq] at hp ⊢; omega
  have hinc : (s₁ ++ s₂).Pairwise (· < ·) := List.pairwise_append.2
    ⟨hi₁, hi₂, fun x hx y hy => lt_of_lt_of_le (w₁ x hx).2 (w₂ y hy).1⟩
  have := le_lis hsub hinc
  rw [List.length_append, hl₁, hl₂] at this
  exact this

/-- The other side of F3 on sequences: a chain of `L₁ ++ L₂` splits at some `m`. -/
theorem vlis_split (L₁ L₂ : List ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ vlis (L₁ ++ L₂) a b ≤ vlis L₁ a m + vlis L₂ m b := by
  unfold vlis
  obtain ⟨s, hs, hinc, hl⟩ := exists_lis ((L₁ ++ L₂).filter (fun p => decide ((a : ℤ) ≤ p ∧ p < b)))
  rw [List.filter_append] at hs
  obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.1 hs
  have w : ∀ x ∈ s₁ ++ s₂, (a : ℤ) ≤ x ∧ x < b := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · simpa using List.of_mem_filter (hs₁.subset hx)
    · simpa using List.of_mem_filter (hs₂.subset hx)
  set M := s₁.foldr max ((a : ℤ) - 1) with hM
  have hMa : (a : ℤ) - 1 ≤ M := by
    rcases foldr_max_mem_or s₁ ((a : ℤ) - 1) with h | h
    · rw [hM, h]
    · have := (w M (List.mem_append_left _ h)).1; omega
  have hMb : M < b := by
    rcases foldr_max_mem_or s₁ ((a : ℤ) - 1) with h | h
    · rw [hM, h]; omega
    · exact (w M (List.mem_append_left _ h)).2
  have hcross := (List.pairwise_append.1 hinc).2.2
  have hy : ∀ y ∈ s₂, M < y := fun y hy => by
    rcases foldr_max_mem_or s₁ ((a : ℤ) - 1) with h | h
    · rw [hM, h]; have := (w y (List.mem_append_right _ hy)).1; omega
    · exact hcross M h y hy
  refine ⟨(M + 1).toNat, by omega, by omega, ?_⟩
  have hm : (((M + 1).toNat : ℕ) : ℤ) = M + 1 := Int.toNat_of_nonneg (by omega)
  have h₁ :
      s₁.length ≤ lis (L₁.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < ((M + 1).toNat : ℕ)))) := by
    refine le_lis ?_ (List.pairwise_append.1 hinc).1
    have e : s₁ = s₁.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < ((M + 1).toNat : ℕ))) := by
      refine (List.filter_eq_self.2 fun x hx => ?_).symm
      have := le_foldr_max_int (lo := (a : ℤ) - 1) hx
      simp only [decide_eq_true_eq, hm]
      exact ⟨(w x (List.mem_append_left _ hx)).1, by omega⟩
    rw [e]; exact (hs₁.trans List.filter_sublist).filter _
  have h₂ :
      s₂.length ≤ lis (L₂.filter (fun p => decide ((((M + 1).toNat : ℕ) : ℤ) ≤ p ∧ p < b))) := by
    refine le_lis ?_ (List.pairwise_append.1 hinc).2.1
    have e : s₂ = s₂.filter (fun p => decide ((((M + 1).toNat : ℕ) : ℤ) ≤ p ∧ p < b)) := by
      refine (List.filter_eq_self.2 fun y hy' => ?_).symm
      simp only [decide_eq_true_eq, hm]
      exact ⟨by have := hy y hy'; omega, (w y (List.mem_append_right _ hy')).2⟩
    rw [e]; exact (hs₂.trans List.filter_sublist).filter _
  rw [← hl, List.length_append]
  omega

/-- **F3 for a key split, on positions** (`posC_product`): `D`'s elements are those of `c` and
`u`, every key of `c` below every key of `u`; then
`posC D (a, b] = min(τ, max_{a ≤ m ≤ b} posC c (a, m] + posC u (m, b])`. -/
theorem posC_product (τ : ℕ) {c u D : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q) (hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u)
    {a b : ℕ} (hab : a ≤ b) :
    posC τ D a b = min ((Finset.Icc a b).sup (fun m => posC τ c a m + posC τ u m b)) τ := by
  have nd : ∀ {L : List Pt}, L.Pairwise (fun x y => x.1 < y.1) → L.Nodup :=
    fun h => h.imp fun h e => by subst e; exact lt_irrefl _ h
  have hsort : keySort D = keySort c ++ keySort u := by
    have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
      ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
    refine List.Perm.eq_of_pairwise' (keySort_sorted D) (List.pairwise_append.2
      ⟨keySort_sorted c, keySort_sorted u, fun p hp q hq => le_of_lt (hcu p
        ((List.perm_insertionSort _ c).subset hp) q ((List.perm_insertionSort _ u).subset hq))⟩) ?_
    refine (List.perm_insertionSort _ D).trans (List.Perm.trans ?_
      ((List.perm_insertionSort _ c).append (List.perm_insertionSort _ u)).symm)
    have hcu' : (c ++ u).Nodup := List.nodup_append.2 ⟨nd hc, nd hu, fun p hp q hq e => by
      subst e; exact lt_irrefl _ (hcu p hp p hq)⟩
    exact (List.perm_ext_iff_of_nodup (nd hD) hcu').2 fun x => by rw [hmem, List.mem_append]
  simp only [posC_eq_vlis τ hD, posC_eq_vlis τ hc, posC_eq_vlis τ hu, hsort, List.map_append]
  set L₁ := (keySort c).map (fun q => (q.1 : ℤ))
  set L₂ := (keySort u).map (fun q => (q.1 : ℤ))
  apply le_antisymm
  · obtain ⟨m, ham, hmb, hle⟩ := vlis_split L₁ L₂ hab
    have hin : min (vlis L₁ a m) τ + min (vlis L₂ m b) τ ≤
        (Finset.Icc a b).sup (fun m => min (vlis L₁ a m) τ + min (vlis L₂ m b) τ) :=
      Finset.le_sup (f := fun m => min (vlis L₁ a m) τ + min (vlis L₂ m b) τ)
        (Finset.mem_Icc.2 ⟨ham, hmb⟩)
    omega
  · refine min_le_min ?_ le_rfl
    refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have := vlis_glue L₁ L₂ hm.1 hm.2
    omega

end RangeLIS
