import RangeLIS.PaperText.FTimeStep

/-!
# The birth of a route, first part: "The points are divided among the pieces by sorting"

`sliceT_spec`: the points of one slab are found in the sorted array by one binary search, and one step for each of them.
`share`: if each slot is in at most `c₀` pieces, then all pieces together have at most `c₀ m` points.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K5 (first_does)

variable {r n : ℕ} {P : Finset Pt} {D : RouteData r} {L : ℤ × ℤ}

theorem takeT_spec (A : Array Pt) (b : ℤ) : ∀ (k i : ℕ), A.size ≤ i + k →
    (takeT A b k i).val = (A.toList.drop i).takeWhile (fun z => decide (z.1 ≤ b)) ∧ (takeT A b k i).cost ≤ (takeT A b k i).val.length + 1
  | 0, i, h => by
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    exact ⟨rfl, le_rfl⟩
  | k + 1, i, h => by
    by_cases hi : i < A.size
    · have e : A[i]? = some A[i] := Array.getElem?_eq_getElem hi
      have d : A.toList.drop i = A[i] :: A.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
      obtain ⟨g1, g2⟩ := takeT_spec A b k (i + 1) (by omega)
      rw [d]
      by_cases c : A[i].1 ≤ b
      · simp only [takeT, val_bind, cost_bind, e, val_ite, cost_ite, ite_eq_left c, val_pure, cost_pure, cost_tick, List.length_cons]
        exact ⟨by rw [g1, List.takeWhile_cons_of_pos (by simpa using c)], by omega⟩
      · simp only [takeT, val_bind, cost_bind, e, val_ite, cost_ite, ite_eq_right c, val_pure, cost_pure, cost_tick]
        exact ⟨by rw [List.takeWhile_cons_of_neg (by simpa using c)], by simp⟩
    · have e : A[i]? = none := Array.getElem?_eq_none (not_lt.1 hi)
      rw [List.drop_eq_nil_of_le (by simpa using hi)]
      simp only [takeT, val_bind, cost_bind, e, val_pure, cost_pure, cost_tick]
      exact ⟨rfl, by simp⟩

theorem takeWhile_sorted (b : ℤ) : ∀ {Y : List Pt}, WaveLIS.Sorted Y → Y.takeWhile (fun z => decide (z.1 ≤ b)) = Y.filter fun z => decide (z.1 ≤ b)
  | [], _ => rfl
  | z :: Y, h => by
    by_cases c : z.1 ≤ b
    · rw [List.takeWhile_cons_of_pos (by simpa using c), List.filter_cons_of_pos (by simpa using c), takeWhile_sorted b (List.Pairwise.of_cons h)]
    · rw [List.takeWhile_cons_of_neg (by simpa using c), List.filter_cons_of_neg (by simpa using c)]
      refine (List.filter_eq_nil_iff.2 fun w hw => ?_).symm
      have : z.1 < w.1 := List.rel_of_pairwise_cons h hw
      simp only [decide_eq_true_eq]; omega

theorem sliceT_spec {Z : List Pt} (hZ : WaveLIS.Sorted Z) (hn : Z.length ≤ n) (L : ℤ × ℤ) :
    (sliceT Z.toArray L).val = Z.filter (fun z => decide (L.1 < z.1 ∧ z.1 ≤ L.2)) ∧ (sliceT Z.toArray L).cost ≤ lg n + 2 + (sliceT Z.toArray L).val.length := by
  have srt : ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → Z[i].1 ≤ Z[j].1 := fun i j hi hj h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.1 hZ i j hi hj h).le
  have test : ∀ i : ℤ, 0 ≤ i → i ≤ (Z.toArray.size : ℤ) - 1 → ∃ h : i.toNat < Z.length, (Z.toArray.getD i.toNat (0, 0)) = Z[i.toNat] := fun i h1 h2 => by
    have h : i.toNat < Z.length := by rw [List.size_toArray] at h2; omega
    exact ⟨h, by simp [Array.getD, h]⟩
  obtain ⟨⟨q1, q2, q3⟩, q4⟩ := first_does (p := fun i => (return decide (L.1 < (Z.toArray.getD i.toNat (0, 0)).1) : Steps Bool)) (lo := 0) (hi := (Z.toArray.size : ℤ) - 1)
    (κ := 0) (N := n) (G := fun i => L.1 < (Z.toArray.getD i.toNat (0, 0)).1) (by rw [List.size_toArray]; omega) (by omega) (fun i _ _ => ⟨by simp, le_rfl⟩)
    (fun i j i1 ij j2 h => by
      obtain ⟨a1, a2⟩ := test i i1 (ij.trans j2)
      obtain ⟨b1, b2⟩ := test j (i1.trans ij) j2
      rw [a2] at h; rw [b2]
      exact h.trans_le (srt _ _ a1 b1 (by omega)))
  set k := (cutT Z.toArray L.1).val with hk
  change 0 ≤ k at q1
  change k ≤ _ at q2
  change ∀ i, 0 ≤ i → i ≤ _ → (k ≤ i ↔ _) at q3
  obtain ⟨t1, t2⟩ := takeT_spec Z.toArray L.2 Z.toArray.size k.toNat (by omega)
  have ev : (sliceT Z.toArray L).val = (takeT Z.toArray L.2 Z.toArray.size k.toNat).val := rfl
  have ec : (sliceT Z.toArray L).cost = (cutT Z.toArray L.1).cost + (takeT Z.toArray L.2 Z.toArray.size k.toNat).cost := rfl
  refine ⟨?_, ?_⟩
  · rw [ev, t1, List.toList_toArray, takeWhile_sorted _ (hZ.sublist (List.drop_sublist _ _))]
    have t0 : (Z.take k.toNat).filter (fun z => decide (L.1 < z.1 ∧ z.1 ≤ L.2)) = [] := by
      refine List.filter_eq_nil_iff.2 fun z hz => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      rw [List.length_take] at hi
      rw [List.getElem_take]
      have := (q3 (i : ℕ) (by omega) (by rw [List.size_toArray]; omega)).not.1 (by omega)
      obtain ⟨a1, a2⟩ := test (i : ℕ) (by omega) (by rw [List.size_toArray]; omega)
      rw [a2] at this
      simp only [Int.toNat_natCast] at this
      simp [this]
    conv_rhs => rw [← List.take_append_drop k.toNat Z, List.filter_append, t0, List.nil_append]
    refine List.filter_congr fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have := (q3 (k.toNat + i : ℕ) (by omega) (by rw [List.size_toArray]; omega)).1 (by omega)
    obtain ⟨a1, a2⟩ := test (k.toNat + i : ℕ) (by omega) (by rw [List.size_toArray]; omega)
    rw [a2] at this
    simp only [Int.toNat_natCast] at this
    simp [this]
  · rw [ec, ev]
    have : (cutT Z.toArray L.1).cost ≤ lg n * (0 + 1) + 1 := q4
    omega

/-! ### The points of the route -/

/-- "Only points with heights in `(x₋,x₊]` belong to the route."  All of them, by slots. -/
noncomputable def RouteData.points (D : RouteData r) (P : Finset Pt) : List Pt := pl (P.filter fun c => D.xm < c.2 ∧ c.2 ≤ D.xp)

theorem points_sorted (hP : OneEach P) : WaveLIS.Sorted (D.points P) := pl_sorted (hP.slotInj.subset (filter_subset _ _))

theorem points_slab (hP : OneEach P) (L : ℤ × ℤ) : (D.points P).filter (fun z => decide (L.1 < z.1 ∧ z.1 ≤ L.2)) = D.lst L P := by
  refine sorted_ext ((points_sorted hP).sublist List.filter_sublist) (Piece.list_sorted hP) fun c => ?_
  unfold RouteData.lst RouteData.points
  rw [List.mem_filter, mem_pl, mem_filter, Piece.mem_list]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1, ⟨h.2.1, h.1.2.1⟩, h.2.2, h.1.2.2⟩, fun h => ⟨⟨h.1, h.2.1.2, h.2.2.2⟩, h.2.1.1, h.2.2.1⟩⟩

theorem points_len (hP : OneEach P) (h0 : 0 ≤ D.xm) (h1 : D.xp ≤ n) : (D.points P).length ≤ n := by
  unfold RouteData.points
  rw [pl_length]
  have h3 : (P.filter fun c => D.xm < c.2 ∧ c.2 ≤ D.xp).card ≤ (Ioc (0 : ℤ) n).card := by
    refine card_le_card_of_injOn Prod.snd (fun c hc => ?_) fun c hc d hd e => ?_
    · have := (mem_filter.1 (mem_coe.1 hc)).2
      exact mem_coe.2 (mem_Ioc.2 ⟨h0.trans_lt this.1, this.2.trans h1⟩)
    · exact hP c (mem_filter.1 (mem_coe.1 hc)).1 d (mem_filter.1 (mem_coe.1 hd)).1 (.inr e)
  rw [Int.card_Ioc] at h3
  simpa using h3

/-- "each slot is in `O(1)` of them": all pieces together have at most `c₀ m` points. -/
theorem share {c₀ : ℕ} : ∀ {Z : List Pt} {Ps : List (ℤ × ℤ)}, (∀ c : ℤ, (Ps.filter fun L => L.1 < c ∧ c ≤ L.2).length ≤ c₀) →
    (Ps.map fun L => (Z.filter fun z => decide (L.1 < z.1 ∧ z.1 ≤ L.2)).length).sum ≤ c₀ * Z.length
  | [], Ps, _ => by simp
  | z :: Z, Ps, h => by
    have ih := share (Z := Z) h
    have one : ∀ Ps : List (ℤ × ℤ), (Ps.map fun L => ((z :: Z).filter fun z => decide (L.1 < z.1 ∧ z.1 ≤ L.2)).length).sum =
        (Ps.map fun L => (Z.filter fun z => decide (L.1 < z.1 ∧ z.1 ≤ L.2)).length).sum + (Ps.filter fun L => L.1 < z.1 ∧ z.1 ≤ L.2).length := by
      intro Ps
      induction Ps with
      | nil => rfl
      | cons L Ps ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
        by_cases c : L.1 < z.1 ∧ z.1 ≤ L.2
        · rw [List.filter_cons_of_pos (by simpa using c), List.filter_cons_of_pos (by simpa using c), List.length_cons, List.length_cons]; omega
        · rw [List.filter_cons_of_neg (by simpa using c), List.filter_cons_of_neg (by simpa using c)]; omega
    rw [one, List.length_cons, Nat.mul_succ]
    have := h z.1
    omega

end RangeLIS.PaperText.Below
