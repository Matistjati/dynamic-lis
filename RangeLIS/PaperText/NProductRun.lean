import RangeLIS.PaperText.NProduct
import RangeLIS.CubeBlock.StripGlue

/-! # app-strip, "Products": the program for the product of two permutations

"For any two permutations `π'`, `π''` of `{1,…,N}` there is exactly one permutation `π`, which we call their *product*, with (product), and it can be computed in `O(N log N)` time. The formal
proof does not assume this. It contains a program for it, a version of Tiskin's."

The program is `K6.glue`, the one that the build of a strip calls: it sorts the pairs `(ξ, π'(ξ))` by `ξ` and the pairs `(x, π''(x))` by `π''(x)`, and calls `ant`. `product_run`: it returns the pairs of
the product, in at most `(2N+1)(4k+12(B+1)+10)` steps with `N ≤ 2^k`, `N < 2^B`. `product_unique`: there is only one. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Strip

open RangeLIS RangeLIS.Steps DynLIS.CubeBlock

variable {N : ℕ} {π' π'' π : ℕ → ℕ}

/-- The pairs `(ξ, π(ξ))`. -/
def pairs (N : ℕ) (π : ℕ → ℕ) : List (ℤ × ℤ) := (List.range' 1 N).map fun ξ : ℕ => ((ξ : ℤ), (π ξ : ℤ))

theorem card_range (p : ℕ → Bool) : ((List.range' 1 N).filter p).length = ((Finset.Icc 1 N).filter fun ξ => p ξ = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range' (s := 1) (n := N)).filter _)]
  congr 1; ext z
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Finset.mem_filter, Finset.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- The row view of a permutation. -/
def rows (N : ℕ) (π : ℕ → ℕ) : View := (List.range' 1 N).map fun ξ => (ξ, some (π ξ))

theorem rsum_rows {a : View} (h : a.Perm (rows N π)) (s t : ℕ) : rsum a (s + 1) (t + 1) = Sig N π s t := by
  unfold rsum
  rw [(h.filter _).length_eq]
  unfold rows Sig
  rw [List.filter_map, List.length_map, card_range]
  congr 1; ext z
  simp only [Function.comp_apply, oLt, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem csum_cols {b : View} (h : b.Perm ((List.range' 1 N).map fun x => (π x, some x))) (x t : ℕ) : csum b (x + 1) (t + 1) = Sig N π x t := by
  unfold csum
  rw [(h.filter _).length_eq]
  unfold Sig
  rw [List.filter_map, List.length_map, card_range]
  congr 1; ext z
  simp only [Function.comp_apply, oGe, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem sig_zero (h : Set.BijOn π (Set.Icc 1 N) (Set.Icc 1 N)) {t : ℕ} (ht : t ≤ N) : Sig N π 0 t = t := by
  have := sig_split h (Nat.zero_le N) ht; simpa using this

/-- From the counts to a permutation. -/
theorem bij_of_count (h1 : ∀ ξ, 1 ≤ ξ → ξ ≤ N → 1 ≤ π ξ ∧ π ξ ≤ N) (h : ∀ t ≤ N, Sig N π 0 t = t) : Set.BijOn π (Set.Icc 1 N) (Set.Icc 1 N) := by
  have maps : ∀ x ∈ Finset.Icc 1 N, π x ∈ Finset.Icc 1 N := fun x hx => Finset.mem_Icc.2 (h1 x (Finset.mem_Icc.1 hx).1 (Finset.mem_Icc.1 hx).2)
  have surj : Set.SurjOn π (Finset.Icc 1 N : Finset ℕ) (Finset.Icc 1 N : Finset ℕ) := by
    intro y hy
    obtain ⟨y1, y2⟩ := Finset.mem_Icc.1 (Finset.mem_coe.1 hy)
    by_contra hn
    have e : Sig N π 0 y = Sig N π 0 (y - 1) := by
      unfold Sig; congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine and_congr_right fun ⟨a, b⟩ => ⟨fun c => ?_, fun c => by omega⟩
      have : π z ≠ y := fun e => hn ⟨z, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, b⟩), e⟩
      omega
    rw [h y y2, h (y - 1) (by omega)] at e; omega
  have inj := Finset.injOn_of_surjOn_of_card_le π maps surj le_rfl
  rw [Finset.coe_Icc] at surj inj
  exact ⟨fun x hx => h1 x hx.1 hx.2, inj, surj⟩

/-- **The program for the product.** The factors come as lists of pairs in any order. -/
theorem product_run (h' : Set.BijOn π' (Set.Icc 1 N) (Set.Icc 1 N)) (h'' : Set.BijOn π'' (Set.Icc 1 N) (Set.Icc 1 N)) {x y : Cells} (hx : x.Perm (pairs N π'))
    (hy : y.Perm (pairs N π'')) {B k : ℕ} (hB : N < 2 ^ B) (hk : N ≤ 2 ^ k) :
    ∃ π, IsProduct N π' π'' π ∧ (K6.glue B 0 x y).val = pairs N π ∧ (K6.glue B 0 x y).cost ≤ (2 * N + 1) * (4 * k + 12 * (B + 1) + 10) := by
  have lx : x.length = N := by rw [hx.length_eq]; simp [pairs]
  have ly : y.length = N := by rw [hy.length_eq]; simp [pairs]
  simp only [K6.glue, val_bind, cost_bind, val_lenL, cost_lenL, val_mapL, cost_mapL, val_ofPair, cost_ofPair, List.length_map]
  -- the two sorted views
  have pa : (x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat)).Perm (rows N π') := by
    refine (hx.map _).trans (List.Perm.of_eq ?_)
    unfold pairs rows; rw [List.map_map]; exact List.map_congr_left fun ξ _ => by simp
  have pb : (y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat)).Perm ((List.range' 1 N).map fun x => (π'' x, some x)) := by
    refine (hy.map _).trans (List.Perm.of_eq ?_)
    unfold pairs; rw [List.map_map]; exact List.map_congr_left fun ξ _ => by simp
  have ndA : ((x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat)).map Prod.fst).Nodup := by
    rw [(pa.map _).nodup_iff]; unfold rows; rw [List.map_map]
    exact (List.nodup_range' (s := 1) (n := N)).map fun a b e => e
  have ndB : ((y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat)).map Prod.fst).Nodup := by
    rw [(pb.map _).nodup_iff, List.map_map]
    refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.nodup_range' (s := 1) (n := N))
    rw [List.mem_range'_1] at ha hb
    exact h''.injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
  have sA := K6.sorted_view ndA; have sB := K6.sorted_view ndB
  have ca := msort_cost KP.fstLe (x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat)).length k (x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat)) (by rw [List.length_map, lx]; exact hk)
  have cb := msort_cost KP.fstLe (y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat)).length k (y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat)) (by rw [List.length_map, ly]; exact hk)
  have qa := (msort_perm KP.fstLe (x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat)).length (x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat))).trans pa
  have qb := (msort_perm KP.fstLe (y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat)).length (y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat))).trans pb
  simp only [List.length_map] at sA sB ca cb qa qb ⊢
  generalize msort KP.fstLe x.length (x.map fun c => ((c.1 + 0).toNat, some (c.2 + 0).toNat)) = a at *
  generalize msort KP.fstLe y.length (y.map fun c => ((c.2 + 0).toNat, some (c.1 + 0).toNat)) = b at *
  have la : a.1.length = N := by rw [qa.length_eq]; simp [rows]
  have lb : b.1.length = N := by rw [qb.length_eq]; simp
  have mA : (a.1.filterMap Prod.snd).Perm ((List.range' 1 N).map π') := by
    refine (qa.filterMap _).trans (List.Perm.of_eq ?_); unfold rows; rw [List.filterMap_map]; exact congrFun (List.filterMap_eq_map (f := π')) _
  have mB : (b.1.filterMap Prod.snd).Perm (List.range' 1 N) := by
    refine (qb.filterMap _).trans (List.Perm.of_eq ?_); rw [List.filterMap_map]; exact List.filterMap_some
  have hyp : AntHyp B 0 a.1 b.1 := by
    refine ⟨sA, sB, ?_, mB.nodup_iff.2 (List.nodup_range' (s := 1)), fun z hz => ?_, fun z hz => ?_⟩
    · rw [mA.nodup_iff]
      refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.nodup_range' (s := 1) (n := N))
      rw [List.mem_range'_1] at ha hb
      exact h'.injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mA.mem_iff.1 hz)
      rw [List.mem_range'_1] at hw
      have := h'.mapsTo (show w ∈ Set.Icc 1 N from ⟨by omega, by omega⟩)
      have := this.2; omega
    · have := mB.mem_iff.1 hz; rw [List.mem_range'_1] at this; omega
  obtain ⟨f1, -, f3⟩ := ant_correct hyp
  have cc := ant_cost B 0 a.1 b.1
  rw [la, lb] at cc
  generalize ant B 0 a.1 b.1 = r at *
  have lr : r.1.1.length = N := by rw [← la]; simpa using congrArg List.length f1
  -- the rows of the product are `1, …, N`
  have fr : r.1.1.map Prod.fst = List.range' 1 N := by
    rw [f1]
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega) sA (List.pairwise_lt_range' (s := 1)) ?_
    refine (qa.map _).trans (List.Perm.of_eq ?_); unfold rows; rw [List.map_map]; exact List.map_id _
  -- the sums of the product, for `x` in the place of every middle index
  have low : ∀ s t x, rsum r.1.1 (s + 1) (t + 1) ≤ Sig N π' s x + Sig N π'' x t := fun s t x => by
    have := (f3 (s + 1) (t + 1)).1.1 (x + 1); rwa [rsum_rows qa, csum_cols qb] at this
  have att : ∀ s t, ∃ x ≤ N, rsum r.1.1 (s + 1) (t + 1) = Sig N π' s x + Sig N π'' x t := fun s t => by
    obtain ⟨j, hj⟩ := (f3 (s + 1) (t + 1)).1.2
    have e0 : ∀ i, rsum a.1 i 0 = 0 := fun i => by
      unfold rsum; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; rintro ⟨u, _ | v⟩ _ <;> simp [oLt]
    rcases j with _ | j
    · refine ⟨0, Nat.zero_le _, le_antisymm (low s t 0) ?_⟩
      rw [hj, e0, ← csum_cols qb 0 t]
      have z : Sig N π' s 0 = 0 := by
        unfold Sig; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw
        have := (h'.mapsTo (show w ∈ Set.Icc 1 N from ⟨by have := (Finset.mem_Ioc.1 hw).1; omega, (Finset.mem_Ioc.1 hw).2⟩)).1; omega
      rw [z]
      refine Nat.add_le_add_left ?_ _
      unfold csum
      refine List.Sublist.length_le (List.monotone_filter_right _ fun ⟨u, o⟩ ho => ?_)
      rcases o with _ | v <;> simp_all [oGe]
    · rw [rsum_rows qa, csum_cols qb] at hj
      by_cases hjN : j ≤ N
      · exact ⟨j, hjN, hj⟩
      · refine ⟨N, le_rfl, le_antisymm (low s t N) ?_⟩
        rw [hj]
        have z : Sig N π'' N t = 0 := by unfold Sig; simp
        rw [z, Nat.add_zero]
        refine le_trans (b := Sig N π' s j) (Finset.card_le_card fun w hw => ?_) (Nat.le_add_right _ _)
        obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
        have := (h'.mapsTo (show w ∈ Set.Icc 1 N from ⟨by have := (Finset.mem_Ioc.1 w1).1; omega, (Finset.mem_Ioc.1 w1).2⟩)).2
        exact Finset.mem_filter.2 ⟨w1, by omega⟩
  -- from row `0` on every count is full
  have full : ∀ t ≤ N, rsum r.1.1 1 (t + 1) = t := fun t ht => by
    obtain ⟨x, hx, e⟩ := att 0 t
    have l := low 0 t 0
    rw [Nat.zero_add] at l e
    rw [sig_zero h' (Nat.zero_le N), sig_zero h'' ht] at l
    rw [sig_zero h' hx] at e
    have s := sig_split h'' hx ht
    have : ((Finset.Icc 1 x).filter fun ξ => π'' ξ ≤ t).card ≤ x := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    omega
  have all : ∀ e ∈ r.1.1, 1 ≤ e.1 ∧ oLt e.2 (N + 1) = true := by
    have h : (r.1.1.filter fun e => decide (1 ≤ e.1) && oLt e.2 (N + 1)).length = r.1.1.length := by rw [lr]; exact full N le_rfl
    rw [List.length_filter_eq_length_iff] at h
    intro e he; have := h e he; rwa [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → ℕ, r.1.1 = rows N π := by
    refine ⟨fun ξ => (r.1.1.getD (ξ - 1) (0, none)).2.getD 0, List.ext_getElem (by simp [rows, lr]) fun i h1 h2 => ?_⟩
    have h3 : i < (r.1.1.map Prod.fst).length := by rw [List.length_map]; exact h1
    have e1 : (r.1.1[i]).1 = 1 + i := by
      have : (r.1.1.map Prod.fst)[i] = (List.range' 1 N)[i]'(by rw [← fr]; exact h3) := by congr 1
      rw [List.getElem_map, List.getElem_range'] at this; omega
    have e2 := (all _ (List.getElem_mem h1)).2
    have e3 : (r.1.1.getD (1 + i - 1) (0, none)) = r.1.1[i] := by rw [show 1 + i - 1 = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    have e4 : ∀ f : ℕ → ℕ, ∀ h : i < (rows N f).length, (rows N f)[i] = (1 + i, some (f (1 + i))) := fun f h => by simp [rows]
    rw [e4, e3]
    generalize r.1.1[i] = z at *
    obtain ⟨u, _ | v⟩ := z
    · simp [oLt] at e2
    · dsimp only at e1; rw [e1]; simp
  have sg : ∀ s t, rsum r.1.1 (s + 1) (t + 1) = Sig N π s t := fun s t => rsum_rows (List.Perm.of_eq hπ) s t
  have rng : ∀ ξ, 1 ≤ ξ → ξ ≤ N → 1 ≤ π ξ ∧ π ξ ≤ N := fun ξ h1 h2 => by
    have m : (ξ, some (π ξ)) ∈ r.1.1 := by rw [hπ]; exact List.mem_map.2 ⟨ξ, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩
    have a1 := (all _ m).2; simp only [oLt, decide_eq_true_eq] at a1
    refine ⟨?_, by omega⟩
    have z : Sig N π 0 0 = 0 := by rw [← sg]; exact full 0 (Nat.zero_le _)
    unfold Sig at z; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at z
    have := z (Finset.mem_Ioc.2 ⟨by omega, h2⟩); omega
  refine ⟨π, ⟨bij_of_count rng fun t ht => by rw [← sg]; exact full t ht, fun s _ t _ x _ => by rw [← sg]; exact low s t x, fun s _ t _ => ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := att s t; exact ⟨x, hx, by rw [← sg]; exact e⟩
  · rw [hπ]; unfold rows pairs; rw [List.map_map]; exact List.map_congr_left fun ξ _ => by simp
  · rw [lx, ly, la, lb, lr] at *
    have e : (2 * N + 1) * (4 * k + 12 * (B + 1) + 10) = 4 * N * k + 4 * N * k + 4 * k + 12 * (N + N) * (B + 1) + 12 * (B + 1) + 10 * (2 * N + 1) := by ring
    rw [e]; omega

/-- "there is exactly one permutation". -/
theorem product_unique {ρ : ℕ → ℕ} (h1 : IsProduct N π' π'' π) (h2 : IsProduct N π' π'' ρ) : ∀ ξ, 1 ≤ ξ → ξ ≤ N → π ξ = ρ ξ := by
  have e : ∀ s ≤ N, ∀ t ≤ N, Sig N π s t = Sig N ρ s t := fun s hs t ht => by
    obtain ⟨x, hx, a⟩ := h1.eq s hs t ht; obtain ⟨y, hy, b⟩ := h2.eq s hs t ht
    have := h1.le s hs t ht y hy; have := h2.le s hs t ht x hx; omega
  have one : ∀ (σ : ℕ → ℕ) ξ t, 1 ≤ ξ → ξ ≤ N → Sig N σ (ξ - 1) t = Sig N σ ξ t + if σ ξ ≤ t then 1 else 0 := fun σ ξ t h1 h2 => by
    unfold Sig
    have : Finset.Ioc (ξ - 1) N = insert ξ (Finset.Ioc ξ N) := by ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  intro ξ x1 x2
  have r1 := (h1.bij.mapsTo (show ξ ∈ Set.Icc 1 N from ⟨x1, x2⟩)).2; have r2 := (h2.bij.mapsTo (show ξ ∈ Set.Icc 1 N from ⟨x1, x2⟩)).2
  have key : ∀ t ≤ N, π ξ ≤ t ↔ ρ ξ ≤ t := fun t ht => by
    have a := one π ξ t x1 x2; have b := one ρ ξ t x1 x2
    rw [e _ (by omega) t ht, e _ x2 t ht] at a
    split_ifs at a b <;> first | (exact iff_of_true ‹_› ‹_›) | (exact iff_of_false ‹_› ‹_›) | omega
  have a := (key _ r1).1 le_rfl; have b := (key _ r2).2 le_rfl; omega

end RangeLIS.PaperText.Cube.Strip
