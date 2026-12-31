module

public import RangeLIS.BelowHalf.CertLayer
public import RangeLIS.BelowHalf.PartTree

/-!
# Range LIS with both operations below `√n`, part 6: how many ranks have a layer that attains

* `through_le`: no offer is better than the score. `attains_of_chain`: a mark on a best chain of the present points attains.
* **`bad_ranks`**: the counting inside one test, without any chance. Points `Z` at birth with longest chain `H`, present points `Y` that differ
  in at most `k` places of the box, `B k ≤ H`, and a pair that had lost at most `2 H / B` at birth. Then at most `4 H / B` of the ranks `1 … H` have a
  layer that does not attain. (the proof on paper counts `5 H / B`: it subtracts erased and new points separately, each with the bound for both together.)

From phases to `Apart`, from draws to `Cert`, and two versions: `CertTicket.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeBlock (rank)
open DynLIS.CubeBlock.K2 (rank_lt)

variable {B H k : ℕ} {Z Y : List Point} {x₀ x₁ i j : ℤ}

/-! ### Offers -/

theorem through_le (hY : Sorted Y) {p : Point} (h1 : x₀ ≤ p.1) (h2 : p.1 ≤ x₁) (h3 : i ≤ p.2) (h4 : p.2 ≤ j) :
    through Y x₀ x₁ p i j ≤ strip Y x₀ x₁ i j :=
  WaveLIS.score_join hY (show ((x₀, i) : Point) ≤ p from ⟨h1, h3⟩) (show p ≤ ((x₁, j) : Point) from ⟨h2, h4⟩)

theorem attains_of_chain (hY : Sorted Y) {C M : List Point} (hC : WaveLIS.Fits Y (x₀, i) (x₁, j) C) (e : strip Y x₀ x₁ i j = C.length) {p : Point} (hp : p ∈ C)
    (hM : p ∈ M) : Attains Y x₀ x₁ M i j := by
  obtain ⟨-, d, le⟩ := hC.2 p hp
  refine ⟨p, hM, d.2.le, le.2, le_antisymm (through_le hY d.1.le le.1 d.2.le le.2) ?_⟩
  rw [e]
  refine WaveLIS.score_split hY hC fun r hr => ?_
  rcases List.Pairwise.forall_of_forall_of_flip (R := fun a b : Point => a = b ∨ DynLIS.Dom a b ∨ DynLIS.Dom b a) (fun _ _ => Or.inl rfl)
    (hC.1.imp fun h => Or.inr (Or.inl h)) (hC.1.imp fun h => Or.inr (Or.inr h)) hr hp with h | h | h
  · exact Or.inl h.le
  · exact Or.inl ⟨h.1.le, h.2.le⟩
  · exact Or.inr h

/-! ### Counting -/

theorem nodup_sorted (h : Sorted Z) : Z.Nodup := h.imp fun h e => h.ne (congrArg Prod.fst e)

theorem filter_split {α : Type} (l : List α) (q : α → Bool) : (l.filter q).length + (l.filter fun x => !q x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : q x <;> simp [h] <;> omega

theorem length_le_of_subset {l l' : List Point} (h : l.Nodup) (s : ∀ x ∈ l, x ∈ l') : l.length ≤ l'.length := (h.subperm s).length_le

/-- Of a chain of `X` inside the box at most as many points are missing in `Y` as differ there. -/
theorem kept_part {X : List Point} {u v p q : Point} (h1 : u ≤ p) (h2 : q ≤ v) {C : List Point} (hC : WaveLIS.Fits X p q C) (hX : Sorted X) :
    C.length ≤ (C.filter fun z => decide (z ∈ Y)).length + ((boxOf u v X).filter fun z => decide (z ∉ Y)).length := by
  have e := filter_split C fun z => decide (z ∈ Y)
  have nd : C.Nodup := hC.1.imp fun h e => h.1.ne (congrArg Prod.fst e)
  have : (C.filter fun z => !decide (z ∈ Y)).length ≤ ((boxOf u v X).filter fun z => decide (z ∉ Y)).length := by
    refine length_le_of_subset (nd.filter _) fun z hz => ?_
    obtain ⟨m, hn⟩ := List.mem_filter.1 hz
    obtain ⟨mX, d, le⟩ := hC.2 z m
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨mX, ?_⟩, by simpa using hn⟩
    exact decide_eq_true ⟨h1.1.trans_lt d.1, h1.2.trans_lt d.2, le.1.trans h2.1, le.2.trans h2.2⟩
  omega

theorem fits_part {X Y : List Point} {p q : Point} {C : List Point} (hC : WaveLIS.Fits X p q C) :
    WaveLIS.Fits Y p q (C.filter fun z => decide (z ∈ Y)) :=
  ⟨hC.1.filter _, fun z hz => by
    obtain ⟨m, hn⟩ := List.mem_filter.1 hz
    exact ⟨of_decide_eq_true hn, (hC.2 z m).2⟩⟩

/-- The ranks whose layer is discarded. -/
theorem discarded (hH : 0 < H) (R : Finset ℕ) (hR : ∀ r ∈ R, B * Z.length < (level Z r).length * H) (hz : 0 < Z.length) : B * R.card ≤ H := by
  have sum : ∑ r ∈ R, (level Z r).length ≤ Z.length := by
    have : ∀ Z' : List Point, ∑ r ∈ R, (Z'.filter fun p => decide (rank Z p = r)).length ≤ Z'.length := by
      intro Z'
      induction Z' with
      | nil => simp
      | cons p Z' ih =>
        have e : ∀ r, ((p :: Z').filter fun p => decide (rank Z p = r)).length = (Z'.filter fun p => decide (rank Z p = r)).length + if rank Z p = r then 1 else 0 :=
          fun r => by rw [List.filter_cons]; by_cases h : rank Z p = r <;> simp [h]
        simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, List.length_cons]
        split_ifs <;> omega
    exact this Z
  have : R.card * (B * Z.length) ≤ Z.length * H := by
    calc _ = ∑ _r ∈ R, B * Z.length := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ R, (level Z r).length * H := Finset.sum_le_sum fun r hr => (hR r hr).le
      _ = (∑ r ∈ R, (level Z r).length) * H := by rw [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right H sum
  refine Nat.le_of_mul_le_mul_left ?_ hz
  calc Z.length * (B * R.card) = R.card * (B * Z.length) := by ring
    _ ≤ _ := this

/-- **At most `4 H / B` ranks have a layer that does not attain.** -/
theorem bad_ranks (hZ : Sorted Z) (hY : Sorted Y) {l w : ℤ} (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁ ∧ l < z.2 ∧ z.2 ≤ w) (hH : H = DynLIS.lis (Z.map Prod.snd))
    (hi : l ≤ i) (hj : j ≤ w) (old : B * (H - strip Z x₀ x₁ i j) ≤ 2 * H) (ap : Apart (x₀, l) (x₁, w) k Z Y) (hk : B * k ≤ H) :
    B * ((Finset.Icc 1 H).filter fun r => ¬ Attains Y x₀ x₁ (layer B H Z r) i j).card ≤ 4 * H := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · subst h0; simp
  have hz : 0 < Z.length := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [List.length_eq_zero_iff.1 h] at hH
    exact hpos.ne' hH
  have b1 : ((x₀, l) : Point) ≤ (x₀, i) := ⟨le_rfl, hi⟩
  have b2 : ((x₁, j) : Point) ≤ (x₁, w) := ⟨le_rfl, hj⟩
  -- a best chain at birth, what is left of it, a best chain now, and its old members
  obtain ⟨C, hC, eC⟩ := WaveLIS.realize hZ (x₀, i) (x₁, j)
  have c1 := kept_part (Y := Y) b1 b2 hC hZ
  have c2 := WaveLIS.fits_le hY (fits_part (Y := Y) hC)
  obtain ⟨D, hD, eD⟩ := WaveLIS.realize hY (x₀, i) (x₁, j)
  have c3 := kept_part (Y := Z) b1 b2 hD hY
  have fE := fits_part (Y := Z) hD
  set E := D.filter fun z => decide (z ∈ Z)
  have persist : strip Z x₀ x₁ i j ≤ E.length + k := by
    unfold Apart at ap
    unfold strip
    rw [eD] at c2
    rw [eC]
    omega
  -- their ranks are different
  have inj : (E.map (rank Z)).Nodup := List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {p q} hp _ d => (rank_lt hZ (fE.2 p hp).1 d).ne) fE.1)
  set A := (E.map (rank Z)).toFinset
  have cA : A.card = E.length := by rw [List.toFinset_card_of_nodup inj, List.length_map]
  have sA : A ⊆ Finset.Icc 1 H := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hr)
    rw [hH]; exact Finset.mem_Icc.2 (rank_le hZ (fE.2 p hp).1)
  set U := (Finset.Icc 1 H).filter fun r => B * Z.length < (level Z r).length * H
  have cU : B * U.card ≤ H := discarded hpos U (fun r hr => (Finset.mem_filter.1 hr).2) hz
  have cover : ((Finset.Icc 1 H).filter fun r => ¬ Attains Y x₀ x₁ (layer B H Z r) i j) ⊆ (Finset.Icc 1 H \ A) ∪ U := fun r hr => by
    obtain ⟨m, bad⟩ := Finset.mem_filter.1 hr
    by_cases hu : B * Z.length < (level Z r).length * H
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨m, hu⟩)
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨m, fun ha => bad ?_⟩)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact attains_of_chain hY hD eD (List.mem_of_mem_filter hp) (mem_layer.2 ⟨not_lt.1 hu, (fE.2 p hp).1, rfl⟩)
  have cnt := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset sA, Nat.card_Icc, cA, Nat.add_sub_cancel] at cnt
  have le : E.length ≤ H := by
    have := Finset.card_le_card sA
    rwa [Nat.card_Icc, cA, Nat.add_sub_cancel] at this
  have m := Nat.mul_le_mul_left B cnt
  rw [Nat.mul_add] at m
  have p' : (B : ℤ) * strip Z x₀ x₁ i j ≤ B * (E.length + k) := mul_le_mul_of_nonneg_left persist (Int.natCast_nonneg B)
  zify [le] at m cU hk ⊢
  rw [mul_sub] at m old
  rw [mul_add] at p'
  linarith

end RangeLIS.BelowHalf
