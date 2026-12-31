import RangeLIS.PaperText.FTilingDefs

/-!
# Lemma "Division" (a section of an earlier version of the text, `lem:tiling`): the counts
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {R S : ℕ} {X s c : ℤ} {T A K : Finset ℤ} {p q : ℤ × ℤ}

theorem mem_mainCuts : c ∈ mainCuts R S X T ↔ c = 0 ∨ c = X ∨ (0 ≤ c ∧ c ≤ X ∧ (S : ℤ) ^ 2 ∣ c) ∨
    (c ∈ T ∧ R ^ 2 ∣ rk T c) := by
  simp only [mainCuts, mem_union, mem_insert, mem_singleton, mem_filter, mem_Icc]; tauto

theorem zero_mem : 0 ∈ mainCuts R S X T := mem_mainCuts.2 (.inl rfl)
theorem X_mem : X ∈ mainCuts R S X T := mem_mainCuts.2 (.inr (.inl rfl))

theorem main_range (hX : 0 ≤ X) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ X) (h : c ∈ mainCuts R S X T) : 0 ≤ c ∧ c ≤ X := by
  rcases mem_mainCuts.1 h with rfl | rfl | h | h
  · exact ⟨le_rfl, hX⟩
  · exact ⟨hX, le_rfl⟩
  · exact ⟨h.1, h.2.1⟩
  · exact hT c h.1

/-- A set of cuts with all multiples of `S²` has only slabs with at most `S²` slots. -/
theorem slab_size (hS : 1 ≤ S) (hA : mainCuts R S X T ⊆ A) (hr : ∀ c ∈ A, 0 ≤ c ∧ c ≤ X) (hp : p ∈ slabs A) :
    p.2 - p.1 ≤ (S : ℤ) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_slabs.1 hp
  have hN : (0 : ℤ) < (S : ℤ) ^ 2 := by positivity
  have k1 := Int.lt_ediv_add_one_mul_self p.1 hN
  have k2 := Int.ediv_mul_le p.1 hN.ne'
  have k3 : (p.1 / (S : ℤ) ^ 2 + 1) * (S : ℤ) ^ 2 = p.1 / (S : ℤ) ^ 2 * (S : ℤ) ^ 2 + (S : ℤ) ^ 2 := by ring
  by_cases hm : (p.1 / (S : ℤ) ^ 2 + 1) * (S : ℤ) ^ 2 ≤ X
  · have := h4 _ (hA (mem_mainCuts.2 (.inr (.inr (.inl ⟨((hr _ h1).1.trans_lt k1).le, hm, Dvd.intro_left _ rfl⟩)))))
    omega
  · have := (hr _ h2).2
    omega

/-! ### Numbers of the sources -/

theorem rk_lt {x y : ℤ} (h : x < y) (hy : y ∈ T) : rk T x < rk T y :=
  card_lt_card ⟨fun t ht => by rw [mem_filter] at *; exact ⟨ht.1, ht.2.trans h.le⟩,
    fun hs => by have := (mem_filter.1 (hs (mem_filter.2 ⟨hy, le_rfl⟩))).2; omega⟩

theorem rk_pos {x : ℤ} (h : x ∈ T) : 1 ≤ rk T x := card_pos.2 ⟨x, mem_filter.2 ⟨h, le_rfl⟩⟩

theorem rk_le (T : Finset ℤ) (x : ℤ) : rk T x ≤ T.card := card_filter_le _ _

theorem exists_rk (W : Finset ℤ) : ∀ t, 1 ≤ t → t ≤ W.card → ∃ x ∈ W, rk W x = t := by
  induction W using Finset.induction_on_max with
  | empty => intro t h1 h2; rw [card_empty] at h2; omega
  | insert a W ha ih =>
    have hn : a ∉ W := fun h => lt_irrefl _ (ha a h)
    intro t h1 h2
    rw [card_insert_of_notMem hn] at h2
    rcases h2.eq_or_lt with rfl | h2
    · refine ⟨a, mem_insert_self _ _, ?_⟩
      unfold rk
      rw [filter_true_of_mem fun x hx => ?_, card_insert_of_notMem hn]
      rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (ha x hx).le
    · obtain ⟨x, hx, e⟩ := ih t h1 (by omega)
      refine ⟨x, mem_insert_of_mem hx, ?_⟩
      unfold rk at *
      rw [filter_insert, ite_eq_right (not_le.2 (ha x hx)), e]

/-- "the `⌊r/R²⌋ ≤ R` sources on main cuts". -/
theorem marked_card (hR : 1 ≤ R) (hr : T.card ≤ R ^ 3) : (T.filter fun t => R ^ 2 ∣ rk T t).card ≤ R := by
  have h2 : 0 < R ^ 2 := by positivity
  have : (T.filter fun t => R ^ 2 ∣ rk T t).card ≤ (Icc 1 R).card := by
    refine card_le_card_of_injOn (fun t => rk T t / R ^ 2) (fun t ht => ?_) fun x hx y hy h => ?_
    · obtain ⟨h1, k, hk⟩ := mem_filter.1 ht
      have k1 := rk_pos h1
      have k2 := (rk_le T t).trans hr
      simp only [coe_Icc, Set.mem_Icc]
      rw [hk, Nat.mul_div_cancel_left _ h2]
      constructor
      · by_contra h0
        have : k = 0 := by omega
        rw [this] at hk; omega
      · by_contra h0
        have : R ^ 2 * (R + 1) ≤ R ^ 2 * k := Nat.mul_le_mul_left _ (by omega)
        have e : R ^ 2 * (R + 1) = R ^ 3 + R ^ 2 := by ring
        omega
    · obtain ⟨x1, k, hk⟩ := mem_filter.1 hx
      obtain ⟨y1, k', hk'⟩ := mem_filter.1 hy
      simp only [hk, hk', Nat.mul_div_cancel_left _ h2] at h
      rcases lt_trichotomy x y with c | c | c
      · have := rk_lt c y1; rw [hk, hk', h] at this; omega
      · exact c
      · have := rk_lt c x1; rw [hk, hk', h] at this; omega
  simpa using this

/-- "the multiples of `S²` give at most `12R` pieces, and the sources on main cuts give at most `R` more". -/
theorem main_card (hR : 1 ≤ R) (hS : 1 ≤ S) (hX0 : 0 ≤ X) (hX : X ≤ 12 * (R * S ^ 2 : ℕ)) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ X) :
    (slabs (mainCuts R S X T)).card ≤ 12 * R + (T.filter fun t => R ^ 2 ∣ rk T t).card := by
  have hN : (0 : ℤ) < (S : ℤ) ^ 2 := by positivity
  have h1 : (slabs (mainCuts R S X T)).card ≤ ((mainCuts R S X T).erase 0).card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq h => slab_right hp hq h
    obtain ⟨k1, k2, k3, -⟩ := mem_slabs.1 hp
    have := (main_range hX0 hT k1).1
    exact mem_coe.2 (mem_erase.2 ⟨by omega, k2⟩)
  have h2 : (mainCuts R S X T).erase 0 ⊆ ((range (12 * R)).image fun k : ℕ => min (((k : ℤ) + 1) * (S : ℤ) ^ 2) X) ∪
      T.filter fun t => R ^ 2 ∣ rk T t := by
    intro c hc
    obtain ⟨c0, hc⟩ := mem_erase.1 hc
    push_cast at hX
    rcases mem_mainCuts.1 hc with h | h | ⟨p1, p2, k, hk⟩ | h
    · exact absurd h c0
    · refine mem_union_left _ (mem_image.2 ⟨12 * R - 1, mem_range.2 (by omega), ?_⟩)
      have : ((12 * R - 1 : ℕ) : ℤ) + 1 = 12 * R := by omega
      rw [this, h, min_eq_right (by nlinarith)]
    · have k1 : 0 < k := by
        by_contra hn
        have : (S : ℤ) ^ 2 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (by omega)
        omega
      have k2 : k ≤ 12 * R := by
        by_contra hn
        have : (S : ℤ) ^ 2 * (12 * R + 1) ≤ (S : ℤ) ^ 2 * k := mul_le_mul_of_nonneg_left (by omega) hN.le
        nlinarith
      refine mem_union_left _ (mem_image.2 ⟨(k - 1).toNat, mem_range.2 (by omega), ?_⟩)
      have : (((k - 1).toNat : ℕ) : ℤ) + 1 = k := by omega
      rw [this, mul_comm, ← hk, min_eq_left p2]
    · exact mem_union_right _ (mem_filter.2 h)
  refine h1.trans ((card_le_card h2).trans ((card_union_le _ _).trans ?_))
  have := card_image_le (s := range (12 * R)) (f := fun k : ℕ => min (((k : ℤ) + 1) * (S : ℤ) ^ 2) X)
  rw [card_range] at this
  omega

/-- "A fine piece begins at a source, so there are at most `r` of them." -/
theorem fine_card : (finePieces R S X T).card ≤ T.card := by
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h =>
    slab_left (mem_filter.1 hp).1 (mem_filter.1 hq).1 h
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  exact mem_coe.2 ((mem_union.1 (mem_slabs.1 h1).1).resolve_left h2)

/-- "each slot is in at most two pieces". -/
theorem slot_card (c : ℤ) : ((slabs (mainCuts R S X T) ∪ finePieces R S X T).filter
    fun p => p.1 < c ∧ c ≤ p.2).card ≤ 2 := by
  rw [filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_) <;> rw [card_le_one] <;> intro p hp q hq
  · rw [mem_filter] at hp hq; exact slab_slot hp.1 hq.1 hp.2 hq.2
  · unfold finePieces at hp hq
    rw [mem_filter, mem_filter] at hp hq; exact slab_slot hp.1.1 hq.1.1 hp.2 hq.2

/-! ### The sources inside of one main piece -/

/-- The sources strictly between the main cut `u` and the next one. -/
def inside (R S : ℕ) (X : ℤ) (T : Finset ℤ) (u : ℤ) : Finset ℤ :=
  T.filter fun t => u < t ∧ ∀ c' ∈ mainCuts R S X T, u < c' → t < c'

/-- "Among `R²` consecutive sources one lies on a main cut.  So fewer than `R²` sources lie strictly inside a main
piece". -/
theorem inside_card (hR : 1 ≤ R) (u : ℤ) : (inside R S X T u).card < R ^ 2 := by
  by_contra hn
  have h2 : 0 < R ^ 2 := by positivity
  set W := inside R S X T u with hW
  have hm := Nat.mod_lt (rk T u) h2
  obtain ⟨x, hx, e⟩ := exists_rk W (R ^ 2 - rk T u % R ^ 2) (by omega) ((Nat.sub_le _ _).trans (not_lt.1 hn))
  have hx' := mem_filter.1 hx
  have key : rk T x = rk T u + rk W x := by
    unfold rk
    rw [← card_union_of_disjoint]
    · congr 1
      ext t
      rw [mem_union, mem_filter, mem_filter, mem_filter, hW, inside, mem_filter]
      constructor
      · rintro ⟨t1, t2⟩
        rcases le_or_gt t u with c | c
        · exact .inl ⟨t1, c⟩
        · exact .inr ⟨⟨t1, c, fun c' h1 h2 => t2.trans_lt (hx'.2.2 c' h1 h2)⟩, t2⟩
      · rintro (⟨t1, t2⟩ | ⟨⟨t1, -⟩, t2⟩)
        · exact ⟨t1, t2.trans hx'.2.1.le⟩
        · exact ⟨t1, t2⟩
    · rw [disjoint_left]
      intro t h1 h2
      have h1 := (mem_filter.1 h1).2
      have h2 := (mem_filter.1 (mem_filter.1 h2).1).2.1
      omega
  have dv : R ^ 2 ∣ rk T x := by
    rw [key, e]
    refine ⟨rk T u / R ^ 2 + 1, ?_⟩
    have := Nat.div_add_mod (rk T u) (R ^ 2)
    rw [Nat.mul_add, Nat.mul_one]; omega
  exact lt_irrefl _ (hx'.2.2 x (mem_mainCuts.2 (.inr (.inr (.inr ⟨hx'.1, dv⟩)))) hx'.2.1)

end RangeLIS.PaperText.Below
