import RangeLIS.Curve.SDefs

/-!
# S1: paths through a product, and the least optimal path

**Paper:** `lem:path-order`.  `product_ways` belongs to `lem:path-order`; `canon_exists` belongs to `lem:path-order`; `canon_ordered` belongs to `lem:path-order`.

"For any two feasible paths the componentwise lower and upper paths are feasible, by retaining an ordered edge or uncrossing an inversion.  The sum of their values does not decrease." (`uncross`, `Walk.min`, `Walk.max`, `sum_uncross`.)  All of S1 follows from this.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat)

variable {F : ℤ → ℤ → Prop} {M : Mat} {f : ℕ → Factor} {n : ℕ} {D : Bool → Mat} {d : Bool} {i j i' j' : ℤ} {P Q : ℕ → ℤ}

/-! ### Domains -/

theorem Crossed.and {G : ℤ → ℤ → Prop} (h : Crossed F) (h' : Crossed G) : Crossed fun x j => F x j ∧ G x j := fun a b c d hab hcd h1 h2 x j hx hx' hj hj' =>
  ⟨h a b c d hab hcd h1.1 h2.1 x j hx hx' hj hj', h' a b c d hab hcd h1.2 h2.2 x j hx hx' hj hj'⟩

/-- The domains of the text. -/
theorem crossed_ways {g h : ℤ → ℤ} (hg : Monotone g) (hh : Monotone h) (b : Box) :
    Crossed b.Has ∧ Crossed (fun x j => b.Has x j ∧ g x ≤ h j) ∧ Crossed fun x j => b.Has x j ∧ h j ≤ g x := by
  have hb : Crossed b.Has := fun a a' c c' _ _ h1 h2 x j hx hx' hj hj' => ⟨⟨h1.1.1.trans hx, hx'.trans h2.1.2⟩, h2.2.1.trans hj, hj'.trans h1.2.2⟩
  exact ⟨hb, hb.and fun a a' c c' _ _ _ h2 x j _ hx' hj _ => (hg hx').trans (h2.trans (hh hj)), hb.and fun a a' c c' _ _ h1 _ x j hx _ _ hj' => (hh hj').trans (h1.trans (hg hx))⟩

/-- **Uncrossing**: the lower and the upper pair of two feasible pairs are feasible, and the sum of the values does not decrease. -/
theorem uncross (hc : Crossed F) (hr : Rises F M) {x j x' j' : ℤ} (h : F x j) (h' : F x' j') :
    (F (min x x') (min j j') ∧ F (max x x') (max j j')) ∧ M x j + M x' j' ≤ M (min x x') (min j j') + M (max x x') (max j j') := by
  rcases le_total x x' with hx | hx <;> rcases le_total j j' with hj | hj
  · rw [min_eq_left hx, min_eq_left hj, max_eq_right hx, max_eq_right hj]; exact ⟨⟨h, h'⟩, le_rfl⟩
  · rw [min_eq_left hx, min_eq_right hj, max_eq_right hx, max_eq_left hj]
    exact ⟨⟨hc _ _ _ _ hx hj h h' _ _ le_rfl hx le_rfl hj, hc _ _ _ _ hx hj h h' _ _ hx le_rfl hj le_rfl⟩, hr _ _ _ _ hx hj h h'⟩
  · rw [min_eq_right hx, min_eq_left hj, max_eq_left hx, max_eq_right hj]
    exact ⟨⟨hc _ _ _ _ hx hj h' h _ _ le_rfl hx le_rfl hj, hc _ _ _ _ hx hj h' h _ _ hx le_rfl hj le_rfl⟩, by have := hr _ _ _ _ hx hj h' h; omega⟩
  · rw [min_eq_right hx, min_eq_right hj, max_eq_left hx, max_eq_left hj]; exact ⟨⟨h', h⟩, by omega⟩

/-! ### Two paths -/

theorem walks_uncross (hf : ∀ k < n, (f k).Good) (h : Walk f n i j P) (h' : Walk f n i' j' Q) :
    Walk f n (min i i') (min j j') (fun k => min (P k) (Q k)) ∧ Walk f n (max i i') (max j j') (fun k => max (P k) (Q k)) ∧
      ∀ d, walkSum f n d P + walkSum f n d Q ≤ walkSum f n d (fun k => min (P k) (Q k)) + walkSum f n d (fun k => max (P k) (Q k)) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨h4, h5⟩, h6⟩ := h'
  have u := fun k (hk : k < n) d => uncross (hf k hk).crossed ((hf k hk).rises d) (h3 k hk) (h6 k hk)
  refine ⟨⟨⟨congrArg₂ min h1 h4, congrArg₂ min h2 h5⟩, fun k hk => (u k hk true).1.1⟩, ⟨⟨congrArg₂ max h1 h4, congrArg₂ max h2 h5⟩, fun k hk => (u k hk true).1.2⟩, fun d => ?_⟩
  unfold walkSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k hk => (u k (Finset.mem_range.1 hk) d).2

/-- `P` up to the cut `t`, then `Q`. -/
def graft (t : ℕ) (P Q : ℕ → ℤ) : ℕ → ℤ := fun k => if k ≤ t then P k else Q k

theorem graft_le {t k : ℕ} (h : k ≤ t) : graft t P Q k = P k := if_pos h

theorem graft_gt {t k : ℕ} (h : t < k) : graft t P Q k = Q k := if_neg (by omega)

/-- Two paths that meet at the cut `m`: the first part of one and the rest of the other. -/
theorem walk_graft {m : ℕ} (hm : m ≤ n) (h : Walk f m i (Q m) P) (h' : Walk f n i' j Q) :
    Walk f n i j (graft m P Q) ∧ ∀ d, walkSum f n d (graft m P Q) = walkSum f m d P + (walkSum f n d Q - walkSum f m d Q) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨-, h5⟩, h6⟩ := h'
  have e : ∀ k, m ≤ k → graft m P Q k = Q k := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rw [graft_le le_rfl, h2]
    · exact graft_gt hk
  refine ⟨⟨⟨by rw [graft_le (Nat.zero_le _), h1], by rw [e n hm, h5]⟩, fun k hk => ?_⟩, fun d => ?_⟩
  · rcases lt_or_ge k m with hk' | hk'
    · rw [graft_le hk'.le, graft_le hk']; exact h3 k hk'
    · rw [e k hk', e (k + 1) (by omega)]; exact h6 k hk
  · unfold walkSum
    rw [← Finset.sum_range_add_sum_Ico _ hm, ← Finset.sum_range_add_sum_Ico (fun k => (f k).M d (Q k) (Q (k + 1))) hm, add_sub_cancel_left]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) (Finset.sum_congr rfl fun k hk => ?_)
    · have := Finset.mem_range.1 hk; rw [graft_le this.le, graft_le this]
    · have := (Finset.mem_Ico.1 hk).1; rw [e k this, e (k + 1) (by omega)]

/-! ### Optimal paths exist -/

/-- On finite axes a matrix is bounded. -/
theorem entries_bounded {f : Factor} (hf : f.Good) (d : Bool) : ∃ C, ∀ x j, f.F x j → f.M d x j ≤ C := by
  obtain ⟨B, hB⟩ := hf.bounded
  have fin : ((fun p : ℤ × ℤ => f.M d p.1 p.2) '' (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)).Finite := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _
  obtain ⟨C, hC⟩ := fin.bddAbove
  exact ⟨C, fun x j h => hC ⟨(x, j), ⟨abs_le.1 (hB x j h).1, abs_le.1 (hB x j h).2⟩, rfl⟩⟩

theorem optimal_exists (hf : ∀ k < n, (f k).Good) (d : Bool) (h : Joined f n i j) : ∃ P, Optimal f n d i j P := by
  have hC : ∀ k, ∃ C, k < n → ∀ x j, (f k).F x j → (f k).M d x j ≤ C := fun k => by
    by_cases hk : k < n
    · obtain ⟨C, hC⟩ := entries_bounded (hf k hk) d; exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose C hC using hC
  obtain ⟨P, hP⟩ := h
  obtain ⟨v, ⟨Q, hQ, rfl⟩, hv⟩ := Int.exists_greatest_of_bdd (P := fun s => ∃ P, Walk f n i j P ∧ walkSum f n d P = s)
    ⟨∑ k ∈ Finset.range n, C k, fun s ⟨P, hP, e⟩ => e ▸ Finset.sum_le_sum fun k hk => hC k (Finset.mem_range.1 hk) _ _ (hP.2 k (Finset.mem_range.1 hk))⟩ ⟨_, P, hP, rfl⟩
  exact ⟨Q, hQ, fun R hR => hv _ ⟨R, hR, rfl⟩⟩

/-- The products exist. -/
theorem value_exists (hf : ∀ k < n, (f k).Good) : ∃ D, Value f n D := by
  have : ∀ d i j, ∃ v, Joined f n i j → IsGreatest {s | ∃ P, Walk f n i j P ∧ walkSum f n d P = s} v := fun d i j => by
    by_cases h : Joined f n i j
    · obtain ⟨P, h1, h2⟩ := optimal_exists hf d h
      exact ⟨_, fun _ => ⟨⟨P, h1, rfl⟩, fun s ⟨Q, hQ, e⟩ => e ▸ h2 Q hQ⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose D hD using this
  exact ⟨D, hD⟩

theorem Value.le (hD : Value f n D) (h : Walk f n i j P) : walkSum f n d P ≤ D d i j := (hD d i j ⟨P, h⟩).2 ⟨P, h, rfl⟩

theorem Value.eq (hD : Value f n D) (h : Optimal f n d i j P) : walkSum f n d P = D d i j := by
  obtain ⟨Q, h1, h2⟩ := (hD d i j ⟨P, h.1⟩).1
  exact le_antisymm (hD.le h.1) (h2 ▸ h.2 Q h1)

/-- "The product has crossed feasibility and increasing differences." -/
theorem product_ways (hf : ∀ k < n, (f k).Good) (hD : Value f n D) :
    (∀ a b c d, a ≤ b → c ≤ d → Joined f n a d → Joined f n b c → Joined f n a c ∧ Joined f n b d) ∧ ∀ d, Rises (Joined f n) (D d) := by
  have key : ∀ {a b c d}, a ≤ b → c ≤ d → ∀ {P Q}, Walk f n a d P → Walk f n b c Q → Walk f n a c (fun k => min (P k) (Q k)) ∧ Walk f n b d (fun k => max (P k) (Q k)) := fun hab hcd P Q hP hQ => by
    obtain ⟨h1, h2, -⟩ := walks_uncross hf hP hQ
    rw [min_eq_left hab, min_eq_right hcd] at h1; rw [max_eq_right hab, max_eq_left hcd] at h2
    exact ⟨h1, h2⟩
  refine ⟨fun a b c d hab hcd ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨⟨_, (key hab hcd hP hQ).1⟩, _, (key hab hcd hP hQ).2⟩, fun e a b c d hab hcd h1 h2 => ?_⟩
  obtain ⟨P, hP⟩ := optimal_exists hf e h1
  obtain ⟨Q, hQ⟩ := optimal_exists hf e h2
  have h3 := (walks_uncross hf hP.1 hQ.1).2.2 e
  have h4 := hD.le (d := e) (key hab hcd hP.1 hQ.1).1
  have h5 := hD.le (d := e) (key hab hcd hP.1 hQ.1).2
  rw [← hD.eq hP, ← hD.eq hQ]
  omega

/-! ### The least optimal path -/

/-- For ordered pairs the lower path of two optimal paths is optimal for the lower pair, the upper path for the upper pair: "the resulting paths must still be optimal, by maximality". -/
theorem optimal_uncross (hf : ∀ k < n, (f k).Good) (hi : i ≤ i') (hj : j ≤ j') (h : Optimal f n d i j P) (h' : Optimal f n d i' j' Q) :
    Optimal f n d i j (fun k => min (P k) (Q k)) ∧ Optimal f n d i' j' (fun k => max (P k) (Q k)) := by
  obtain ⟨h1, h2, h3⟩ := walks_uncross hf h.1 h'.1
  rw [min_eq_left hi, min_eq_left hj] at h1; rw [max_eq_right hi, max_eq_right hj] at h2
  have h3 := h3 d
  have h4 := h.2 _ h1
  have h5 := h'.2 _ h2
  exact ⟨⟨h1, fun R hR => by have := h.2 R hR; omega⟩, h2, fun R hR => by have := h'.2 R hR; omega⟩

/-- "There is a componentwise least optimum." -/
theorem canon_exists (hf : ∀ k < n, (f k).Good) (d : Bool) (h : Joined f n i j) : ∃ P, Canon f n d i j P := by
  have hB : ∀ k, ∃ B, k < n → ∀ x j, (f k).F x j → |x| ≤ B ∧ |j| ≤ B := fun k => by
    by_cases hk : k < n
    · obtain ⟨B, hB⟩ := (hf k hk).bounded; exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using hB
  obtain ⟨P, hP⟩ := optimal_exists hf d h
  obtain ⟨v, ⟨Q, hQ, rfl⟩, hv⟩ := Int.exists_least_of_bdd (P := fun s => ∃ P, Optimal f n d i j P ∧ ∑ k ∈ Finset.range (n + 1), P k = s)
    ⟨∑ k ∈ Finset.range (n + 1), min (-B k) j, fun s ⟨P, hP, e⟩ => e ▸ Finset.sum_le_sum fun k hk => by
      rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).eq_or_lt with rfl | hk
      · rw [hP.1.1.2]; exact min_le_right _ _
      · exact (min_le_left _ _).trans (abs_le.1 (hB k hk _ _ (hP.1.2 k hk)).1).1⟩ ⟨_, P, hP, rfl⟩
  refine ⟨Q, hQ, fun R hR k hk => ?_⟩
  have h1 := hv _ ⟨_, (optimal_uncross hf le_rfl le_rfl hQ hR).1, rfl⟩
  by_contra hc
  exact absurd h1 (not_le.2 (Finset.sum_lt_sum (fun l _ => min_le_left _ _) ⟨k, Finset.mem_range.2 (by omega), by rw [min_eq_right (by omega)]; omega⟩))

/-- "The backtracking convention chooses it." -/
theorem canon_iff (hf : ∀ k < n, (f k).Good) (d : Bool) : Canon f n d i j P ↔ LastLeast f n d i j P := by
  refine ⟨fun h => ⟨h.1, fun Q hQ k hk _ => h.2 Q hQ k hk⟩, fun h => ⟨h.1, ?_⟩⟩
  obtain ⟨R, hR⟩ := canon_exists hf d ⟨P, h.1.1⟩
  have e : ∀ m, ∀ k ≤ n, n < k + m → R k = P k := by
    intro m
    induction m with
    | zero => intro k h1 h2; omega
    | succ m ih => exact fun k hk hm => le_antisymm (hR.2 P h.1 k hk) (h.2 R hR.1 k hk fun l h1 h2 => ih l h2 (by omega))
  exact fun Q hQ k hk => (e (n + 1) k hk (by omega)) ▸ hR.2 Q hQ k hk

/-- "A prefix stopped at one of its indices is also least optimal, or its replacement would improve the path." -/
theorem canon_prefix (h : Canon f n d i j P) {m : ℕ} (hm : m ≤ n) : Canon f m d i (P m) P := by
  have w : Walk f m i (P m) P := ⟨⟨h.1.1.1.1, rfl⟩, fun k hk => h.1.1.2 k (by omega)⟩
  have o : ∀ Q, Walk f m i (P m) Q → walkSum f m d Q ≤ walkSum f m d P := fun Q hQ => by
    obtain ⟨h1, h2⟩ := walk_graft hm hQ h.1.1
    have := h.1.2 _ h1; rw [h2 d] at this; omega
  refine ⟨⟨w, o⟩, fun Q hQ k hk => ?_⟩
  obtain ⟨h1, h2⟩ := walk_graft hm hQ.1 h.1.1
  have h3 := h.2 (graft m Q P) ⟨h1, fun R hR => by have := h.1.2 R hR; have := hQ.2 P w; rw [h2 d]; omega⟩ k (by omega)
  rwa [graft_le hk] at h3

/-- "For ordered exterior pairs … the first lies below the second at every cut." -/
theorem canon_ordered (hf : ∀ k < n, (f k).Good) (hi : i ≤ i') (hj : j ≤ j') (h : Canon f n d i j P) (h' : Canon f n d i' j' Q) : ∀ k ≤ n, P k ≤ Q k :=
  fun k hk => (h.2 _ (optimal_uncross hf hi hj h.1 h'.1).1 k hk).trans (min_le_right _ _)

/-- "They enclose the chosen path for every feasible interior pair." -/
theorem canon_between (hf : ∀ k < n, (f k).Good) {b : Box} {p q : Bool → ℕ → ℤ} (hp : Canon f n d b.r₁ b.c₁ (p d)) (hq : Canon f n d b.r₂ b.c₂ (q d)) (hb : b.Has i j) (h : Canon f n d i j P) :
    ∀ k < n, (shade p q k d).Has (P k) (P (k + 1)) := fun k hk =>
  have h1 := canon_ordered hf hb.1.1 hb.2.1 hp h
  have h2 := canon_ordered hf hb.1.2 hb.2.2 h hq
  ⟨⟨h1 k hk.le, h2 k hk.le⟩, h1 (k + 1) hk, h2 (k + 1) hk⟩

end RangeLIS.Curve
