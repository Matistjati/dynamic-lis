import RangeLIS.Curve.PHigh

/-!
# Numbers and a history that satisfy `Scale`, `Children` and `Division` at once

**Paper:** `lem:frozen`, `lem:group-line`, `lem:row`.

`F = 2`, `J_{i+1} = 1`, `J_i = 16`, `S = 64`, a layer with `p = 262208` records, so `y` is a little more than 64 and `H = 65`; 4 pivots.
One child: labels `0 … 8191`, with a crossing that has `4097 > S²` records at its birth, so it is large, and one term with `P_C = 8 = F³ J_{i+1}`.  One event, of height 5000, comes during the life of the cell; it makes a new record and is seen by the crossing.
So the step of the level is not empty: `load = 8` after the event.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High4.Witness

def gen (n : ℕ) (b : Box) : Gen := ⟨n, b, 0, [⟨n, b⟩]⟩

def G : History where
  d := 0
  e := 8191
  y := fun s => if s = 1 then 5000 else 9000
  V := fun _ => [gen 1 (cross 0 8191), gen 2 (tri 0 4095), gen 3 (tri 4096 8191)]
  T := fun s x j => if s ≠ 0 ∧ x < 5000 ∧ 5000 ≤ j then 1 else 0

def rec (s : ℕ) : Finset ℤ := if s = 0 then Finset.Icc 1 4097 else insert 5000 (Finset.Icc 1 4097)

theorem mem_V {s : ℕ} {g : Gen} : g ∈ G.V s ↔ g = gen 1 (cross 0 8191) ∨ g = gen 2 (tri 0 4095) ∨ g = gen 3 (tri 4096 8191) := by
  unfold G; simp

theorem held_zero (b : Box) : held (rec 0) b = (min 4097 b.c₂ + 1 - max 1 (b.r₁ + 1)).toNat := by
  have : (rec 0).filter (fun r => b.Sees r) = Finset.Icc (max 1 (b.r₁ + 1)) (min 4097 b.c₂) := by
    ext r; rw [Finset.mem_filter]; simp only [rec, ↓reduceIte, Finset.mem_Icc, Box.Sees]; omega
  unfold held; rw [this, Int.card_Icc]

theorem h1 : held (rec 0) (cross 0 8191) = 4097 := by rw [held_zero]; rfl
theorem h2 : held (rec 0) (tri 0 4095) = 4095 := by rw [held_zero]; rfl
theorem h3 : held (rec 0) (tri 4096 8191) = 1 := by rw [held_zero]; rfl

theorem parts : Parts 0 8191 [cross 0 8191, tri 0 4095, tri 4096 8191] :=
  .node (A := [tri 0 4095]) (B := [tri 4096 8191]) (by norm_num) (.leaf (by decide)) (.leaf (by decide))

theorem cut (n : ℕ) (b : Box) (hb : b.Proper) : (gen n b).Cut 1 where
  proper := by intro C hC; simp only [gen, List.mem_singleton] at hC; subst hC; exact hb
  sub := by intro C hC x j h; simp only [gen, List.mem_singleton] at hC; subst hC; exact h
  one := by intro x j h; have h : b.Owns x j := h; simp [gen, h]
  few := by intro y; exact List.countP_le_length

theorem good : G.Good 1 where
  start := parts
  born := by intro g hg; rcases mem_V.1 hg with rfl | rfl | rfl <;> rfl
  turn := by intro s; exact .stay _ (.stay _ (.stay _ .nil))
  cut := by
    intro s g hg
    rcases mem_V.1 hg with rfl | rfl | rfl <;> exact cut _ _ (by unfold Box.Proper; decide)
  names := by
    intro s s' g hg g' hg' e
    rcases mem_V.1 hg with rfl | rfl | rfl <;> rcases mem_V.1 hg' with rfl | rfl | rfl <;> simp [gen] at e ⊢
  terms := by
    intro s s' g hg g' hg' C hC C' hC' e
    rcases mem_V.1 hg with rfl | rfl | rfl <;> rcases mem_V.1 hg' with rfl | rfl | rfl <;>
      simp only [gen, List.mem_singleton] at hC hC' <;> subst hC <;> subst hC' <;> simp [gen] at e ⊢
  event := by
    intro s
    refine ⟨fun x j => s = 0 ∧ x < 5000 ∧ 5000 ≤ j, ?_, ?_, 1, Or.inl rfl, ?_⟩
    · intro s' t j k z x h1 h2 h3 h4 h5 h6
      exact ⟨h1.1, by omega, by omega⟩
    · rintro x j ⟨rfl, h⟩; exact h
    · intro x j
      unfold G; dsimp only
      constructor
      · rintro ⟨rfl, h⟩; simp [h]
      · intro h
        by_cases hs : s = 0 <;> simp [hs] at h ⊢
        exact h

theorem count_le {b : Box} (hb : b.c₂ ≤ 8191) (s : ℕ) : G.count b 0 s ≤ 1 := by
  rw [G.count_eq]
  refine (Finset.card_le_card (t := {0}) fun r hr => ?_).trans_eq (Finset.card_singleton 0)
  have h := (Finset.mem_filter.1 hr).2
  by_contra h0
  rw [Finset.mem_singleton] at h0
  have : G.y (r + 1) = 9000 := by unfold G; dsimp only; rw [ite_eq_right (by omega)]
  rw [this] at h
  have := h.2; omega

theorem ruled : Ruled G 64 2 rec where
  pos := ⟨by norm_num, by norm_num⟩
  grow := by intro s; unfold rec; split_ifs <;> first | contradiction | simp
  add := by
    intro s
    by_cases hs : s = 0
    · subst hs; exact le_of_eq rfl
    · unfold rec; rw [ite_eq_right (by omega), ite_eq_right hs]; exact Finset.subset_insert _ _
  small := by
    intro s g hg hs
    rcases mem_V.1 hg with rfl | rfl | rfl
    · revert hs; decide
    · exact h2.le.trans (by norm_num)
    · exact h3.le.trans (by norm_num)
  large := by
    intro s g hg hs
    rcases mem_V.1 hg with rfl | rfl | rfl
    · exact lt_of_lt_of_eq (by norm_num) h1.symm
    · exact absurd rfl hs
    · exact absurd rfl hs
  «open» := by
    intro s g hg
    rcases mem_V.1 hg with rfl | rfl | rfl <;> refine lt_of_le_of_lt (count_le (by decide) s) ?_ <;> unfold quota
    · rw [ite_eq_right (by decide)]
      have : held (rec (gen 1 (cross 0 8191)).birth) (gen 1 (cross 0 8191)).dom = 4097 := h1
      rw [this]; norm_num
    · rw [ite_eq_left (by decide)]; norm_num
    · rw [ite_eq_left (by decide)]; norm_num
  full := by
    rintro g v ⟨s, rfl, h1, h2⟩
    exact absurd (mem_V.2 (mem_V.1 h1)) h2

def price : Term → ℕ := fun _ => 8

theorem priced : Priced G 64 rec price 1 1 (2 ^ 3 * 1) where
  few := by intro s g hg _; rcases mem_V.1 hg with rfl | rfl | rfl <;> exact le_rfl
  price := by
    intro s g hg hs C _
    rcases mem_V.1 hg with rfl | rfl | rfl
    · refine le_trans ?_ (Nat.mul_le_mul_left _ h1.ge); norm_num [price]
    · exact absurd rfl hs
    · exact absurd rfl hs

theorem card_zero : (rec 0).card = 4097 := by unfold rec; rw [ite_eq_left rfl, Int.card_Icc]; rfl

theorem scale : Scale 64 16 1 2 262208 4 65 1 4 1 1 where
  one := by norm_num
  gaps := by norm_num
  large := by norm_num
  period := by norm_num
  pivots := by norm_num
  groups := by norm_num
  incident := by norm_num

theorem division : Division (N := 1) 64 16 262208 1 (fun _ => (rec 0).card) (fun _ => 1) where
  start := by intro _; simp only [card_zero]; norm_num
  seen := by intro _; norm_num
  mass := by simp only [card_zero]; norm_num
  events := by norm_num

theorem children : Children (N := 1) 64 (2 ^ 3 * 1) 1 1 G.levels (fun _ => G) (fun _ => rec) (fun _ => price) where
  good := fun _ => ⟨1, good⟩
  ruled := fun _ => ⟨2, ruled⟩
  priced := fun _ => priced
  levels := fun _ => le_rfl

/-- The large crossing has seen the event, and the allowance of the group is not zero. -/
theorem busy : G.count (cross 0 8191) 0 1 = 1 ∧ load G price 1 = 8 ∧ (rec 1).card = 4098 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold rec; rw [ite_eq_right (by norm_num), Finset.card_insert_of_notMem (by simp), Int.card_Icc]; rfl

/-- **All hypotheses of `high_save` at once**, with four incidences at the date of the event; the price is what the hypothesis allows, and it is not zero. -/
theorem save : ∃ A : ℕ, 65 * 64 ≤ A ∧ A * 64 ≤ (12 * 1 * 1 * 1 * (1 + 1 * 1 * G.levels * 1) + 2 * 1 * (2 + 1)) * 262208 :=
  ⟨1 * ∑ _x : Fin 4, (1 * (65 + 1) + 1 * load G price 1) + 1 * ((1 + 64 + 4) * 65), by norm_num,
    high_save (at_ := fun _ => 0) (σ := fun _ => 1) scale children division (fun _ => le_rfl) le_rfl⟩

/-- The same for `high_price`; its hypothesis is (17), so this shows only that the hypotheses do not contradict each other. -/
theorem price_ok : ∃ P : ℕ, 65 ≤ P ∧ P * 64 ^ 2 ≤ 1 * (8 * (1 + 1) * 1 + 4 * 1 * 1 * 1 * G.levels * 1) * (16 * 262208) :=
  ⟨_, by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ Nat.one_pos)
    rw [add_assoc]; refine le_trans ?_ (Nat.le_add_right _ _); norm_num,
    high_price (W := Finset.univ) (σ := fun _ => 1) (τ := fun _ => 0) scale children division (fun _ => ⟨le_rfl, Nat.zero_le _⟩) le_rfl⟩

end RangeLIS.Curve.High4.Witness
