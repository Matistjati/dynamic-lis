import RangeLIS.PaperText.CChain
import RangeLIS.PaperText.CRun

/-! # From the array to its points: keys, `LIS`, and what an event does to the blocks -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {n U : ℕ} {A : Arr}

theorem mem_pts {p : ℕ × ℕ} : p ∈ pts n U A ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ (A p.1).isSome ∧ p.2 = key n U p.1 ((A p.1).getD 0) := by
  simp only [pts, mem_image, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨h1, h2, h3, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨p.1, ⟨⟨h1, h2⟩, h3⟩, Prod.ext rfl h4.symm⟩

/-- The integer keys have the order of the pairs `(A[h], -h)`: for values of absolute value at most `U`. -/
theorem key_lt_iff {h h' : ℕ} {v v' : ℤ} (hh : h ≤ n) (h1' : 1 ≤ h') (hh' : h' ≤ n) (hv : |v| ≤ U) (hv' : |v'| ≤ U) :
    key n U h v < key n U h' v' ↔ v < v' ∨ (v = v' ∧ h' < h) := by
  rw [abs_le] at hv hv'
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v + U by omega)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v' + U by omega)
  unfold key; rw [ha, hb, Int.toNat_natCast, Int.toNat_natCast]
  have e1 : v < v' ↔ a < b := by omega
  have e2 : v = v' ↔ a = b := by omega
  rw [e1, e2]
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have : (a + 1) * (n + 1) ≤ b * (n + 1) := Nat.mul_le_mul_right _ h1
    rw [add_mul] at this; constructor
    · intro _; exact Or.inl h1
    · intro _; omega
  · subst h1; omega
  · have : (b + 1) * (n + 1) ≤ a * (n + 1) := Nat.mul_le_mul_right _ h1
    rw [add_mul] at this; constructor
    · intro _; omega
    · intro _; omega

/-- "For positions `h < h'` we have: key of `h` < key of `h'` if and only if `A[h] < A[h']`." -/
theorem key_lt {h h' : ℕ} {v v' : ℤ} (hlt : h < h') (hh' : h' ≤ n) (hv : |v| ≤ U) (hv' : |v'| ≤ U) : key n U h v < key n U h' v' ↔ v < v' := by
  rw [key_lt_iff (by omega) (by omega) hh' hv hv']; omega

/-- "It determines `h`. So different positions never have the same key, even at different times." And it lies in `{1,…,Y}`. -/
theorem key_inj {h h' : ℕ} {v v' : ℤ} (h1 : 1 ≤ h) (hh : h ≤ n) (h1' : 1 ≤ h') (hh' : h' ≤ n) (e : key n U h v = key n U h' v') : h = h' := by
  have a := congrArg (· % (n + 1)) e
  simp only [key, Nat.mul_add_mod_self_right] at a
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at a; omega

theorem key_bounds {h : ℕ} {v : ℤ} (h1 : 1 ≤ h) (hh : h ≤ n) (hv : |v| ≤ U) : 1 ≤ key n U h v ∧ key n U h v ≤ keyMax n U := by
  rw [abs_le] at hv
  have h2 : (v + U).toNat * (n + 1) ≤ (2 * U) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold key keyMax; rw [add_mul]; omega

theorem isPts_pts (hA : Small n U A) {m : ℕ} (hm : n ≤ m) : IsPts m (keyMax n U) (pts n U A) := by
  have hv : ∀ p ∈ pts n U A, |(A p.1).getD 0| ≤ U := fun p hp => by
    obtain ⟨h1, h2, h3, -⟩ := mem_pts.1 hp
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h3
    rw [hv]; exact hA _ v h1 h2 hv
  constructor
  · intro p hp; have := mem_pts.1 hp; exact ⟨this.1, this.2.1.trans hm⟩
  · intro p hp; have h := mem_pts.1 hp; rw [h.2.2.2]; exact key_bounds h.1 h.2.1 (hv p hp)
  · intro p hp q hq e; have h := mem_pts.1 hp; have h' := mem_pts.1 hq
    exact Prod.ext e (by rw [h.2.2.2, h'.2.2.2, e])
  · intro p hp q hq e; have h := mem_pts.1 hp; have h' := mem_pts.1 hq
    have e1 : p.1 = q.1 := key_inj h.1 h.2.1 h'.1 h'.2.1 (by rw [← h.2.2.2, ← h'.2.2.2]; exact e)
    exact Prod.ext e1 e

/-- "So a set of cells is a strictly increasing subsequence of the array if and only if position and key increase together along it": the length of the
points is the LIS of the array, defined by brute force. -/
theorem len_pts (hA : Small n U A) : len (pts n U A) = lisArr n A := by
  classical
  have hP := isPts_pts hA le_rfl
  have hv : ∀ h, 1 ≤ h → h ≤ n → |(A h).getD 0| ≤ U := fun h h1 h2 => by
    rcases e : A h with _ | v
    · simp
    · exact hA h v h1 h2 e
  apply le_antisymm
  · obtain ⟨B, hB, hc, hl⟩ := exists_len (pts n U A)
    rw [← hl, ← card_image_of_injOn fun a ha b hb e => hP.inj_pos a (hB ha) b (hB hb) e]
    refine Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_⟩)
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hi; have := mem_pts.1 (hB hb); exact mem_Icc.2 ⟨this.1, this.2.1⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hi; exact (mem_pts.1 (hB hb)).2.2.1
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hi; obtain ⟨d, hd, rfl⟩ := mem_image.1 hj
      have h1 := mem_pts.1 (hB hb); have h2 := mem_pts.1 (hB hd)
      rcases hc b hb d hd (fun e => by rw [e] at hij; omega) with h | h
      · have := h.2; rw [h1.2.2.2, h2.2.2.2] at this
        exact (key_lt hij h2.2.1 (hv _ h1.1 h1.2.1) (hv _ h2.1 h2.2.1)).1 this
      · have := h.1; omega
  · unfold lisArr
    refine Finset.sup_le fun I hI => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hI
    have hI' : ∀ i ∈ I, 1 ≤ i ∧ i ≤ n := fun i hi => mem_Icc.1 (mem_powerset.1 h1 hi)
    rw [← card_image_of_injective I (f := fun h => (h, key n U h ((A h).getD 0))) fun a b e => congrArg Prod.fst e]
    refine card_le_len (fun a ha b hb hab => ?_) fun p hp => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha; obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl ⟨h, (key_lt h (hI' j hj).2 (hv _ (hI' i hi).1 (hI' i hi).2) (hv _ (hI' j hj).1 (hI' j hj).2)).2 (h3 i hi j hj h)⟩
      · exact absurd (by rw [h]) hab
      · exact Or.inr ⟨h, (key_lt h (hI' i hi).2 (hv _ (hI' j hj).1 (hI' j hj).2) (hv _ (hI' i hi).1 (hI' i hi).2)).2 (h3 j hj i hi h)⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; exact mem_pts.2 ⟨(hI' i hi).1, (hI' i hi).2, h2 i hi, rfl⟩

/-! ## Events -/

/-- A legal event: a non-empty position becomes empty, or an empty one gets a value of absolute value at most `U`. -/
def Legal (n U : ℕ) (A : Arr) (h : ℕ) (v : Option ℤ) (up : Bool) : Prop :=
  1 ≤ h ∧ h ≤ n ∧ ((up = true ∧ A h = none ∧ ∃ y, v = some y ∧ |y| ≤ U) ∨ (up = false ∧ (A h).isSome ∧ v = none))

theorem Legal.small {h : ℕ} {v : Option ℤ} {up : Bool} (hl : Legal n U A h v up) (hA : Small n U A) : Small n U (Function.update A h v) := by
  intro i w h1 h2 e
  by_cases hi : i = h
  · subst hi; rw [Function.update_self] at e; subst e
    rcases hl.2.2 with ⟨-, -, y, h3, h4⟩ | ⟨-, -, h3⟩
    · rw [Option.some.inj h3]; exact h4
    · simp at h3
  · rw [Function.update_of_ne hi] at e; exact hA i w h1 h2 e

/-- "If a point appears": the points without it, `lo`, and with it, `hi`. -/
theorem Legal.points {h : ℕ} {v : Option ℤ} {up : Bool} (hl : Legal n U A h v up) : ∃ c : ℕ × ℕ, c.1 = h ∧
    (up = true → c ∉ pts n U A ∧ pts n U (Function.update A h v) = insert c (pts n U A)) ∧
    (up = false → c ∉ pts n U (Function.update A h v) ∧ pts n U A = insert c (pts n U (Function.update A h v))) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hl
  have key1 : ∀ (A : Arr) (y : ℤ), A h = none → (h, key n U h y) ∉ Cube.pts n U A ∧
      Cube.pts n U (Function.update A h (some y)) = insert (h, key n U h y) (Cube.pts n U A) := by
    intro A y hn
    refine ⟨fun h' => by have := (mem_pts.1 h').2.2.1; dsimp at this; rw [hn] at this; simp at this, ?_⟩
    ext p; rw [mem_insert, mem_pts, mem_pts]
    by_cases hp : p.1 = h
    · rw [hp, Function.update_self, hn]
      constructor
      · rintro ⟨-, -, -, e⟩; exact Or.inl (Prod.ext hp e)
      · rintro (e | ⟨-, -, e, -⟩)
        · rw [e]; exact ⟨h1, h2, rfl, rfl⟩
        · simp at e
    · rw [Function.update_of_ne hp]
      exact ⟨Or.inr, fun h' => h'.resolve_left fun e => hp (by rw [e])⟩
  rcases h3 with ⟨rfl, hn, y, rfl, -⟩ | ⟨rfl, hs, rfl⟩
  · exact ⟨_, rfl, fun _ => key1 A y hn, fun h' => by simp at h'⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    have h4 := key1 (Function.update A h none) w (Function.update_self ..)
    rw [Function.update_idem, ← hw, Function.update_eq_self] at h4
    exact ⟨_, rfl, fun h' => by simp at h', fun _ => h4⟩

/-- The other blocks do not change, and the block of the point changes by one event. -/
theorem blk_insert {M k0 : ℕ} {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∉ P) (h1 : (k0-1) * M < c.1) (h2 : c.1 ≤ k0 * M) :
    (∀ k, 1 ≤ k → k ≠ k0 → blk M (insert c P) k = blk M P k) ∧
    blk M (insert c P) k0 = insert (c.1 - (k0-1) * M, c.2) (blk M P k0) ∧ (c.1 - (k0-1) * M, c.2) ∉ blk M P k0 := by
  classical
  refine ⟨fun k hk hne => ?_, ?_, ?_⟩
  · unfold blk; rw [filter_insert, ite_eq_right]
    rintro ⟨h3, h4⟩
    rcases Nat.lt_or_gt_of_ne hne with h5 | h5
    · have : k * M ≤ (k0-1) * M := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : k0 * M ≤ (k-1) * M := Nat.mul_le_mul_right _ (by omega)
      omega
  · unfold blk; rw [filter_insert, ite_eq_left ⟨h1, h2⟩, image_insert]
  · intro h; simp only [blk, mem_image, mem_filter] at h
    obtain ⟨d, ⟨h3, h4, h5⟩, h6⟩ := h
    simp only [Prod.mk.injEq] at h6
    exact hc (by rw [show c = d from Prod.ext (by omega) h6.2.symm]; exact h3)

/-! ## Blocks of positions -/

theorem Par.blockOf_spec (c : Par) (hS : 1 ≤ c.S) {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ c.n) :
    1 ≤ c.blockOf h ∧ c.blockOf h ≤ c.n' ∧ (c.blockOf h - 1) * c.M < h ∧ h ≤ c.blockOf h * c.M := by
  have hM : 0 < c.M := pow_pos hS 2
  have h3 := Nat.div_add_mod (h - 1) c.M; have h4 := Nat.mod_lt (h - 1) hM
  have e : c.blockOf h = (h - 1) / c.M + 1 := rfl
  refine ⟨by rw [e]; exact Nat.le_add_left 1 _, ?_, ?_, ?_⟩
  · rw [e, Par.n', Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hM]
    have h5 := Nat.div_add_mod (c.n + c.M - 1) c.M; have h6 := Nat.mod_lt (c.n + c.M - 1) hM
    rw [mul_comm] at h5; omega
  · rw [e, Nat.add_sub_cancel, mul_comm]; omega
  · rw [e, add_mul, mul_comm]; omega

theorem Par.n_le (c : Par) (hS : 1 ≤ c.S) : c.n ≤ c.n' * c.M := by
  have hM : 0 < c.M := pow_pos hS 2
  have h5 := Nat.div_add_mod (c.n + c.M - 1) c.M; have h6 := Nat.mod_lt (c.n + c.M - 1) hM
  rw [mul_comm] at h5; unfold Par.n'; omega

end RangeLIS.PaperText.Cube
