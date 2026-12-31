import RangeLIS.Curve.DDefs

/-!
# Letter D: the bins of B2 and the partition of a crossing; equation (22)

**Paper:** `lem:cells`, `lem:terms`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open Finset RangeLIS.PaperText.Below

/-! ### Bins -/

theorem div_close {a b w : ℕ} (hw : 0 < w) (h : a / w = b / w) : b < a + w := by
  have h1 := Nat.div_add_mod a w
  have h2 := Nat.div_add_mod b w
  have h3 := Nat.mod_lt b hw
  rw [h] at h1
  omega

theorem bin_small {M V v : ℕ} (hM : 1 ≤ M) (h : v < V) : bin M V v = v * M / V ∧ bin M V v < M := by
  have e : bin M V v = v * M / V := by simp [bin, h]
  refine ⟨e, ?_⟩
  rw [e, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm M V]
  exact Nat.mul_lt_mul_of_pos_right h hM

theorem bin_large {M V v : ℕ} (hM : 1 ≤ M) (hV : 1 ≤ V) (h : V ≤ v) : ∃ w, w = 2 ^ Nat.log 2 (v / V) * V ∧ w ≤ v ∧ v < 2 * w ∧
    bin M V v = M * (Nat.log 2 (v / V) + 1) + (v - w) * M / w ∧ M * (Nat.log 2 (v / V) + 1) ≤ bin M V v ∧ bin M V v < M * (Nat.log 2 (v / V) + 2) := by
  have h0 : v / V ≠ 0 := by have : 1 ≤ v / V := (Nat.one_le_div_iff (by omega)).2 h; omega
  have h1 : 2 ^ Nat.log 2 (v / V) * V ≤ v := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 h0)
  have h2 : v < 2 ^ (Nat.log 2 (v / V) + 1) * V := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have e : bin M V v = M * (Nat.log 2 (v / V) + 1) + (v - 2 ^ Nat.log 2 (v / V) * V) * M / (2 ^ Nat.log 2 (v / V) * V) := by simp [bin, not_lt.2 h]
  have hw : 0 < 2 ^ Nat.log 2 (v / V) * V := Nat.mul_pos (by positivity) hV
  rw [pow_succ] at h2
  have h3 : v < 2 * (2 ^ Nat.log 2 (v / V) * V) := by
    calc v < 2 ^ Nat.log 2 (v / V) * 2 * V := h2
      _ = _ := by ring
  have h4 : (v - 2 ^ Nat.log 2 (v / V) * V) * M / (2 ^ Nat.log 2 (v / V) * V) < M := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm M]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hM
  refine ⟨_, rfl, h1, h3, e, by rw [e]; exact Nat.le_add_right _ _, ?_⟩
  rw [e, show Nat.log 2 (v / V) + 2 = Nat.log 2 (v / V) + 1 + 1 from rfl, Nat.mul_add M (Nat.log 2 (v / V) + 1) 1, Nat.mul_one]
  exact Nat.add_lt_add_left h4 _

theorem bin_lt_iff {M V v : ℕ} (hM : 1 ≤ M) (hV : 1 ≤ V) : bin M V v < M ↔ v < V := by
  constructor
  · intro h
    by_contra h1
    obtain ⟨w, -, -, -, -, h2, -⟩ := bin_large hM hV (not_lt.1 h1)
    have : M ≤ M * (Nat.log 2 (v / V) + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact fun h => (bin_small hM h).2

theorem bin_mono {M V v v' : ℕ} (hM : 1 ≤ M) (hV : 1 ≤ V) (h : v ≤ v') : bin M V v ≤ bin M V v' := by
  rcases lt_or_ge v' V with h1 | h1
  · rw [(bin_small hM h1).1, (bin_small hM (h.trans_lt h1)).1]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  rcases lt_or_ge v V with h2 | h2
  · have h3 := (bin_small hM h2).2
    have h4 := (bin_lt_iff hM hV).not.2 (not_lt.2 h1)
    omega
  obtain ⟨w, hw, -, -, c1, -, c4⟩ := bin_large hM hV h2
  obtain ⟨w', hw', -, -, c1', c3', -⟩ := bin_large hM hV h1
  have hee : Nat.log 2 (v / V) ≤ Nat.log 2 (v' / V) := Nat.log_mono_right (Nat.div_le_div_right h)
  rcases hee.eq_or_lt with e | hlt
  · rw [← e] at hw' c1'
    rw [c1, c1', hw', ← hw]
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))) _
  · have : M * (Nat.log 2 (v / V) + 2) ≤ M * (Nat.log 2 (v' / V) + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Width of a bin**: two values of one bin differ by less than `V/M`, or by less than a fraction `1/M` of the smaller one. -/
theorem bin_close {M V v v' : ℕ} (hM : 1 ≤ M) (hV : 1 ≤ V) (h : bin M V v = bin M V v') (hv : v ≤ v') :
    M * v' < M * v + V ∨ M * v' < M * v + v := by
  rcases lt_or_ge v V with h1 | h1
  · left
    have h2 : v' < V := by rw [← bin_lt_iff hM hV, ← h, bin_lt_iff hM hV]; exact h1
    rw [(bin_small hM h1).1, (bin_small hM h2).1] at h
    have := div_close (by omega) h
    rwa [Nat.mul_comm v', Nat.mul_comm v] at this
  · right
    obtain ⟨w, hw, a1, -, c1, c2, c3⟩ := bin_large hM hV h1
    obtain ⟨w', hw', a1', -, c1', c2', c3'⟩ := bin_large hM hV (h1.trans hv)
    have e : Nat.log 2 (v / V) = Nat.log 2 (v' / V) := by
      have k1 := Nat.lt_of_mul_lt_mul_left (a := M) (c2.trans_lt (h ▸ c3'))
      have k2 := Nat.lt_of_mul_lt_mul_left (a := M) (c2'.trans_lt (h ▸ c3))
      omega
    rw [← e] at hw' c1'
    rw [hw', ← hw] at c1' a1'
    have hp : 0 < w := by rw [hw]; exact Nat.mul_pos (by positivity) hV
    have := div_close hp (show (v - w) * M / w = (v' - w) * M / w by omega)
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm v', Nat.mul_comm v] at this
    have k1 := Nat.mul_le_mul_left M a1
    have k2 := Nat.mul_le_mul_left M a1'
    rw [Nat.mul_comm w M] at this
    omega

theorem bin_lt {M V v m : ℕ} (hM : 1 ≤ M) (hV : 1 ≤ V) (h : v ≤ m) : bin M V v < M * (Nat.log 2 m + 2) := by
  rcases lt_or_ge v V with h1 | h1
  · exact (bin_small hM h1).2.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  · obtain ⟨w, -, -, -, -, -, h2⟩ := bin_large hM hV h1
    refine h2.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right ((Nat.div_le_self _ _).trans h)) _))

/-! ### The cells of a crossing -/

variable {N : Node}

theorem Node.mem_highs {κ : ℕ × ℕ} : κ ∈ N.highs ↔ ∃ x j, N.Crosses x j ∧ ¬ N.Low x j ∧ κ = (bin N.M N.V (N.T x (mid N.α N.β)), bin N.M N.V (N.T (mid N.α N.β) j)) := by
  simp only [Node.highs, mem_image, mem_filter, mem_product, mem_Ico, mem_Icc, Prod.exists, Node.Crosses, Node.Low]
  constructor
  · rintro ⟨x, j, ⟨h1, h2⟩, h3⟩; exact ⟨x, j, h1, h2, h3.symm⟩
  · rintro ⟨x, j, h1, h2, h3⟩; exact ⟨x, j, ⟨h1, h2⟩, h3.symm⟩

theorem Node.mem_starts {i : ℕ} {x : ℤ} : x ∈ N.starts i ↔ (N.α ≤ x ∧ x < mid N.α N.β) ∧ bin N.M N.V (N.T x (mid N.α N.β)) = i := by
  simp only [Node.starts, mem_filter, mem_Ico]

theorem Node.mem_ends {k : ℕ} {j : ℤ} : j ∈ N.ends k ↔ (mid N.α N.β ≤ j ∧ j ≤ N.β) ∧ bin N.M N.V (N.T (mid N.α N.β) j) = k := by
  simp only [Node.ends, mem_filter, mem_Icc]

/-- The corners of a cell belong to it. -/
theorem corners {κ : ℕ × ℕ} (hκ : κ ∈ N.highs) : ((N.rect κ).x₁ ∈ N.starts κ.1 ∧ (N.rect κ).x₂ ∈ N.starts κ.1) ∧ (N.rect κ).z₁ ∈ N.ends κ.2 ∧ (N.rect κ).z₂ ∈ N.ends κ.2 := by
  obtain ⟨x, j, h1, -, rfl⟩ := Node.mem_highs.1 hκ
  have s : (N.starts (bin N.M N.V (N.T x (mid N.α N.β)))).Nonempty := ⟨x, Node.mem_starts.2 ⟨h1.1, rfl⟩⟩
  have e : (N.ends (bin N.M N.V (N.T (mid N.α N.β) j))).Nonempty := ⟨j, Node.mem_ends.2 ⟨h1.2, rfl⟩⟩
  exact ⟨⟨lo_mem s, hi_mem s⟩, lo_mem e, hi_mem e⟩

/-- Starts and terminals of a cell are intervals. -/
theorem has_iff (hM : 1 ≤ N.M) (hV : 1 ≤ N.V) {κ : ℕ × ℕ} (hκ : κ ∈ N.highs) {x j : ℤ} : (N.rect κ).Has x j ↔ x ∈ N.starts κ.1 ∧ j ∈ N.ends κ.2 := by
  constructor
  · intro ⟨hx, hj⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := corners hκ
    rw [Node.mem_starts] at a1 a2 ⊢
    rw [Node.mem_ends] at a3 a4 ⊢
    have m1 := bin_mono (M := N.M) hM hV (tr_mono_start (P := N.P₀) (a := N.a) (b := N.b) (z := mid N.α N.β) hx.1)
    have m2 := bin_mono (M := N.M) hM hV (tr_mono_start (P := N.P₀) (a := N.a) (b := N.b) (z := mid N.α N.β) hx.2)
    have m3 := bin_mono (M := N.M) hM hV (tr_mono_end (P := N.P₀) (a := N.a) (b := N.b) (x := mid N.α N.β) hj.1)
    have m4 := bin_mono (M := N.M) hM hV (tr_mono_end (P := N.P₀) (a := N.a) (b := N.b) (x := mid N.α N.β) hj.2)
    unfold Node.T at *
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  · intro ⟨hx, hj⟩
    exact ⟨⟨lo_le hx, le_hi hx⟩, lo_le hj, le_hi hj⟩

theorem not_low (hM : 1 ≤ N.M) (hV : 1 ≤ N.V) {κ : ℕ × ℕ} (hκ : κ ∈ N.highs) : ¬ (κ.1 < N.M ∧ κ.2 < N.M) := by
  obtain ⟨x, j, -, h, rfl⟩ := Node.mem_highs.1 hκ
  rwa [bin_lt_iff hM hV, bin_lt_iff hM hV]

/-- The cells are a partition of the crossing: a pair that is not low lies in exactly one high cell, and a low pair in none.  Starts and terminals of a cell are intervals, so `rect` is the whole cell. -/
theorem cells_partition (hM : 1 ≤ N.M) (hV : 1 ≤ N.V) {x j : ℤ} (h : N.Crosses x j) :
    (¬ N.Low x j → ∃! κ, κ ∈ N.highs ∧ (N.rect κ).Has x j) ∧ (N.Low x j → ∀ κ ∈ N.highs, ¬ (N.rect κ).Has x j) := by
  constructor
  · intro hl
    have hκ : (bin N.M N.V (N.T x (mid N.α N.β)), bin N.M N.V (N.T (mid N.α N.β) j)) ∈ N.highs := Node.mem_highs.2 ⟨x, j, h, hl, rfl⟩
    refine ⟨_, ⟨hκ, (has_iff hM hV hκ).2 ⟨Node.mem_starts.2 ⟨h.1, rfl⟩, Node.mem_ends.2 ⟨h.2, rfl⟩⟩⟩, ?_⟩
    rintro ⟨i, k⟩ ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (has_iff hM hV h1).1 h2
    exact Prod.ext (Node.mem_starts.1 h3).2.symm (Node.mem_ends.1 h4).2.symm
  · intro hl κ hκ hh
    obtain ⟨h3, h4⟩ := (has_iff hM hV hκ).1 hh
    refine not_low hM hV hκ ?_
    rw [← (Node.mem_starts.1 h3).2, ← (Node.mem_ends.1 h4).2, bin_lt_iff hM hV, bin_lt_iff hM hV]
    exact hl

/-- **(22)**, with `V ≤ Λ`: `T₀(x,j) ≥ Λ - 2δΛ` at every pair of a high cell. -/
theorem cell_loss (h1 : SlotInj N.P₀) (hab : N.a ≤ N.b) (hM : 1 ≤ N.M) (hV : 1 ≤ N.V) {κ : ℕ × ℕ} (hκ : κ ∈ N.highs) {x j : ℤ} (h : (N.rect κ).Has x j) :
    N.V ≤ N.len κ ∧ N.M * N.len κ ≤ N.M * N.T x j + 2 * N.len κ ∧ N.Crosses x j := by
  obtain ⟨⟨a1, -⟩, -, a4⟩ := corners hκ
  obtain ⟨h3, h4⟩ := (has_iff hM hV hκ).1 h
  have nl := not_low hM hV hκ
  rw [Node.mem_starts] at a1 h3
  rw [Node.mem_ends] at a4 h4
  have l1 : (N.rect κ).x₁ ≤ x := h.1.1
  have l2 : j ≤ (N.rect κ).z₂ := h.2.2
  unfold Node.len
  unfold Node.T at *
  set X₁ := (N.rect κ).x₁
  set Z₂ := (N.rect κ).z₂
  set μ := mid N.α N.β
  have hX : tr N.P₀ N.a N.b X₁ μ ≤ tr N.P₀ N.a N.b X₁ Z₂ := tr_mono_end a4.1.1
  have hZ : tr N.P₀ N.a N.b μ Z₂ ≤ tr N.P₀ N.a N.b X₁ Z₂ := tr_mono_start a1.1.2.le
  have big : N.V ≤ tr N.P₀ N.a N.b X₁ Z₂ := by
    by_contra hs
    refine nl ⟨?_, ?_⟩
    · rw [← a1.2, bin_lt_iff hM hV]; exact hX.trans_lt (not_le.1 hs)
    · rw [← a4.2, bin_lt_iff hM hV]; exact hZ.trans_lt (not_le.1 hs)
  have n1 : tr N.P₀ N.a N.b x μ ≤ tr N.P₀ N.a N.b X₁ μ := tr_mono_start l1
  have n2 : tr N.P₀ N.a N.b μ j ≤ tr N.P₀ N.a N.b μ Z₂ := tr_mono_end l2
  have c1 := bin_close hM hV (h3.2.trans a1.2.symm) n1
  have c2 := bin_close hM hV (h4.2.trans a4.2.symm) n2
  have k1 := tr_cross (a := N.a) (b := N.b) (x := X₁) (x' := x) (z := μ) (z' := Z₂) h1 hab l1 h3.1.2.le a4.1.1
  have k2 := tr_cross (a := N.a) (b := N.b) (x := x) (x' := μ) (z := j) (z' := Z₂) h1 hab h3.1.2.le h4.1.1 l2
  have k1' := Nat.mul_le_mul_left N.M k1
  have k2' := Nat.mul_le_mul_left N.M k2
  rw [Nat.mul_add, Nat.mul_add] at k1' k2'
  exact ⟨big, by omega, h3.1, h4.1⟩

/-- The low rectangle "has birth length less than `2V` on its span". -/
theorem low_length {x j : ℤ} (h : N.Low x j) : N.T x j < 2 * N.V := by
  have := tr_le_add (P := N.P₀) (a := N.a) (b := N.b) (x := x) (m := mid N.α N.β) (z := j)
  unfold Node.Low at h
  unfold Node.T at *
  omega

/-- "The number of cells is `≲ 1`": at most `(M (log₂ m + 2))²` if the slab has `m` points between the labels. -/
theorem cells_card (hM : 1 ≤ N.M) (hV : 1 ≤ N.V) : N.highs.card ≤ (N.M * (Nat.log 2 (span N.P₀ N.a N.b N.α N.β).card + 2)) ^ 2 := by
  have le : ∀ x j, N.α ≤ x → j ≤ N.β → N.T x j ≤ (span N.P₀ N.a N.b N.α N.β).card := fun x j h1 h2 =>
    (ch_le_card _ _).trans (card_le_card (btw_subset_btw (u' := (N.a, N.α)) (v' := (N.b, N.β)) ⟨le_rfl, h1⟩ ⟨le_rfl, h2⟩))
  set K := N.M * (Nat.log 2 (span N.P₀ N.a N.b N.α N.β).card + 2)
  have sub : N.highs ⊆ range K ×ˢ range K := by
    intro κ hκ
    obtain ⟨x, j, h, -, rfl⟩ := Node.mem_highs.1 hκ
    have := h.1; have := h.2
    exact mem_product.2 ⟨mem_range.2 (bin_lt hM hV (le _ _ h.1.1 (by omega))), mem_range.2 (bin_lt hM hV (le _ _ (by omega) h.2.2))⟩
  refine (card_le_card sub).trans (le_of_eq ?_)
  rw [card_product, card_range, sq]

end RangeLIS.Curve.Sample
