module

public import DynLIS.PBST

/-!
# The persistent search tree: costs, sharing, height

A part of a larger file of the development: only what the theorems and tests of this project use, `succC_cost`,
`insertC_cost`, `splitMinC_cost`, `splitMaxC_cost`, `glueC_cost`, `eraseC_cost`, `pow_hgt_le`, `hgt_le_log`,
`toList_pairwise`, `size_eq_card`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

/-! ### Visits -/

theorem succC_cost (z : ℤ) : ∀ (t : Ordnode ℤ) (best : WithTop ℤ), (succC z t best).2 ≤ hgt t + 1
  | .nil, _ => le_rfl
  | .node _ l y r, best => by
    have h1 := succC_cost z l y
    have h2 := succC_cost z r best
    simp only [succC, hgt]
    split_ifs <;> simp only <;> omega

theorem insertC_cost (x : ℤ) : ∀ t : Ordnode ℤ, (insertC x t).2 ≤ hgt t + 1
  | .nil => le_rfl
  | .node sz l y r => by
    have hl := insertC_cost x l
    have hr := insertC_cost x r
    simp only [insertC, hgt]
    cases cmpLE x y <;> simp only <;> omega

theorem splitMinC_cost : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    (splitMinC l x r).2 ≤ hgt l + 1
  | .nil, _, _ => le_rfl
  | .node _ ll lx lr, x, r => by
    have := splitMinC_cost ll lx lr
    simp only [splitMinC, hgt]
    omega

theorem splitMaxC_cost : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    (splitMaxC l x r).2 ≤ hgt r + 1
  | _, _, .nil => le_rfl
  | l, x, .node _ rl rx rr => by
    have := splitMaxC_cost rl rx rr
    simp only [splitMaxC, hgt]
    omega

theorem glueC_cost : ∀ l r : Ordnode ℤ, (glueC l r).2 ≤ max (hgt l) (hgt r)
  | .nil, _ => Nat.zero_le _
  | .node _ _ _ _, .nil => Nat.zero_le _
  | .node sl ll lx lr, .node sr rl rx rr => by
    have h1 := splitMaxC_cost ll lx lr
    have h2 := splitMinC_cost rl rx rr
    simp only [glueC, hgt]
    split_ifs <;> simp only <;> omega

theorem eraseC_cost (x : ℤ) : ∀ t : Ordnode ℤ, (eraseC x t).2 ≤ hgt t + 1
  | .nil => le_rfl
  | .node sz l y r => by
    have hl := eraseC_cost x l
    have hr := eraseC_cost x r
    have hg := glueC_cost l r
    simp only [eraseC, hgt]
    cases cmpLE x y <;> simp only <;> omega

/-! ### Height and size -/

/-- Weight balance (`δ = 3`) gives `(4/3)^h ≤ 4 (size + 1)`. -/
theorem pow_hgt_le : ∀ t : Ordnode ℤ, Sized t → Balanced t →
    4 ^ hgt t ≤ 4 * 3 ^ hgt t * (size t + 1)
  | .nil, _, _ => by simp [hgt]
  | .node s l x r, hs, hb => by
    have IHl := pow_hgt_le l hs.2.1 hb.2.1
    have IHr := pow_hgt_le r hs.2.2 hb.2.2
    have hsz : size (Ordnode.node s l x r) = size l + size r + 1 := hs.1
    have bal : size l ≤ 3 * size r + 2 ∧ size r ≤ 3 * size l + 2 := by
      rcases hb.1 with h | ⟨h1, h2⟩
      · omega
      · exact ⟨by simp only [delta] at h1; omega, by simp only [delta] at h2; omega⟩
    rw [hsz]
    simp only [hgt]
    rcases le_total (hgt r) (hgt l) with h | h
    · rw [max_eq_left h]
      calc 4 ^ (hgt l + 1) = 4 * 4 ^ hgt l := by ring
        _ ≤ 4 * (4 * 3 ^ hgt l * (size l + 1)) := Nat.mul_le_mul_left 4 IHl
        _ = 3 ^ hgt l * (16 * (size l + 1)) := by ring
        _ ≤ 3 ^ hgt l * (12 * (size l + size r + 1 + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 3 ^ (hgt l + 1) * (size l + size r + 1 + 1) := by ring
    · rw [max_eq_right h]
      calc 4 ^ (hgt r + 1) = 4 * 4 ^ hgt r := by ring
        _ ≤ 4 * (4 * 3 ^ hgt r * (size r + 1)) := Nat.mul_le_mul_left 4 IHr
        _ = 3 ^ hgt r * (16 * (size r + 1)) := by ring
        _ ≤ 3 ^ hgt r * (12 * (size l + size r + 1 + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 3 ^ (hgt r + 1) * (size l + size r + 1 + 1) := by ring

/-- **Height bound.** A valid weight-balanced tree with `n` elements has height
`≤ 3 log₂ (n + 1) + 8`. -/
theorem hgt_le_log {t : Ordnode ℤ} (h : Valid t) : hgt t ≤ 3 * Nat.log 2 (size t + 1) + 8 := by
  have key := pow_hgt_le t h.sz h.bal
  set H := hgt t with hH
  set n := size t
  have hdm := Nat.div_add_mod H 3
  set m := H / 3
  set j := H % 3
  have hj : j < 3 := Nat.mod_lt _ (by norm_num)
  have e4 : 4 ^ H = 64 ^ m * 4 ^ j := by
    rw [← hdm, pow_add, pow_mul]; norm_num
  have e3 : 3 ^ H = 27 ^ m * 3 ^ j := by
    rw [← hdm, pow_add, pow_mul]; norm_num
  have h54 : 2 ^ m * 27 ^ m ≤ 64 ^ m := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) m
  have h34 : 3 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have hpos : 0 < 27 ^ m * 3 ^ j := by positivity
  have h2m : 2 ^ m ≤ 4 * (n + 1) := by
    have : 2 ^ m * (27 ^ m * 3 ^ j) ≤ 4 * (n + 1) * (27 ^ m * 3 ^ j) := by
      calc 2 ^ m * (27 ^ m * 3 ^ j) = (2 ^ m * 27 ^ m) * 3 ^ j := by ring
        _ ≤ 64 ^ m * 4 ^ j := Nat.mul_le_mul h54 h34
        _ = 4 ^ H := e4.symm
        _ ≤ 4 * 3 ^ H * (n + 1) := key
        _ = 4 * (n + 1) * (27 ^ m * 3 ^ j) := by rw [e3]; ring
    exact Nat.le_of_mul_le_mul_right this hpos
  have hlog : m ≤ Nat.log 2 (4 * (n + 1)) := Nat.le_log_of_pow_le (by norm_num) h2m
  have e : Nat.log 2 (4 * (n + 1)) = Nat.log 2 (n + 1) + 2 := by
    rw [show 4 * (n + 1) = (n + 1) * 2 * 2 by ring, Nat.log_mul_base (by norm_num) (by positivity),
      Nat.log_mul_base (by norm_num) (by omega)]
  omega

theorem toList_pairwise : ∀ {t : Ordnode ℤ} {o₁ o₂}, Bounded t o₁ o₂ →
    t.toList.Pairwise (· < ·)
  | .nil, _, _, _ => by simp [toList_nil]
  | .node _ l y r, _, _, h => by
    have gl := all_iff_forall.1 h.1.mem_lt
    have gr := all_iff_forall.1 h.2.mem_gt
    rw [toList_node, List.pairwise_append, List.pairwise_cons]
    refine ⟨toList_pairwise h.1, ⟨fun b hb => gr b (emem_iff_mem_toList.2 hb),
      toList_pairwise h.2⟩, fun a ha b hb => ?_⟩
    have ha' := gl a (emem_iff_mem_toList.2 ha)
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha'
    · exact lt_trans ha' (gr b (emem_iff_mem_toList.2 hb))

theorem size_eq_card {t : Ordnode ℤ} (h : Valid t) : size t = (tset t).card := by
  rw [tset, List.toFinset_card_of_nodup (toList_pairwise h.ord).nodup, length_toList h.sz]

end DynLIS
