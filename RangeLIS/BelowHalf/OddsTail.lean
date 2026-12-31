module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Range LIS with both operations below `√n`: many bad draws are unlikely

Counting only, for `d = 8 m` independent uniform words below `M`.

* `bias`: the rank `1 + w mod H` is in a set `R` of ranks for at most `2 |R| M / H` of the words `w < M`, if `H ≤ M`.
* **`tail`**: if at most `10 / 256` of the words are bad, then a quarter or more of the `8 m` words are bad with probability at most `8 ^ (-m)`. The proof on paper has
  `2 ^ (-m)` from choosing the bad places; here each bad word gets the weight 8 (Chernoff). So a third of the number of draws of the proof on paper would do.
* `union`: the union bound.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

/-- **The modulo bias**: at most a factor 2. -/
theorem bias {H M : ℕ} (hH : 0 < H) (h : H ≤ M) (R : Finset ℕ) :
    H * ((Finset.univ : Finset (Fin M)).filter fun x : Fin M => 1 + (x : ℕ) % H ∈ R).card ≤ 2 * (R.card * M) := by
  have c : ((Finset.univ : Finset (Fin M)).filter fun x : Fin M => 1 + (x : ℕ) % H ∈ R).card ≤ R.card * (M / H + 1) := by
    rw [← Finset.card_range (M / H + 1), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x : Fin M => (1 + (x : ℕ) % H, (x : ℕ) / H)) (fun x hx => ?_) fun x _ y _ e => ?_
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(Finset.mem_filter.1 hx).2, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right x.2.le))⟩)
    · simp only [Prod.mk.injEq] at e
      refine Fin.ext ?_
      rw [← Nat.div_add_mod (x : ℕ) H, ← Nat.div_add_mod (y : ℕ) H, e.2, Nat.add_left_cancel e.1]
  have e : H * (M / H + 1) ≤ 2 * M := by
    have := Nat.mul_div_le M H
    rw [Nat.mul_add, Nat.mul_one]; omega
  calc _ ≤ H * (R.card * (M / H + 1)) := Nat.mul_le_mul_left _ c
    _ = R.card * (H * (M / H + 1)) := by ring
    _ ≤ R.card * (2 * M) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

/-- **The tail**, for `8 m` draws. -/
theorem tail {M m : ℕ} (Bad : Fin M → Prop) [DecidablePred Bad] (few : 256 * ((Finset.univ : Finset (Fin M)).filter Bad).card ≤ 10 * M) :
    ((Finset.univ : Finset (Fin (8 * m) → Fin M)).filter fun w => 8 * m ≤ 4 * ((Finset.univ : Finset (Fin (8 * m))).filter fun r => Bad (w r)).card).card * 8 ^ m
      ≤ M ^ (8 * m) := by
  set F := (Finset.univ : Finset (Fin (8 * m) → Fin M)).filter fun w => 8 * m ≤ 4 * ((Finset.univ : Finset (Fin (8 * m))).filter fun r => Bad (w r)).card
  let g : Fin M → ℕ := fun x => if Bad x then 8 else 1
  -- the weights of all words
  have one : 256 * ∑ x, g x ≤ 326 * M := by
    have : ∑ x, g x = M + 7 * ((Finset.univ : Finset (Fin M)).filter Bad).card := by
      have e : ∀ x, g x = 1 + 7 * if Bad x then 1 else 0 := fun x => by simp only [g]; split_ifs <;> rfl
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, Nat.cast_id]
    omega
  have all : (∑ x, g x) ^ (8 * m) = ∑ w : Fin (8 * m) → Fin M, ∏ r, g (w r) := by
    have := (Finset.prod_univ_sum (fun _ : Fin (8 * m) => (Finset.univ : Finset (Fin M))) fun _ => g)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
    exact this
  have big : F.card * 64 ^ m ≤ (∑ x, g x) ^ (8 * m) := by
    rw [all, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun w hw => ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ F))
    have h := (Finset.mem_filter.1 hw).2
    simp only [g]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, show (64 : ℕ) = 8 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have up : F.card * 64 ^ m * (256 ^ 8) ^ m ≤ (8 * 256 ^ 8) ^ m * M ^ (8 * m) := by
    calc _ ≤ (∑ x, g x) ^ (8 * m) * (256 ^ 8) ^ m := Nat.mul_le_mul_right _ big
      _ = (256 * ∑ x, g x) ^ (8 * m) := by rw [mul_pow, pow_mul 256 8 m, Nat.mul_comm]
      _ ≤ (326 * M) ^ (8 * m) := Nat.pow_le_pow_left one _
      _ = (326 ^ 8) ^ m * M ^ (8 * m) := by rw [mul_pow, pow_mul 326 8 m]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) m)
  refine Nat.le_of_mul_le_mul_right (c := 8 ^ m * (256 ^ 8) ^ m) ?_ (by positivity)
  calc F.card * 8 ^ m * (8 ^ m * (256 ^ 8) ^ m) = F.card * (8 ^ m * 8 ^ m) * (256 ^ 8) ^ m := by ring
    _ = F.card * 64 ^ m * (256 ^ 8) ^ m := by rw [← mul_pow]; norm_num
    _ ≤ _ := up
    _ = _ := by rw [mul_pow]; ring

open Classical in
/-- **The union bound**: `s` tests, each failing on at most `v / u` points. -/
theorem union {Ω β : Type} (tapes : Finset Ω) (s : Finset β) (fails : β → Ω → Prop) {u v : ℕ} (small : ∀ t ∈ s, (tapes.filter (fails t)).card * u ≤ v) :
    (tapes.filter fun ω => ∃ t ∈ s, fails t ω).card * u ≤ s.card * v := by
  have sub : (tapes.filter fun ω => ∃ t ∈ s, fails t ω) ⊆ s.biUnion fun t => tapes.filter (fails t) := fun ω h => by
    obtain ⟨m, t, ht, f⟩ := Finset.mem_filter.1 h
    exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨m, f⟩⟩
  calc _ ≤ (∑ t ∈ s, (tapes.filter (fails t)).card) * u := Nat.mul_le_mul_right u ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ t ∈ s, (tapes.filter (fails t)).card * u := Finset.sum_mul ..
    _ ≤ ∑ _t ∈ s, v := Finset.sum_le_sum small
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end RangeLIS.BelowHalf.Odds
