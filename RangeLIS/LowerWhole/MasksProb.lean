module

public import RangeLIS.LowerWhole.MasksDefs

/-!
# Counting on finite seed spaces

The two components of a seed are independent, even when the allowed bad voter event
depends on the first component. No independence is needed for a union bound.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Counting

variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ]

theorem pos [Nonempty Ω] : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos

theorem mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : pr p ≤ pr q := by
  classical
  rw [pr_eq, pr_eq]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  exact fun x hx => mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

theorem nn (p : Ω → Prop) : 0 ≤ pr p := by unfold pr; positivity

theorem compl [Nonempty Ω] (p : Ω → Prop) : pr (fun x => ¬ p x) = 1 - pr p := by
  classical
  rw [pr_eq, pr_eq, eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add,
    card_filter_add_card_filter_not, card_univ, div_self (pos (Ω := Ω)).ne']

theorem all_true [Nonempty Ω] {p : Ω → Prop} (hp : ∀ ω, p ω) : pr p = 1 := by
  classical
  rw [pr_eq, filter_true_of_mem (fun x _ => hp x), card_univ, div_self (pos (Ω := Ω)).ne']

theorem sum_div (s : Finset ι) (f : ι → ℝ) (r : ℝ) :
    (∑ i ∈ s, f i) / r = ∑ i ∈ s, f i / r := by simp only [div_eq_mul_inv, sum_mul]

theorem union_le (s : Finset ι) (p : ι → Ω → Prop) {r : ℝ}
    (h : ∀ i ∈ s, pr (p i) ≤ r) :
    pr (fun x => ∃ i ∈ s, p i x) ≤ s.card * r := by
  classical
  let f := fun i => univ.filter (p i)
  have he : univ.filter (fun x => ∃ i ∈ s, p i x) = s.biUnion f := by
    ext x; simp [f]
  rw [pr_eq, he]
  calc
    _ ≤ ((∑ i ∈ s, (f i).card : ℕ) : ℝ) / Fintype.card Ω :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)
    _ = ∑ i ∈ s, pr (p i) := by
      rw [Nat.cast_sum, sum_div]
      exact sum_congr rfl fun i _ => (pr_eq (p i)).symm
    _ ≤ ∑ _ ∈ s, r := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem disjoint_union (s : Finset ι) (p : ι → Ω → Prop)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ x, p i x → p j x → i = j) :
    pr (fun x => ∃ i ∈ s, p i x) = ∑ i ∈ s, pr (p i) := by
  classical
  let f := fun i => univ.filter (p i)
  have he : univ.filter (fun x => ∃ i ∈ s, p i x) = s.biUnion f := by
    ext x; simp [f]
  have hd : (s : Set ι).PairwiseDisjoint f := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun x hx hy =>
      hij (h i hi j hj x (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [pr_eq, he, card_biUnion hd, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => (pr_eq (p i)).symm

theorem indep [Fintype ι] [DecidableEq ι] (p : ι → Ω → Prop) :
    pr (fun f : ι → Ω => ∀ i, p i (f i)) = ∏ i, pr (p i) := by
  classical
  have he : univ.filter (fun f : ι → Ω => ∀ i, p i (f i)) =
      Fintype.piFinset (fun i => univ.filter (p i)) := by ext f; simp
  rw [pr_eq, he, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  exact prod_congr rfl fun i _ => (pr_eq (p i)).symm

theorem prod_ex (p : Ω × Γ → Prop) :
    pr p = ex (fun x => pr (fun y => p (x, y))) := by
  classical
  rw [pr_eq, ← sum_boole, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card Ω : ℝ), ← div_div, sum_div]
  unfold ex
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [pr_eq, sum_boole]

theorem avg_const [Nonempty Ω] (c : ℝ) : ex (fun _ : Ω => c) = c := by
  rw [ex, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (pos (Ω := Ω)).ne']

theorem avg_indicator (p : Ω → Prop) [DecidablePred p] :
    ex (fun x => if p x then 1 else 0) = pr p := by
  rw [ex, sum_boole, pr_eq]

/-- An exceptional first seed of mass at most `r`, then an exceptional second seed of
conditional mass at most `s` for every other first seed. -/
theorem combine [Nonempty Ω] [Nonempty Γ] (q : Ω → Prop) (p : Ω × Γ → Prop) {r s : ℝ}
    (hs : 0 ≤ s) (h1 : pr q ≤ r) (h2 : ∀ x, ¬ q x → pr (fun y => ¬ p (x, y)) ≤ s) :
    1 - (r + s) ≤ pr p := by
  classical
  have h : pr (fun w => ¬ p w) ≤ r + s := by
    rw [prod_ex]
    calc
      _ ≤ ex (fun x => (if q x then 1 else 0) + s) := by
        apply ex_mono
        intro x
        rw [compl]
        by_cases hx : q x
        · rw [ite_eq_left hx]; linarith [nn (fun y => p (x, y))]
        · have := h2 x hx
          rw [compl] at this
          rwa [ite_eq_right hx, zero_add]
      _ = ex (fun x => if q x then 1 else 0) + ex (fun _ : Ω => s) := by
        rw [ex, ex, ex, sum_add_distrib, add_div]
      _ ≤ _ := by rw [avg_const, avg_indicator]; linarith
  rw [compl] at h
  linarith

end Counting
end RangeLIS.Lower.Whole
