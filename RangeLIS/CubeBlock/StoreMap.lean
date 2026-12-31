module

public import RangeLIS.CubeBlock.StoreDefs
public import RangeLIS.CubeBlock.StoreUnit

/-!
# The store for functions on integers is correct and cheap: `mapGood`

The programs are in `StoreDefs.lean`.

* `wide_spec`: the range `[-w, w)` contains `-n … n`, and its depth is at most `lg n + 1`.
* `paint_val`: after `paint` a reading gives the new value inside the interval and the old one outside.
* `paint_cost`: `paint` visits at most four nodes a level. If one end of the interval is outside the range, it is two (`paint_cost_left`,
  `paint_cost_right`), since then one of the two halves is covered or missed and costs one step; in general there is one node at which the
  interval splits into two such halves.
* `mapGood`: `const` takes at most `lg n + 1` steps, `set` at most `4 lg n + 5`, `get` at most `lg n + 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open CubeOuter RangeLIS RangeLIS.Steps

namespace K3

theorem mid_le (a b : ℤ) : 2 * mid a b ≤ a + b + 1 ∧ a + b ≤ 2 * mid a b := by unfold mid; omega

/-- Both halves of a range of width at most `2 ^ (k + 1)`. -/
theorem halves {a b : ℤ} {k : ℕ} (h : b - a ≤ 2 ^ (k + 1)) : mid a b - a ≤ 2 ^ k ∧ b - mid a b ≤ 2 ^ k := by
  have := mid_le a b
  rw [pow_succ] at h
  constructor <;> omega

theorem wide_aux : ∀ n : ℕ, (n : ℤ) < (wide n).val.2 ∧ 2 * (wide n).val.2 = 2 ^ (wide n).val.1 ∧ (wide n).val.2 ≤ max 1 (2 * n) ∧
    (wide n).cost = (wide n).val.1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [wide]
    by_cases h : n = 0
    · subst h; simp
    · obtain ⟨a, b, c, d⟩ := ih (n / 2) (by omega)
      simp only [h, ↓reduceDIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, pow_succ, d]
      refine ⟨by omega, by omega, by omega, by omega⟩

theorem wide_spec (n : ℕ) : (n : ℤ) < (wide n).val.2 ∧ 2 * (wide n).val.2 = 2 ^ (wide n).val.1 ∧ (wide n).val.1 ≤ lg n + 1 ∧
    (wide n).cost ≤ lg n + 1 := by
  obtain ⟨a, b, c, d⟩ := wide_aux n
  have h : (wide n).val.1 < lg n + 2 := by
    rw [← Nat.pow_lt_pow_iff_right (a := 2) (by norm_num), pow_add]
    have h1 := lt_two_pow_lg n
    have h2 : ((2 ^ (wide n).val.1 : ℕ) : ℤ) = 2 * (wide n).val.2 := by push_cast; exact b.symm
    omega
  exact ⟨a, b, by omega, by omega⟩

/-! ### Values -/

theorem look_split (i a b : ℤ) (t : Seg) :
    (look i t a b).val = if i < mid a b then (look i t.left a (mid a b)).val else (look i t.right (mid a b) b).val := by
  cases t with
  | leaf v => simp [look, Seg.left, Seg.right]
  | node l r => simp [look, Seg.left, Seg.right]

theorem paint_val (lo hi v i : ℤ) : ∀ (k : ℕ) (a b : ℤ) (t : Seg), b - a ≤ 2 ^ k → a ≤ i → i < b →
    (look i (paint lo hi v k a b t).val a b).val = if lo ≤ i ∧ i ≤ hi then v else (look i t a b).val := by
  intro k
  induction k with
  | zero =>
    intro a b t h h1 h2
    rw [pow_zero] at h
    obtain rfl : i = a := by omega
    simp only [paint, val_bind, val_ite, val_pure]
    split_ifs <;> simp [look]
  | succ k ih =>
    intro a b t h h1 h2
    obtain ⟨h3, h4⟩ := halves h
    simp only [paint, val_bind, val_ite, val_pure]
    split_ifs with c1 c2 c3 c4 c5
    · omega
    · rfl
    · simp [look]
    · omega
    · rw [look_split]
      simp only [Seg.left, Seg.right]
      split_ifs with c6
      · rw [ih _ _ _ h3 h1 c6, ite_eq_left c5]
      · rw [ih _ _ _ h4 (by omega) h2, ite_eq_left c5]
    · rw [look_split]
      simp only [Seg.left, Seg.right, look_split i a b t]
      split_ifs with c6
      · rw [ih _ _ _ h3 h1 c6, ite_eq_right c5]
      · rw [ih _ _ _ h4 (by omega) h2, ite_eq_right c5]

/-! ### Steps -/

def Seg.dep : Seg → ℕ
  | leaf _ => 0
  | node l r => max l.dep r.dep + 1

theorem Seg.dep_left {t : Seg} {k : ℕ} (h : t.dep ≤ k + 1) : t.left.dep ≤ k := by cases t <;> simp only [Seg.dep, Seg.left] at h ⊢ <;> omega

theorem Seg.dep_right {t : Seg} {k : ℕ} (h : t.dep ≤ k + 1) : t.right.dep ≤ k := by cases t <;> simp only [Seg.dep, Seg.right] at h ⊢ <;> omega

theorem look_cost (i : ℤ) : ∀ (t : Seg) (a b : ℤ), (look i t a b).cost ≤ t.dep + 1 := by
  intro t
  induction t with
  | leaf v => intro a b; simp [look, Seg.dep]
  | node l r hl hr =>
    intro a b
    have h1 := hl a (mid a b)
    have h2 := hr (mid a b) b
    simp only [look, Seg.dep, cost_bind, cost_tick, cost_ite]
    split_ifs <;> omega

theorem paint_dep (lo hi v : ℤ) : ∀ (k : ℕ) (a b : ℤ) (t : Seg), t.dep ≤ k → (paint lo hi v k a b t).val.dep ≤ k := by
  intro k
  induction k with
  | zero =>
    intro a b t h
    simp only [paint, val_bind, val_ite, val_pure]
    split_ifs
    · exact le_rfl
    · exact h
  | succ k ih =>
    intro a b t h
    have h1 := ih a (mid a b) t.left (Seg.dep_left h)
    have h2 := ih (mid a b) b t.right (Seg.dep_right h)
    simp only [paint, val_bind, val_ite, val_pure]
    split_ifs
    · exact h
    · exact Nat.zero_le _
    · simp only [Seg.dep]; omega

/-- A range that is missed or covered costs one step. -/
theorem paint_cost_one {lo hi : ℤ} (v : ℤ) (k : ℕ) {a b : ℤ} (t : Seg) (h : (hi < a ∨ b ≤ lo) ∨ lo ≤ a ∧ b ≤ hi + 1) :
    (paint lo hi v k a b t).cost = 1 := by
  cases k with
  | zero => simp [paint]
  | succ k =>
    simp only [paint, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs with h1 h2 <;> first | rfl | exact absurd h (by tauto)

theorem paint_cost_left {lo hi : ℤ} (v : ℤ) : ∀ (k : ℕ) (a b : ℤ) (t : Seg), lo ≤ a → a ≤ b → (paint lo hi v k a b t).cost ≤ 2 * k + 1 := by
  intro k
  induction k with
  | zero => intro a b t _ _; simp [paint]
  | succ k ih =>
    intro a b t h hab
    have hm := mid_le a b
    simp only [paint, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs
    · omega
    · omega
    · by_cases c : mid a b ≤ hi + 1
      · have h1 := paint_cost_one v k t.left (Or.inr ⟨h, c⟩)
        have h2 := ih (mid a b) b t.right (by omega) (by omega)
        omega
      · have h1 := ih a (mid a b) t.left h (by omega)
        have h2 := paint_cost_one (lo := lo) (hi := hi) v k (a := mid a b) (b := b) t.right (Or.inl (Or.inl (by omega)))
        omega

theorem paint_cost_right {lo hi : ℤ} (v : ℤ) : ∀ (k : ℕ) (a b : ℤ) (t : Seg), b ≤ hi + 1 → a ≤ b → (paint lo hi v k a b t).cost ≤ 2 * k + 1 := by
  intro k
  induction k with
  | zero => intro a b t _ _; simp [paint]
  | succ k ih =>
    intro a b t h hab
    have hm := mid_le a b
    simp only [paint, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs
    · omega
    · omega
    · by_cases c : lo ≤ mid a b
      · have h1 := ih a (mid a b) t.left (by omega) (by omega)
        have h2 := paint_cost_one v k t.right (Or.inr ⟨c, h⟩)
        omega
      · have h1 := paint_cost_one (lo := lo) (hi := hi) v k (a := a) (b := mid a b) t.left (Or.inl (Or.inr (by omega)))
        have h2 := ih (mid a b) b t.right h (by omega)
        omega

theorem paint_cost (lo hi v : ℤ) : ∀ (k : ℕ) (a b : ℤ) (t : Seg), a ≤ b → (paint lo hi v k a b t).cost ≤ 4 * k + 1 := by
  intro k
  induction k with
  | zero => intro a b t _; simp [paint]
  | succ k ih =>
    intro a b t hab
    have hm := mid_le a b
    simp only [paint, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs
    · omega
    · omega
    · by_cases c1 : mid a b ≤ lo
      · have h1 := paint_cost_one (lo := lo) (hi := hi) v k (a := a) (b := mid a b) t.left (Or.inl (Or.inr c1))
        have h2 := ih (mid a b) b t.right (by omega)
        omega
      · by_cases c2 : hi < mid a b
        · have h1 := ih a (mid a b) t.left (by omega)
          have h2 := paint_cost_one (lo := lo) (hi := hi) v k (a := mid a b) (b := b) t.right (Or.inl (Or.inl c2))
          omega
        · have h1 := paint_cost_right (lo := lo) (hi := hi) v k a (mid a b) t.left (by omega) (by omega)
          have h2 := paint_cost_left (lo := lo) (hi := hi) v k (mid a b) b t.right (by omega) (by omega)
          omega

end K3

open K3

/-- The state `m` stands for `F` on `-n … n`. -/
def mapInv (n : ℕ) (m : SegMap) (F : ℤ → ℤ) : Prop :=
  (n < m.w ∧ 2 * m.w = 2 ^ m.k) ∧ m.k ≤ lg n + 1 ∧ m.t.dep ≤ m.k ∧ ∀ i, Fit n i → (look i m.t (-m.w) m.w).val = F i

/-- **The store for functions on integers.** -/
def mapGood : {P // MapGood mapOps mapInv P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 4 * lg n + 5 := by cheap
  refine ⟨P, fun n => ⟨fun v => ?_, fun m F hm => ⟨fun lo hi v _ _ => ?_, fun i hi => ?_⟩⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := wide_spec n
    refine ⟨⟨⟨h1, h2⟩, h3, Nat.zero_le _, fun i _ => rfl⟩, le_trans ?_ (hP n 0)⟩
    simp only [mapOps, SegMap.const, cost_bind, cost_pure]; omega
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hm
    refine ⟨⟨⟨h1, h2⟩, h3, paint_dep lo hi v _ _ _ _ h4, fun i h => ?_⟩, le_trans ?_ (hP n 0)⟩
    · have := paint_val lo hi v i m.k (-m.w) m.w m.t (by omega) (by have := h.1; omega) (by have := h.2; omega)
      rw [h5 i h] at this; exact this
    · have := paint_cost lo hi v m.k (-m.w) m.w m.t (by omega)
      simp only [mapOps, SegMap.set, cost_bind, cost_pure]; omega
  · obtain ⟨_, h3, h4, h5⟩ := hm
    have := look_cost i m.t (-m.w) m.w
    exact ⟨h5 i hi, le_trans (by simp only [mapOps, SegMap.get]; omega) (hP n 0)⟩

end DynLIS.CubeBlock
