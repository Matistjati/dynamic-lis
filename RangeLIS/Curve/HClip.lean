import RangeLIS.Curve.HGiven

/-!
# Letter H: the clips and the steep continuations ("These extensions preserve increasing differences")

**Paper:** `thm:ordered-maxima`.

* `low_rising`: weights `f_i(x)` on `l_i ≤ x ≤ e`, continued below `l_i` by `f_i(l_i) - Λ (l_i - x)`; also the second leg `C(p, j)` for `j < p₂` (rows `p`, clips `p₂`).
* `high_rising`: a matrix with the columns `x ≤ u_i` in row `i`, continued above `u_i` by `M_i(u_i) - Λ (x - u_i)`: the transfer `T(x, j_i)` for `x > j_i` (rows: the requests), and the first leg `A(x, p)` for `x > p₂` (rows: the pivots, then `Rising.flip`).
* `Way.of_path`: one mask for all rows is a special case of one mask for each interval of rows.

What is asked of `Λ`: no real step of a row is larger than `Λ` (`low`), and no real step falls by more than `Λ` (`high`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat Shape)

variable {a b c d Λ : ℤ} {M : Mat} {l u : ℤ → ℤ}

/-- It is enough to compare the steps of the rows. -/
theorem rising_steps (h : ∀ s t x, a ≤ s → s ≤ t → t ≤ b → c ≤ x → x < d → M s (x + 1) - M s x ≤ M t (x + 1) - M t x) : Rising (full a b c d) M := by
  refine rising_of fun s t j k h1 h2 h3 h4 h5 h6 => ?_
  have st : ∀ n : ℕ, j + n ≤ d → M s (j + n) - M s j ≤ M t (j + n) - M t j := fun n => by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro q
      push_cast at q ⊢
      have a1 := ih (by omega)
      have a2 := h s t (j + n) h1 h2 h3 (by omega) (by omega)
      rw [← add_assoc]
      omega
  have := st (k - j).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  omega

/-- Continued below the clip. -/
def low (l : ℤ → ℤ) (Λ : ℤ) (M : Mat) : Mat := fun i x => if x < l i then M i (l i) - Λ * (l i - x) else M i x

/-- Continued above the clip. -/
def high (u : ℤ → ℤ) (Λ : ℤ) (M : Mat) : Mat := fun i x => if u i < x then M i (u i) - Λ * (x - u i) else M i x

/-- **Lower clips that do not decrease.** -/
theorem low_rising (up : ∀ s t, a ≤ s → s ≤ t → t ≤ b → l s ≤ l t) (hM : Rising ⟨a, b + 1, d + 1, l⟩ M) (st : ∀ s x, a ≤ s → s ≤ b → l s ≤ x → x < d → M s (x + 1) - M s x ≤ Λ) (top : ∀ s, a ≤ s → s ≤ b → l s ≤ d) :
    Rising (full a b c d) (low l Λ M) := by
  have below : ∀ s x, x < l s → low l Λ M s (x + 1) - low l Λ M s x = Λ := fun s x h => by
    unfold low
    rw [if_pos h]
    split_ifs with k
    · ring
    · have : x + 1 = l s := by omega
      rw [this]
      have : l s - x = 1 := by omega
      rw [this]; ring
  have above : ∀ s x, l s ≤ x → low l Λ M s (x + 1) - low l Λ M s x = M s (x + 1) - M s x := fun s x h => by
    unfold low; rw [if_neg (by omega), if_neg (by omega)]
  refine rising_steps fun s t x h1 h2 h3 _ h5 => ?_
  have o := up s t h1 h2 h3
  by_cases k : l t ≤ x
  · rw [above s x (by omega), above t x k]
    have := hM s t x (x + 1) ⟨h1, by show s < b + 1; omega⟩ h2 ⟨⟨by show a ≤ t; omega, by show t < b + 1; omega⟩, k, by show x < d + 1; omega⟩ (by omega) (by show x + 1 < d + 1; omega)
    omega
  · rw [below t x (by omega)]
    by_cases k' : x < l s
    · rw [below s x k']
    · rw [above s x (by omega)]; exact st s x h1 (by omega) (by omega) h5

/-- **Upper clips that do not decrease.** -/
theorem high_rising (up : ∀ s t, a ≤ s → s ≤ t → t ≤ b → u s ≤ u t) (hM : ∀ s t x, a ≤ s → s ≤ t → t ≤ b → c ≤ x → x < u s → M s (x + 1) + M t x ≤ M s x + M t (x + 1)) (st : ∀ s x, a ≤ s → s ≤ b → c ≤ x → x < u s → -Λ ≤ M s (x + 1) - M s x) :
    Rising (full a b c d) (high u Λ M) := by
  have above : ∀ s x, u s ≤ x → high u Λ M s (x + 1) - high u Λ M s x = -Λ := fun s x h => by
    unfold high
    rw [if_pos (by omega)]
    split_ifs with k
    · ring
    · have : x = u s := by omega
      rw [this]; ring
  have below : ∀ s x, x < u s → high u Λ M s (x + 1) - high u Λ M s x = M s (x + 1) - M s x := fun s x h => by
    unfold high; rw [if_neg (by omega), if_neg (by omega)]
  refine rising_steps fun s t x h1 h2 h3 h4 _ => ?_
  have o := up s t h1 h2 h3
  by_cases k : x < u s
  · rw [below s x k, below t x (by omega)]
    have := hM s t x h1 h2 h3 h4 k
    omega
  · rw [above s x (by omega)]
    by_cases k' : x < u t
    · rw [below t x k']; exact st t x (by omega) h3 h4 k'
    · rw [above t x (by omega)]

/-- The continued weights have the form that `Group.Low` asks. -/
theorem low_eq {i x : ℤ} (h : x < l i) : low l Λ M i x = low l Λ M i (l i) - Λ * (l i - x) := by
  unfold low; rw [if_pos h, if_neg (lt_irrefl _)]

theorem Way.of_path {S : Shape} {k : ℕ} {M M' : Mat} (h : Path S k M M') : Way S k M M' := by
  have e : rowsOf S S.lo (S.hi - 1) = S := by unfold rowsOf; rw [sub_add_cancel]
  induction h with
  | refl r => exact .refl r
  | step _ o r ih =>
    exact .step [(S.lo, S.hi - 1)] ih (fun w hw => by rw [List.mem_singleton] at hw; subst hw; rw [e]; exact o)
      (fun i x f n => absurd ⟨f.1.1, by have := f.1.2; show i ≤ S.hi - 1; omega⟩ (n _ (List.mem_singleton_self _))) r

/-- Without clips: `l_i = d` for all requests. -/
theorem no_clips {ι : Type} (G : Group ι) (h : G.d ≤ G.e) (hΛ : ∀ c ∈ G.vis, ∀ x p, (G.box c).x0 ≤ x → x < (G.box c).x1 → (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → (G.leg c).A0 x p - Λ ≤ (G.leg c).A0 (x + 1) p) : G.Low (fun _ => G.d) Λ where
  rng _ _ _ := ⟨le_rfl, h⟩
  up _ _ _ _ _ := le_rfl
  f _ _ _ _ h1 h2 := absurd h2 (not_lt.2 h1)
  fh _ _ _ _ h1 h2 := absurd h2 (not_lt.2 h1)
  leg := hΛ

end RangeLIS.Curve.High
