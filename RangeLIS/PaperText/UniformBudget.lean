import RangeLIS.PaperText.MWhole
import RangeLIS.PaperText.UniformError

/-!
# The budget of Theorem 1.1 of paper 1 as a computation

**Paper:** §"Every single assignment": "there is a number `G = Õ(1)` such that …"; the budget of a round.  In Lean it is `Whole.cubeBudget P c Q` (`MParts.lean`), an expression in `Q`, `S`, `M`, logarithms and the two numbers `k`, `e` of the price.

* `budF`: the same expression with the logarithms and the price as arguments: a constant number of sums, products and quotients of natural numbers (**`budF_eq`**).
* **`budT`**: the program that computes the logarithms, the power and then `budF`; `budT_spec`: its value is the budget, its steps are `O(log(n+U))`.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Whole

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps DynLIS.CubeOuter RangeLIS.PaperText.Uni

/-- The budget from `Q`, `S`, the logarithms `y = lgY Y`, `m = ⌊log₂ M⌋+1`, `l = lg Y`, `g = lg M`, and the price `u`. -/
def budF (Q S y m l g u : ℕ) : ℕ :=
  let M := S ^ 2
  let w := y ^ 2 * (y + 2 * u)
  let plan := (M + 1) * (300 * l ^ 2 + 12 * g + u + 810) + m * ((M + 1) * (y * (300 * l + 1) + 11 + 3 * ((Q + 1) * (u + 45 * g))) + 1)
  let job := plan + 9302 * ((Q + 1) * m * (M * w)) + 4 * M
  (9200 * ((Q + 1) * m * w) + 2 * u + 3) + ((12200 * ((Q + 1) * m * w * (5 * (u * S) + (4 * S * Q + S + 2) + S + S + 2)) + 2 * u + 3) / S + 1) + (job / (M + 1) + 1)

/-- The price from `k`, `e` and the two logarithms. -/
def priceF (d r k : ℕ) : ℕ := max (3 * d + 11) (k * r)

theorem budF_eq (P : Parts) (c : Par) (Q : ℕ) : cubeBudget P c Q =
    budF Q c.S (lgY c.Y) (Nat.log 2 c.M + 1) (lg c.Y) (lg c.M) (priceF (Nat.log 2 (c.Y + 3)) (lg (c.M + c.Y) ^ P.e) P.k) := rfl

/-- **The program for the budget**, and for the price `u`, which stands in the types of the contracts and which no program reads. -/
def budT (k e : ℕ) (c : Par) (Q : ℕ) : Steps (ℕ × ℕ) := do
  tick
  let M := c.S ^ 2
  let Y := (2 * c.U + 1) * (c.n + 1)
  let y ← logT (Y + 1) (Y + 1)
  let m ← logT M M
  let l ← lgT Y
  let g ← lgT M
  let d ← logT (Y + 3) (Y + 3)
  let s ← lgT (M + Y)
  let r ← powT s e
  return (budF Q c.S (y + 1) (m + 1) l g (priceF d r k), priceF d r k)

theorem budT_spec (P : Parts) (c : Par) (Q : ℕ) : (budT P.k P.e c Q).val = (cubeBudget P c Q, unitCost P c) ∧ (budT P.k P.e c Q).cost ≤ 6 * logs c + P.e + 2 := by
  have hM : c.S ^ 2 = c.M := rfl
  have hY : (2 * c.U + 1) * (c.n + 1) = c.Y := rfl
  obtain ⟨y1, y2⟩ := logT_spec (c.Y + 1) (c.Y + 1) (by omega)
  obtain ⟨m1, m2⟩ := logT_spec c.M c.M (by omega)
  obtain ⟨l1, l2⟩ := lgT_spec c.Y
  obtain ⟨g1, g2⟩ := lgT_spec c.M
  obtain ⟨d1, d2⟩ := logT_spec (c.Y + 3) (c.Y + 3) (by omega)
  obtain ⟨s1, s2⟩ := lgT_spec (c.M + c.Y)
  obtain ⟨r1, r2⟩ := powT_spec (lg (c.M + c.Y)) P.e
  obtain ⟨b1, b2, b3, b4⟩ := logs_ge c
  have b3 : lg c.Y ≤ logs c := b3
  have b0 : Nat.log 2 (c.Y + 1) + 1 + (Nat.log 2 c.M + 1) + 3 = logs c := rfl
  have b5 : Nat.log 2 (c.Y + 3) ≤ Nat.log 2 (c.Y + 1) + 1 := by
    have h1 := Nat.lt_pow_succ_log_self one_lt_two (c.Y + 1)
    have h2 : 1 ≤ Nat.log 2 (c.Y + 1) + 1 := by omega
    refine Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) ?_)
    have h3 : 2 ≤ 2 ^ (Nat.log 2 (c.Y + 1) + 1) := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) h2
    have h4 : 2 ^ (Nat.log 2 (c.Y + 1) + 1).succ = 2 * 2 ^ (Nat.log 2 (c.Y + 1) + 1) := pow_succ' ..
    have h5 : 2 ^ (Nat.log 2 (c.Y + 1)).succ = 2 ^ (Nat.log 2 (c.Y + 1) + 1) := rfl
    have h6 : 2 ^ (Nat.log 2 (c.Y + 1) + 1 + 1) = 2 * 2 ^ (Nat.log 2 (c.Y + 1) + 1) := pow_succ' ..
    omega
  constructor
  · rw [budF_eq]
    simp only [budT, val_bind, val_pure, hM, hY, y1, m1, l1, g1, d1, s1, r1]
    rfl
  · simp only [budT, cost_bind, cost_tick, cost_pure, hM, hY, y1, m1, l1, g1, d1, s1, r1, r2]
    omega

end RangeLIS.PaperText.Cube.Whole
