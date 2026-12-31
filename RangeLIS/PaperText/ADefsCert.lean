import RangeLIS.PaperText.ADefsPaths

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The setting of Section "Certificates" (Section 14 of paper 1)

A node has the children `1, …, k`; `W t` is the word of child `t` in the present and `W₀ t` the one in the
snapshot. `x₀, x₁` are the ends of the interval `X` of starts, `z₀, z₁` those of `Z`.

* `Δ W W₀ k x z`           `Δ = C - C₀`
* `OptW W k z₀ z₁ ω x p`   case "Weights": `p` starts at `x`, has an allowed end and the largest value
* `WeightsCase`, `PairsCase` the hypotheses on the four paths `p, p', q, q'` in the two cases
* `Certified`              condition (eq:certified) with the numbers `c t` and `c₀ t`
* `Meet`, `Apart`          the two corridors have, or do not have, a common height at a cut
-/

namespace RangeLIS.PaperText

/-- `Δ = C - C₀`, where `C` and `C₀` are the transfers of the node in the present and in the snapshot. -/
noncomputable def Δ (W W₀ : ℕ → List ℕ) (k x z : ℕ) : ℤ :=
  (transfer (concatW W k) x z : ℤ) - transfer (concatW W₀ k) x z

/-- Case "Weights", one path: `p` starts at `x`, its end is *allowed* (in `Z = [z₀, z₁]`; it is `≥ x`,
because a path does not decrease), and its value with the weight of its end is the largest for the start
`x`. -/
def OptW (W : ℕ → List ℕ) (k z₀ z₁ : ℕ) (ω : ℕ → ℤ) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  (IsPath k p x (p k) ∧ z₀ ≤ p k ∧ p k ≤ z₁) ∧
    ∀ π, IsPath k π x (π k) → z₀ ≤ π k → π k ≤ z₁ → pathVal W k π + ω (π k) ≤ pathVal W k p + ω (p k)

/-- The setting in the case "Weights": `X = [x₀, x₁]`, `Z = [z₀, z₁]` with `x₁ ≤ z₁`; `p` and `p'` are
optimal in the present for the starts `x₀` and `x₁`, `q` and `q'` in the snapshot; `p ≤ p'` and
`q ≤ q'`. -/
structure WeightsCase (W W₀ : ℕ → List ℕ) (k x₀ x₁ z₀ z₁ : ℕ) (ω : ℕ → ℤ) (p p' q q' : ℕ → ℕ) : Prop where
  hX : x₀ ≤ x₁
  hZ : z₀ ≤ z₁
  hXZ : x₁ ≤ z₁
  hp : OptW W k z₀ z₁ ω x₀ p
  hp' : OptW W k z₀ z₁ ω x₁ p'
  hq : OptW W₀ k z₀ z₁ ω x₀ q
  hq' : OptW W₀ k z₀ z₁ ω x₁ q'
  hpp' : PathLE k p p'
  hqq' : PathLE k q q'

/-- The setting in the case "Pairs": `X × Z` is a box; `p` and `q` are optimal for the pair `(x₀, z₀)`,
and `p'` and `q'` for the pair `(x₁, z₁)`; `p ≤ p'` and `q ≤ q'`. -/
structure PairsCase (W W₀ : ℕ → List ℕ) (k x₀ x₁ z₀ z₁ : ℕ) (p p' q q' : ℕ → ℕ) : Prop where
  hX : x₀ ≤ x₁
  hZ : z₀ ≤ z₁
  h₀ : x₀ ≤ z₀
  h₁ : x₁ ≤ z₁
  hp : IsOptPath W k x₀ z₀ p
  hp' : IsOptPath W k x₁ z₁ p'
  hq : IsOptPath W₀ k x₀ z₀ q
  hq' : IsOptPath W₀ k x₁ z₁ q'
  hpp' : PathLE k p p'
  hqq' : PathLE k q q'

/-- One line of (eq:certified): `T_t - T₀_t = c_t` on the box `[p_{t-1}, p'_{t-1}] × [p_t, p'_t]` for all
children `t = 1, …, k` (below, child `t + 1` for `t < k`). Only feasible pairs count. -/
def CertLine (W W₀ : ℕ → List ℕ) (k : ℕ) (p p' : ℕ → ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ t < k, ∀ a b, p t ≤ a → a ≤ p' t → p (t + 1) ≤ b → b ≤ p' (t + 1) → a ≤ b →
    (transfer (W (t + 1)) a b : ℤ) - transfer (W₀ (t + 1)) a b = c (t + 1)

/-- "We call the four paths *certified* if for every child `t` there are numbers `c_t` and `c₀_t` such
that" both lines of (eq:certified) hold. Here with the numbers `c` and `c₀`. -/
structure Certified (W W₀ : ℕ → List ℕ) (k : ℕ) (p p' q q' : ℕ → ℕ) (c c₀ : ℕ → ℤ) : Prop where
  /-- the boxes of the present -/
  present : CertLine W W₀ k p p' c
  /-- the boxes of the snapshot -/
  snapshot : CertLine W W₀ k q q' c₀

/-- "the corridors *meet* at cut `t` if these two intervals have a common height" -/
def Meet (p p' q q' : ℕ → ℕ) (t : ℕ) : Prop := ∃ h, (p t ≤ h ∧ h ≤ p' t) ∧ (q t ≤ h ∧ h ≤ q' t)

/-- "otherwise they are *apart* there" -/
def Apart (p p' q q' : ℕ → ℕ) (t : ℕ) : Prop := ¬ Meet p p' q q' t

end RangeLIS.PaperText
