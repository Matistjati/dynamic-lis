import RangeLIS.Curve.HSolve

/-!
# Letter H: the theorem on corrected maxima (H, all steps together)

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High
open RangeLIS.Steps

variable {ι σ : Type} [DecidableEq ι]

/-- **H** with the budgets of `Group.Budget`.  For matrices, cells and layers as in the text, and reads with the laws and prices of `Reads.Good`, the procedure `solve` answers every request once and rightly, for at most
`C · pr · (t+1)³ (L+1)³ (D+1)³ · (1 + b + F + Σ_c (1 + A_c + v_c))` steps; the sum is over the visited layers, `F` is the allowance of one depth.
Here `b < 2^D`; `t` is the number of layers at a terminal; `2^L` is larger than the number of pivots and than a multiple of the budgets. -/
theorem ordered_maxima : ∃ C : ℕ, ∀ (ι σ : Type) [DecidableEq ι] (G : Group ι) (E : Reads ι σ) (I : ι → σ → (ℤ → ℤ) → Prop) (F : ℕ) (A v : ι → ℕ) (t D L miss pr : ℕ),
    G.Ok t → G.Dense D miss → E.Good G I F pr → G.Budget A v → 1 ≤ pr → G.b < 2 ^ D →
    (∀ c ∈ G.vis, (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L ∧ 100 * (D + 1) * (A c + 1) ≤ 2 ^ L) →
    let r := solve E G.box G.j L G.dl G.dh G.d G.e G.b G.vis D (t * (L + 2) + 1)
    (∀ a ∈ r.val, 0 ≤ a.i ∧ a.i < G.b ∧ G.Right D miss a) ∧ (∀ i, 0 ≤ i → i < G.b → ∃ a ∈ r.val, a.i = i) ∧ (r.val.length : ℤ) = max 0 G.b ∧
    r.cost ≤ C * pr * (t + 1) ^ 3 * (L + 1) ^ 3 * (D + 1) ^ 3 * (1 + G.b.toNat + F + sumL G.vis fun c => 1 + A c + v c) :=
  ⟨20000, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hD hE hB hp hb hL => solve_spec h hE hB hp hD hb hL⟩

end RangeLIS.Curve.High
