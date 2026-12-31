import RangeLIS.PaperText.FTurn
import RangeLIS.PaperText.EScores

/-!
# The text in Lean, §4: "Turning" (the longer text)

**Paper:** `lem:file`.

The turned grid is `turn X n P`, a turned point `turnPt X n c`, a turned vertex `turnV X n u` (`FDefs.lean`).  `turn_text` says the sentences about points, vertices and slabs, `turn_antichain` that about antichains, `turn_pairs` and `turn_boxes` those about lists of pairs and of products.
lem:file is `Below.TextFile.lem_file_T`, (eq:below-answer) is `E.eq_below_answer`, (eq:route) is `E.eq_route`: all three as in the text.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.PaperText.Below

variable {X n : ℤ}

/-- "`ch(u,v)` is the turned score from `v̄` to `ū`: the condition `u < c ≤ v` says the same as `v̄ < c̄ ≤ ū`, where `c̄` is the turned *point*. … if `p` is a point in slot `p₁`, then the turned vertex `p̄` has the first coordinate `X - p₁`, and the turned point is in the next slot, `X - p₁ + 1`.
A slab `(a,b]` becomes `(X-b, X-a]`. So the turned vertices of its points have first coordinates from `X-b` to `X-a-1`, and the left border `X-b` of the turned slab is possible" (it is taken by a point in slot `b`). -/
theorem turn_text (P : Finset Pt) :
    (∀ u v, ch P u v = ch (turn X n P) (turnV X n v) (turnV X n u)) ∧
    (∀ u v c : Pt, u ≺ c ∧ c ≤ v ↔ turnV X n v ≺ turnPt X n c ∧ turnPt X n c ≤ turnV X n u) ∧
    (∀ p : Pt, (turnV X n p).1 = X - p.1 ∧ (turnPt X n p).1 = X - p.1 + 1) ∧
    ∀ (a b : ℤ) (c : Pt), (a < c.1 ∧ c.1 ≤ b ↔ X - b < (turnPt X n c).1 ∧ (turnPt X n c).1 ≤ X - a) ∧
      (a < c.1 ∧ c.1 ≤ b ↔ X - b ≤ (turnV X n c).1 ∧ (turnV X n c).1 ≤ X - a - 1) ∧ (c.1 = b ↔ (turnV X n c).1 = X - b) := by
  refine ⟨fun u v => (ch_turn P u v).symm, fun u v c => turn_between.symm, fun p => ?_, fun a b c => ?_⟩
  · exact ⟨rfl, by show X + 1 - p.1 = X - p.1 + 1; ring⟩
  · simp only [turnV, turnPt]; omega

/-- The transfer: "a pair `(x,z)` of heights becomes the pair `(n-z, n-x)`". -/
theorem turn_transfer (P : Finset Pt) (a b x z : ℤ) : tr P a b x z = tr (turn X n P) (X - b) (X - a) (n - z) (n - x) := (ch_turn P (a, x) (b, z)).symm

/-- "An antichain that is listed by increasing heights is listed in the turned grid in the reversed order", as vertices. -/
theorem turn_antichain {ps : List Pt} (h : ps.Pairwise fun p q => q.1 ≤ p.1 ∧ p.2 < q.2) : (ps.map (turnV X n)).reverse.Pairwise fun p q => q.1 ≤ p.1 ∧ p.2 < q.2 := by
  rw [List.pairwise_reverse, List.pairwise_map]
  exact h.imp fun {p q} h => by simp only [turnV]; omega

/-- "If neither coordinate decreases along a list of such pairs, then neither increases along the turned list. So we have to reverse the list, and then it is ordered in the same sense again." -/
theorem turn_pairs {L : List (ℤ × ℤ)} (h : L.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) :
    ((L.map fun q => (n - q.2, n - q.1)).Pairwise fun p q => q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧
    (L.map fun q => (n - q.2, n - q.1)).reverse.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have t : (L.map fun q => (n - q.2, n - q.1)).Pairwise fun p q => q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
    rw [List.pairwise_map]; exact h.imp fun {p q} h => by dsimp only; omega
  exact ⟨t, List.pairwise_reverse.2 t⟩

/-- A product `[x₁,x₂] × [z₁,z₂]` of intervals becomes `[n-z₂,n-z₁] × [n-x₂,n-x₁]`. -/
def turnBox (n : ℤ) (B : (ℤ × ℤ) × ℤ × ℤ) : (ℤ × ℤ) × ℤ × ℤ := ((n - B.2.2, n - B.2.1), n - B.1.2, n - B.1.1)

/-- "The same holds for lists of products of intervals": the turned product has the turned pairs, and an ordered list (no pair of a later product is before one of an earlier product in either coordinate) is ordered again after it has been reversed. -/
theorem turn_boxes {L : List ((ℤ × ℤ) × ℤ × ℤ)} (h : L.Pairwise fun B C => B.1.2 ≤ C.1.1 ∧ B.2.2 ≤ C.2.1) :
    (∀ B x z, ((turnBox n B).1.1 ≤ n - z ∧ n - z ≤ (turnBox n B).1.2) ∧ (turnBox n B).2.1 ≤ n - x ∧ n - x ≤ (turnBox n B).2.2 ↔ (B.1.1 ≤ x ∧ x ≤ B.1.2) ∧ B.2.1 ≤ z ∧ z ≤ B.2.2) ∧
    (L.map (turnBox n)).reverse.Pairwise fun B C => B.1.2 ≤ C.1.1 ∧ B.2.2 ≤ C.2.1 := by
  refine ⟨fun B x z => by simp only [turnBox]; omega, ?_⟩
  rw [List.pairwise_reverse, List.pairwise_map]
  exact h.imp fun {p q} h => by simp only [turnBox]; omega

end RangeLIS.Curve.Text
