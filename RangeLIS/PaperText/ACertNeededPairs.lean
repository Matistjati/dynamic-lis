import RangeLIS.PaperText.ACertNeeded

set_option linter.style.longLine false

/-!
# Section 14 of paper 1: every condition of `thm:certificate`(b) is needed: the examples

`pairs_needed`, and the two examples of the text (Remark "needed") with everything that is said about them.
-/

namespace RangeLIS.PaperText

open Inst

/-- The twelve conditions as a list (to check them one by one). -/
theorem PCond.all_of {P : PCond → Prop} (h : ∀ c ∈ [PCond.optP, .optP', .optQ, .optQ', .ordP, .ordQ, .present, .snapshot, .first, .last, .upper, .lower], P c)
    (c : PCond) : P c := h c (by cases c <;> decide)

instance (P : PCond → Prop) [DecidablePred P] : Decidable (∀ c, P c) :=
  decidable_of_iff (∀ c ∈ [PCond.optP, .optP', .optQ, .optQ', .ordP, .ordQ, .present, .snapshot, .first, .last, .upper, .lower], P c)
    ⟨PCond.all_of, fun h c _ => h c⟩

/-- **Every single condition of `thm:certificate`(b) is needed**: for each there are words, a box and four paths such that all other
conditions hold, but `Δ = c` is false for a pair of the box. The examples: words of the present, words of the snapshot, `x₀ x₁ z₀ z₁`,
`p, p', q, q'`, `c`, the numbers `c_t` and `c_t⁰` (empty for the line that does not hold); then the pair. That each of the two further
corners is needed alone is more than the text says. -/
theorem pairs_needed (c : PCond) : ∃ I : Inst, I.Base ∧ (∀ c', c' ≠ c → c'.Holds I) ∧ ¬ I.Claim := by
  match c with
  | .optP =>
    exact PCond.needed _ ⟨[[3], [1, 2]], [[], [2]], 0, 2, 3, 3, [0, 3, 3], [2, 3, 3], [0, 1, 3], [2, 2, 3], 1, [1, 0], [0, 0]⟩
      (by decide) (by decide) 1 3 (by decide)
  | .optP' =>
    exact PCond.needed _ ⟨[[2, 3], [1]], [[2], []], 0, 0, 1, 3, [0, 0, 1], [0, 0, 3], [0, 1, 1], [0, 2, 3], 1, [0, 1], [0, 0]⟩
      (by decide) (by decide) 0 2 (by decide)
  | .optQ =>
    exact PCond.needed _ ⟨[[], [2]], [[3], [1, 2]], 0, 2, 3, 3, [0, 1, 3], [2, 2, 3], [0, 3, 3], [2, 3, 3], -1, [0, 0], [-1, 0]⟩
      (by decide) (by decide) 1 3 (by decide)
  | .optQ' =>
    exact PCond.needed _ ⟨[[2], []], [[2, 3], [1]], 0, 0, 1, 3, [0, 1, 1], [0, 2, 3], [0, 0, 1], [0, 0, 3], -1, [0, 0], [0, -1]⟩
      (by decide) (by decide) 0 2 (by decide)
  | .ordP =>
    exact PCond.needed _ ⟨[[], [1, 3], [2]], [[], [], [2]], 0, 2, 4, 4, [0, 0, 4, 4], [2, 2, 3, 4], [0, 1, 1, 4], [2, 2, 2, 4], 1, [0, 0, 0], [0, 0, 0]⟩
      (by decide) (by decide) 1 4 (by decide)
  | .ordQ =>
    exact PCond.needed _ ⟨[[], [], [2]], [[], [1, 3], [2]], 0, 2, 4, 4, [0, 1, 1, 4], [2, 2, 2, 4], [0, 0, 4, 4], [2, 2, 3, 4], -1, [0, 0, 0], [0, 0, 0]⟩
      (by decide) (by decide) 1 4 (by decide)
  | .present =>
    exact PCond.needed _ ⟨[[2], [1]], [[], []], 0, 1, 1, 2, [0, 0, 1], [1, 2, 2], [0, 1, 1], [1, 1, 2], 1, [], [0, 0]⟩
      (by decide) (by decide) 1 1 (by decide)
  | .snapshot =>
    exact PCond.needed _ ⟨[[], [], [2, 1]], [[], [3], [1]], 0, 1, 2, 3, [0, 1, 1, 2], [1, 1, 1, 3], [0, 0, 0, 2], [1, 2, 3, 3], 0, [0, 0, 1], []⟩
      (by decide) (by decide) 1 2 (by decide)
  | .first =>
    exact PCond.needed _ ⟨[[2], [3, 1]], [[], [3, 1]], 0, 1, 2, 3, [0, 2, 2], [1, 2, 3], [0, 0, 2], [1, 1, 3], 1, [1, 0], [0, 0]⟩
      (by decide) (by decide) 0 2 (by decide)
  | .last =>
    exact PCond.needed _ ⟨[[3, 1], [2]], [[3, 1], []], 0, 1, 2, 3, [0, 1, 2], [1, 1, 3], [0, 2, 2], [1, 3, 3], 1, [0, 1], [0, 0]⟩
      (by decide) (by decide) 1 3 (by decide)
  | .upper =>
    exact PCond.needed _ ⟨[[6, 1], [2, 3, 7], [9, 5]], [[6, 1], [], [9, 5]], 0, 1, 8, 9, [0, 1, 8, 8], [1, 1, 8, 9], [0, 4, 4, 8], [1, 6, 6, 9], 2, [0, 3, 0], [0, 0, 0]⟩
      (by decide) (by decide) 0 9 (by decide)
  | .lower =>
    exact PCond.needed _ ⟨[[2], [4, 1], [3]], [[], [4, 1], []], 0, 1, 3, 4, [0, 2, 2, 3], [1, 2, 2, 4], [0, 0, 3, 3], [1, 1, 4, 4], 1, [1, 0, 1], [0, 0, 0]⟩
      (by decide) (by decide) 1 3 (by decide)

/-- All conditions together are possible, also with corridors that are apart: the words `2`, empty, `3` are inserted into the empty snapshot, box
`{0,1} × {3,4}`, `Δ = 2`. -/
example : ∃ I : Inst, I.Base ∧ (∀ c : PCond, c.Holds I) ∧ ∃ t ≤ I.k, Apart (path I.p) (path I.p') (path I.q) (path I.q') t := by
  refine ⟨⟨[[2], [], [3]], [[], [], []], 0, 1, 3, 4, [0, 2, 2, 3], [1, 2, 2, 4], [0, 0, 3, 3], [1, 1, 4, 4], 2, [1, 0, 1], [0, 0, 0]⟩,
    base_C _ (by decide), fun c => c.holds_C _ ?_, 1, by decide, fun ⟨h, h1, h2⟩ => absurd (h1.1.trans h2.2) (by decide)⟩
  revert c; decide

/-! ### The two examples of the text -/

/-- Remark "needed", the first example. "Let the node have three children with the snapshot words `4 1`, the empty word, and `10 5 6`, and let
`2,3,7,8,9` be inserted into the second child. For the box `{0,1} × {9,10}` the four paths can be certified, and `Δ = 3` at `(0,9)` and at
`(1,10)`. But `Δ(0,10) = 4` and `Δ(1,9) = 2`." Difference: none. -/
theorem rem_needed_corner : ∃ I : Inst, I.now = [[4, 1], [2, 3, 7, 8, 9], [10, 5, 6]] ∧ I.old = [[4, 1], [], [10, 5, 6]] ∧
    (I.x₀ = 0 ∧ I.x₁ = 1 ∧ I.z₀ = 9 ∧ I.z₁ = 10) ∧ I.Base ∧ (∀ c : PCond, c ≠ .upper → c ≠ .lower → c.Holds I) ∧
    I.D 0 9 = 3 ∧ I.D 1 10 = 3 ∧ I.D 0 10 = 4 ∧ I.D 1 9 = 2 := by
  refine ⟨⟨[[4, 1], [2, 3, 7, 8, 9], [10, 5, 6]], [[4, 1], [], [10, 5, 6]], 0, 1, 9, 10, [0, 1, 9, 9], [1, 1, 9, 10], [0, 4, 4, 9], [1, 4, 4, 10],
    3, [0, 5, 0], [0, 0, 0]⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, base_C _ (by decide), fun (c : PCond) h1 h2 => c.holds_C _ ?_, ?_⟩
  · revert c; decide
  · simp only [D_C]; decide

/-- `p` is the greatest optimal path from `x` to `z` through the three words `L`. -/
def Greatest3 (L : List (List ℕ)) (x z : ℕ) (p : List ℕ) : Prop := IsOptPath (words L) 3 x z (path p) ∧
  ∀ r, IsOptPath (words L) 3 x z r → PathLE 3 r (path p)

theorem greatest3 (L : List (List ℕ)) (x z a₀ b₀ : ℕ) (h0 : x ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ z)
    (h1 : transferRec (words L 1) x a₀ + transferRec (words L 2) a₀ b₀ + transferRec (words L 3) b₀ z = transferRec (concatW (words L) 3) x z)
    (h2 : ∀ a ∈ List.range (z + 1), ∀ b ∈ List.range (z + 1), a ≤ b →
      transferRec (words L 1) x a + transferRec (words L 2) a b + transferRec (words L 3) b z = transferRec (concatW (words L) 3) x z →
      a ≤ a₀ ∧ b ≤ b₀) : Greatest3 L x z [x, a₀, b₀, z] := by
  have e : ∀ r : ℕ → ℕ, pathVal (words L) 3 r = (transferRec (words L 1) (r 0) (r 1) + transferRec (words L 2) (r 1) (r 2) +
      transferRec (words L 3) (r 2) (r 3) : ℕ) := fun r => by
    simp only [pathVal, Finset.sum_range_succ, Finset.sum_range_zero, transfer_eq_rec]; push_cast; ring
  refine ⟨⟨⟨rfl, rfl, fun t ht => ?_⟩, ?_⟩, fun r ⟨⟨r0, r3, hr⟩, hv⟩ t ht => ?_⟩
  · obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    exacts [h0.1, h0.2.1, h0.2.2]
  · rw [e, transfer_eq_rec]; exact_mod_cast h1
  · have m0 := hr 0 (by omega)
    have m1 := hr 1 (by omega)
    have m2 := hr 2 (by omega)
    rw [e, transfer_eq_rec, r0, r3] at hv
    simp only [Nat.reduceAdd] at m0 m1 m2
    obtain ⟨g1, g2⟩ := h2 (r 1) (List.mem_range.2 (by omega)) (r 2) (List.mem_range.2 (by omega)) m1 (by exact_mod_cast hv)
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    exacts [r0.le, g1, g2, r3.le]

/-- Remark "needed", the second example. "Let the snapshot words be empty, `3` and `1`, and the present words empty, empty and `2 1`. Consider
the box `{0,1} × {2,3}` and, for its two pairs `(0,2)` and `(1,3)`, the greatest optimal paths. The first line of (eq:certified) is true, the
corridors meet at all cuts, and `Δ = 0` at both pairs. But `Δ(1,2) = 1`." Difference: none. -/
theorem rem_needed_snapshot : ∃ I : Inst, I.now = [[], [], [2, 1]] ∧ I.old = [[], [3], [1]] ∧
    (I.x₀ = 0 ∧ I.x₁ = 1 ∧ I.z₀ = 2 ∧ I.z₁ = 3) ∧ I.Base ∧ (∀ c : PCond, c ≠ .snapshot → c.Holds I) ∧
    (Greatest3 I.now 0 2 I.p ∧ Greatest3 I.now 1 3 I.p' ∧ Greatest3 I.old 0 2 I.q ∧ Greatest3 I.old 1 3 I.q') ∧
    (∀ t ≤ 3, Meet (path I.p) (path I.p') (path I.q) (path I.q') t) ∧
    I.D 0 2 = 0 ∧ I.D 1 3 = 0 ∧ I.D 1 2 = 1 := by
  refine ⟨⟨[[], [], [2, 1]], [[], [3], [1]], 0, 1, 2, 3, [0, 1, 1, 2], [1, 1, 1, 3], [0, 0, 0, 2], [1, 2, 3, 3], 0, [0, 0, 1], []⟩,
    rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, base_C _ (by decide), fun (c : PCond) h1 => c.holds_C _ ?_,
    ⟨greatest3 _ _ _ _ _ (by decide) (by decide) (by decide), greatest3 _ _ _ _ _ (by decide) (by decide) (by decide),
      greatest3 _ _ _ _ _ (by decide) (by decide) (by decide), greatest3 _ _ _ _ _ (by decide) (by decide) (by decide)⟩, fun t ht => ?_, ?_⟩
  · revert c; decide
  · obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    exacts [⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩]
  · simp only [D_C]; decide

end RangeLIS.PaperText
