import RangeLIS.PaperText.EScores

/-!
# `E*.lean`, part 15: `lem:one-leg` (a section of an earlier version of the text)

Proved here directly, as in the text, from `ch_gain`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- "an antichain": no two of the points are comparable by `<` -/
def AntiSet (L : Finset Pt) : Prop := ∀ p ∈ L, ∀ q ∈ L, ¬ SLt p q

/-- **`lem:one-leg`**: "If a point `c*` appears or disappears, then in each layer either the first legs `ch((a,x),p)` stay the same for all pivots, or the second legs `ch(p,(b,z))` do."
`P` is the state with `c*`, `P.erase c*` the one without it, and the layer `L` is any antichain; its points need not be in `P`. Difference: none (`a`, `b`, `x`, `z` are arbitrary). -/
theorem _root_.RangeLIS.PaperText.lem_one_leg {P : Finset Pt} (hP : OnePer P) (cs : Pt) (a b : ℤ) {L : Finset Pt} (hL : AntiSet L) :
    (∀ p ∈ L, ∀ x, ch (P.erase cs) (a, x) p = ch P (a, x) p) ∨ ∀ p ∈ L, ∀ z, ch (P.erase cs) p (b, z) = ch P p (b, z) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  push Not at h1 h2
  obtain ⟨p, hp, x, n1⟩ := h1
  obtain ⟨p', hp', z, n2⟩ := h2
  -- "If a first leg of `p` changes, then `c* ≤ p`."
  have g1 : cs ≤ p := (ch_gain hP (lt_of_le_of_ne (ch_erase hP cs _ _).1 n1)).2
  -- "If a second leg of `p'` changes, then `p' < c*`."
  have g2 : SLt p' cs := (ch_gain hP (lt_of_le_of_ne (ch_erase hP cs _ _).1 n2)).1
  -- "Together this gives `p' < p`, but the pivots form an antichain."
  exact hL p' hp' p hp ⟨g2.1.trans_le g1.1, g2.2.trans_le g1.2⟩

/-- both cases occur, and a layer of two pivots -/
example : AntiSet {(3, 1), (1, 2)} ∧ ch {(1, 2), (2, 3), (3, 1)} (0, 0) (1, 2) ≠ ch (Finset.erase {(1, 2), (2, 3), (3, 1)} (1, 2)) (0, 0) (1, 2) ∧
    ch {(1, 2), (2, 3), (3, 1)} (1, 2) (3, 3) ≠ ch (Finset.erase {(1, 2), (2, 3), (3, 1)} (2, 3)) (1, 2) (3, 3) := by
  refine ⟨by unfold AntiSet; decide, by decide, by decide⟩

end E
end RangeLIS.PaperText
