import RangeLIS.Curve.TServices

/-!
# T4 and T5: the statements

**Paper:** `lem:regions`, `lem:dates`.

| text | here |
|---|---|
| T4, "Every feasible pair is in exactly one", at every date | `History.Good.one_owner` (`TLives`) |
| T4, "each earlier region is a union of later regions" | `History.Good.refines` (`TLives`) |
| T4, "At each event only the path containing that point in its span sees the event"; the path has logarithmic length | `History.Good.path_length` (`TCount`) |
| T5, "Sum signed changes on the pieces of `(u, t]` that each generation inside it served … This proves the sum by telescoping" | `History.Good.sum_lives`, for the retired regions alone `History.Good.sum_lost` (`TSum`) |
| T5, the classes "full life", "first partial life", "last partial life"; the sign of each | `History.Good.kinds` (`TSum`) |
| T5, "Compare backwards from that retirement to `u`": the change is a sum of as many masks as there are events between | `History.Good.piece_masks` (`TCount`) |
| T5, "this uses at most four flags" | `straddles_le` (`TCount`) |
| T5, "The first partial domains are disjoint among themselves at `u`, the last among themselves at `t`" | `inside_le`, `used_le` (`TValue`) |
| T5, "Each event is in only logarithmically many generations": the lives and their events | `History.Good.lives_events` (`TCount`), for the terms `seen_sum` (`TValue`) |
| T5, "No other region can change without a touched term"; "The list therefore has size `≲ k`" | `ListGood`, proved in `TFinal` |
| T5, (12) and the flags `≲ k` | `LostGood`, proved in `TFinal` |
| which partition the boxes of `t` are tested against | `History.Good.lost_box` (`TSum`): a box of either date without a flag lies in one retired region of the partition at `u`, or misses them all |

**What is given**: `Services.Good` (`TServices`), the answers of T1–T3 and of the ordinary terms with their prices.  `κ` is one reading, `φ` the flags of a screen for each event, `P C` the allowance of a term.
**What the price has**: the length `m` of the list, `k = t - u`, the number of levels, `w`, and `Σ P_C` over the touched terms in use at `u` and at `t`.  It has no term for older events and none for the terms of generations that are neither active at `u` nor at `t`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open DynLIS.CubeOuter (Price lg)

/-- **T5.**  The list `L` is ordered and of either date.  `n` bounds the length of the list and the number of touched terms.

*Answers*: a constant that is returned is `T t - T u` on the pairs of the box in retired original regions, and `0` on its other pairs.
*Flags*: at most `(6 + (4 + φ) w) · k · levels`.
*Price*: (12). -/
def LostGood (P : Price) : Prop := ∀ (G : History) (w κ φ n : ℕ) (PC : Term → ℕ) (Q : Services), G.Good w → Q.Good G n κ φ PC →
  ∀ (u t : ℕ) (L : List Box), u ≤ t → Ordered L → (∀ b ∈ L, b.Proper ∧ G.d ≤ b.r₁ ∧ b.c₂ ≤ G.e) → L.length ≤ n → (t - u) * G.levels * (w + 1) ≤ n →
  let r := lostT Q G.y u t L
  List.Forall₂ (Sure (G.lost u t)) L r.val ∧ r.val.countP Option.isNone ≤ (6 + (4 + φ) * w) * ((t - u) * G.levels) ∧
    r.cost ≤ P.unit n κ * (L.length + (t - u) * G.levels * (w + 1) + G.used PC u t u + G.used PC u t t + 1)

/-- **The list for S2**: the touched terms of the generations active at both dates, and the retired original regions as whole terms.  Everything is listed once, the list has at most `k · levels · (w + 1)` entries, and a pair outside the listed domains has not changed. -/
def ListGood (P : Price) : Prop := ∀ (G : History) (w κ φ n : ℕ) (PC : Term → ℕ) (Q : Services), G.Good w → Q.Good G n κ φ PC →
  ∀ (u t : ℕ), u ≤ t → (t - u) * G.levels * (w + 1) ≤ n →
  let r := changedT Q G.y u t
  (∀ C, C ∈ r.val.1.map Touched.C ↔ ∃ g ∈ G.V u, g ∈ G.V t ∧ C ∈ g.terms ∧ 0 < G.count C.dom u t) ∧ (r.val.1.map fun q => q.C.name).Nodup ∧
    (∀ g, g ∈ r.val.2 ↔ g ∈ G.V u ∧ g ∉ G.V t) ∧ r.val.2.Nodup ∧
    (∀ x j, G.d ≤ x → x ≤ j → j ≤ G.e → (∀ q ∈ r.val.1, ¬ q.C.dom.Owns x j) → (∀ g ∈ r.val.2, ¬ g.dom.Owns x j) → G.T t x j = G.T u x j) ∧
    r.val.1.length + r.val.2.length ≤ (t - u) * G.levels * (w + 1) ∧ r.cost ≤ P.unit n κ * ((t - u) * G.levels * (w + 1) + 1)

end RangeLIS.Curve
