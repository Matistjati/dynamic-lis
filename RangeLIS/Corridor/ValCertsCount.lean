module

public import RangeLIS.Corridor.ValCertsNode
public import RangeLIS.Corridor.ValFacts
public import RangeLIS.Corridor.ValCertsAgree

/-!
# How many answers are open

A part of a larger file of the development: only what the theorems and tests of this project use, `splits`,
`verdict_count`, `agree_count`, `agree_count'`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V5

open Steps

variable {B C : Type} {n : ℕ}

/-! ### Stages 1 and 2 -/

/-- The two differences of scores of a pane are different. -/
def splits (p : Pane) : Bool := !decide (p.now1.score - p.old1.score = p.now0.score - p.old0.score)

theorem verdict_count : ∀ (ps : List Pane) (u w : List Bool), ((ps.zip (u.zip w)).map verdict).count none ≤
    u.count false + w.count false + (ps.zip (u.zip w)).countP fun t => t.2.1 && t.2.2 && splits t.1
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | p :: ps, a :: u, c :: w => by
    have := verdict_count ps u w
    simp only [List.zip_cons_cons, List.map_cons, List.count_cons, List.countP_cons]
    have hs : splits p = !decide (p.now1.score - p.old1.score = p.now0.score - p.old0.score) := rfl
    by_cases h : p.now1.score - p.old1.score = p.now0.score - p.old0.score
    · have hs : splits p = false := by rw [hs, decide_eq_true h]; rfl
      cases a <;> cases c <;> simp [verdict, hs, h] <;> omega
    · have hs : splits p = true := by rw [hs, decide_eq_false h]; rfl
      cases a <;> cases c <;> simp [verdict, hs, h] <;> omega

/-- **Count 2.** The open panes: uncertified present pairs, uncertified snapshot pairs, and panes with both certified whose two
differences of scores are different. No hypothesis. -/
theorem agree_count (V : Lvl C) (b : Block C) (rev : Bool) (ps : List Pane) :
    (agree V b rev ps).val.count none ≤ (V.certs b rev (ps.map nowPair)).val.count false +
      (V.certs b rev (ps.map oldPair)).val.count false +
      (ps.zip ((V.certs b rev (ps.map nowPair)).val.zip (V.certs b rev (ps.map oldPair)).val)).countP
        fun t => t.2.1 && t.2.2 && splits t.1 := by
  rw [agree_val]; exact verdict_count _ _ _

/-- The same with all panes whose two differences are different. -/
theorem agree_count' (V : Lvl C) (b : Block C) (rev : Bool) (ps : List Pane) :
    (agree V b rev ps).val.count none ≤ (V.certs b rev (ps.map nowPair)).val.count false +
      (V.certs b rev (ps.map oldPair)).val.count false + ps.countP splits := by
  refine (agree_count V b rev ps).trans (Nat.add_le_add_left ?_ _)
  generalize (V.certs b rev (ps.map nowPair)).val.zip (V.certs b rev (ps.map oldPair)).val = us
  induction ps generalizing us with
  | nil => simp
  | cons p ps ih =>
    cases us with
    | nil => simp
    | cons a us =>
      have := ih us
      simp only [List.zip_cons_cons, List.countP_cons]
      cases a.1 <;> cases a.2 <;> cases splits p <;> simp <;> omega

end RangeLIS.Corridor.Alg.V5
