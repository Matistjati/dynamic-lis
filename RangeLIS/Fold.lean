module

public import RangeLIS.Monge

/-!
# The capped profile fold, identity (1)

A part of a larger file of the development: only what the theorems and tests of this project use, `rangeLis_eq_pts`,
`pts_pairwise`, `winD_bot_of_le`.
-/

@[expose] public section

namespace RangeLIS

/-! ### Helpers -/

/-- The range LIS is the LIS of the values of its points. -/
theorem rangeLis_eq_pts (a : Arr) (l r : ℕ) :
    rangeLis a l r = lis ((pts a l r).map Prod.snd) := by
  rw [rangeLis, vals_seg, pts, List.map_filterMap]
  congr 2
  funext i
  cases get a i <;> rfl

/-- Positions strictly increase along `pts`. -/
theorem pts_pairwise (a : Arr) (l r : ℕ) : (pts a l r).Pairwise (fun x y => x.1 < y.1) := by
  unfold pts
  rw [List.pairwise_filterMap]
  refine (List.pairwise_lt_range' (s := l) (n := r + 1 - l)).imp ?_
  intro i j hij p hp q hq
  rw [Option.map_eq_some_iff] at hp hq
  obtain ⟨v, -, rfl⟩ := hp
  obtain ⟨w, -, rfl⟩ := hq
  exact hij

/-- The profile above every key is the plain LIS of the piece. -/
theorem winD_bot_of_le (D : List Pt) (b : WithBot Key) (hb : ∀ q ∈ D, (key q : WithBot Key) ≤ b) :
    winD D ⊥ b = lis (D.map Prod.snd) := by
  unfold winD
  rw [List.filter_eq_self.2]
  intro q hq
  simp [inWin, hb q hq, WithBot.bot_lt_coe]

end RangeLIS
