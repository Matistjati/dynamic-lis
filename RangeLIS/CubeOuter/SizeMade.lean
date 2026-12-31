module

public import RangeLIS.CubeOuter.SizeWords
public import RangeLIS.CubeBlock.SizeFace

/-!
# The numbers inside the indices, and what is known about an index

The outer layers prove that every leg index and every short index in the state of `cubeSpace` is `MadeLegs` or `MadeShort`: it was built from the points
`Z` of one window, and then `k` points of this window appeared or disappeared. They also prove `k ≤ T` (`SizeSlot.lean`: at most `2 (T / 4)`), for every
policy and on every tape. Together:

* **`inside_legs`, `inside_short`**: all numbers in an index are at most `innerBound n = 280 (n + 1)^3`, and the sums in its stores of weighted cells at
  most `sumBound n T`, about `1124 T (n + 1)^3`. Here `n` is the number of the chain: cells, plus `M`, plus the bound for the values, plus 3.
* For the correctness invariants of these parts there are `MadeLegs.good` and `MadeShort.good`: an index that is `Made` satisfies the invariant of
  `LegsGoodS` or `ShortGoodS`.

`before` is the first state that an event returns. For the real indices it is the old state itself, but the contracts do not say so.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock RangeLIS.Steps

/-- The point `z` appears (`add`) or disappears: `Z` before, `Z'` after. -/
def Edit (add : Bool) (Z Z' : Grid) (z : Point) (l r : ℤ) : Prop := if add then Grew Z Z' z l r else Grew Z' Z z l r

/-- **A leg index** for the pivots `ps` in the window `w`, `k` changes after its build. `Z` are the points of the window now. -/
inductive MadeLegs {σ : Type} (O : LegOps σ) (T n : ℕ) (l r : ℤ) (w : Win) (ps : List Point) : Grid → ℕ → σ → Prop where
  | new {Z : Grid} (ends : Words.win n w) (sorted : Sorted Z) (all : w.pts Z l r = Z) (small : Small n l r Z) (low : Low T w Z l r)
      (stairs : Stairs ps) (sub : ∀ p ∈ ps, p ∈ Z) (len : Z.length ≤ n) : MadeLegs O T n l r w ps Z 0 (O.build w Z ps).val
  | before {Z Z' : Grid} {k : ℕ} {s : σ} {z : Point} {add : Bool} (h : MadeLegs O T n l r w ps Z k s) (lt : k < T) (holds : w.Holds z.2)
      (fit : Fit n z.2) (edit : Edit add Z Z' z l r) : MadeLegs O T n l r w ps Z k (O.event s z add).val.1
  | after {Z Z' : Grid} {k : ℕ} {s : σ} {z : Point} {add : Bool} (h : MadeLegs O T n l r w ps Z k s) (lt : k < T) (holds : w.Holds z.2)
      (fit : Fit n z.2) (edit : Edit add Z Z' z l r) : MadeLegs O T n l r w ps Z' (k + 1) (O.event s z add).val.2.1

/-- **A short index** of the window `w`, `k` changes after its build. -/
inductive MadeShort {σ : Type} (O : ShortOps σ) (T n : ℕ) (l r : ℤ) (w : Win) : Grid → ℕ → σ → Prop where
  | new {Z : Grid} (ends : Words.win n w) (sorted : Sorted Z) (all : w.pts Z l r = Z) (small : Small n l r Z) (low : Low T w Z l r)
      (scale : w.k = 0) (len : Z.length ≤ n) : MadeShort O T n l r w Z 0 (O.build w Z).val
  | before {Z Z' : Grid} {k : ℕ} {s : σ} {z : Point} {add : Bool} (h : MadeShort O T n l r w Z k s) (lt : k < T) (holds : w.Holds z.2)
      (fit : Fit n z.2) (edit : Edit add Z Z' z l r) : MadeShort O T n l r w Z k (O.event s z add).val.1
  | after {Z Z' : Grid} {k : ℕ} {s : σ} {z : Point} {add : Bool} (h : MadeShort O T n l r w Z k s) (lt : k < T) (holds : w.Holds z.2)
      (fit : Fit n z.2) (edit : Edit add Z Z' z l r) : MadeShort O T n l r w Z' (k + 1) (O.event s z add).val.2.1

variable {σ : Type} {T n k : ℕ} {l r : ℤ} {w : Win} {ps : List Point} {Z : Grid} {s : σ}

theorem MadeLegs.le {O : LegOps σ} (h : MadeLegs O T n l r w ps Z k s) : k ≤ T := by induction h <;> omega

theorem MadeShort.le {O : ShortOps σ} (h : MadeShort O T n l r w Z k s) : k ≤ T := by induction h <;> omega

namespace Words

/-- The bound for the numbers inside an index, but for the sums. -/
def innerBound (n : ℕ) : ℤ := K9.cap (n + 1) n

/-- The bound for the sums in the stores of weighted cells of an index, after at most `T` changes. -/
def sumBound (n T : ℕ) : ℤ := K9.grown (n + 1) n T

/-- What an index is told about the strip. -/
structure Strip (n : ℕ) (l r : ℤ) : Prop where
  left : -(n + 1) ≤ l
  le : l ≤ r
  right : r ≤ n + 1
  wide : r - l ≤ n

theorem Strip.room (h : Strip n l r) : K9.Room ((n : ℤ) + 1) n l r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨le_rfl, by rw [abs_le]; omega, by rw [abs_le]; omega⟩

/-- The points of a window. -/
theorem Strip.pts (h : Strip n l r) (all : w.pts Z l r = Z) (small : Small n l r Z) : ∀ z ∈ Z, CubeBlock.Nums.pt ((n : ℤ) + 1) z := fun z hz => by
  have hz' : z ∈ w.pts Z l r := by rw [all]; exact hz
  have a : (l < z.1 ∧ z.1 ≤ r) ∧ w.Holds z.2 := by simpa [Win.pts, hz] using hz'
  have b := small.2.2 z hz a.1.1 a.1.2
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Fit at b
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

theorem legs_held (h : Strip n l r) {ps : List Point} {s : LegT} (m : MadeLegs (legsAt T n l r) T n l r w ps Z k s) : K9.Leg ((n : ℤ) + 1) n k s := by
  induction m with
  | new ends sorted all small low stairs sub len =>
    have hz := h.pts all small
    have nd : ps.Nodup := stairs.imp fun h e => by subst e; exact absurd h.2 (lt_irrefl _)
    exact K9.leg_new T h.room _ hz (fun p hp => hz p (sub p hp)) len ((nd.subperm sub).length_le.trans len)
  | before m lt holds fit edit ih => rw [(K9.leg_change ih _ _).1]; exact ih
  | after m lt holds fit edit ih => exact (K9.leg_change ih _ _).2

theorem short_held (h : Strip n l r) {s : ShortT} (m : MadeShort (shortsAt n l r) T n l r w Z k s) : K9.Short ((n : ℤ) + 1) n k s := by
  induction m with
  | new ends sorted all small low scale len =>
    exact K9.short_new h.room (fun x hx => (opt_iff.1 ends.1 x hx).trans (by omega)) len
  | before m lt holds fit edit ih => rw [(K9.short_change ih _ _).1]; exact ih
  | after m lt holds fit edit ih => exact (K9.short_change ih _ _).2

/-- **The insides of a leg index of the program.** -/
theorem inside_legs (h : Strip n l r) {ps : List Point} {s : LegT} (m : MadeLegs (legsAt T n l r) T n l r w ps Z k s) :
    inside (innerBound n) (sumBound n T) (.inl s) := ((legs_held h m).mono m.le).nums

/-- **The insides of a short index of the program.** -/
theorem inside_short (h : Strip n l r) {s : ShortT} (m : MadeShort (shortsAt n l r) T n l r w Z k s) :
    inside (innerBound n) (sumBound n T) (.inr s) := ((short_held h m).mono m.le).nums

theorem inner_eq (n : ℕ) : innerBound n = 280 * ((n : ℤ) + 1) ^ 3 := by unfold innerBound K9.cap; ring

theorem sum_le (n T : ℕ) : sumBound n T ≤ 1128 * (T + 1) * ((n : ℤ) + 1) ^ 3 := by
  have e : sumBound n T = 4 * n + T * (4 * (280 * ((n : ℤ) + 1) ^ 3) + 4 * n + 4) := by rw [← inner_eq]; rfl
  have c : ((n : ℤ) + 1) ≤ ((n : ℤ) + 1) ^ 3 := le_self_pow₀ (by omega) (by norm_num)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℤ) T), mul_nonneg (Nat.cast_nonneg (α := ℤ) T) (show (0 : ℤ) ≤ (n + 1) ^ 3 by positivity)]

end Words

/-! ### The points of a window -/

theorem win_pts_pts (w : Win) (X : Grid) (l r : ℤ) : w.pts (w.pts X l r) l r = w.pts X l r := by
  unfold Win.pts
  rw [List.filter_filter]
  simp

theorem low_pts {X : Grid} (h : Low T w X l r) : Low T w (w.pts X l r) l r := by unfold Low; rwa [win_pts_pts]

theorem small_pts {X : Grid} (h : Small n l r X) (w : Win) : Small n l r (w.pts X l r) :=
  ⟨h.1, h.2.1, fun z hz => h.2.2 z (List.mem_of_mem_filter hz)⟩

theorem mem_win_pts {X : Grid} {z : Point} : z ∈ w.pts X l r ↔ z ∈ X ∧ (l < z.1 ∧ z.1 ≤ r) ∧ w.Holds z.2 := by
  simp [Win.pts, and_assoc]

/-- A change of the strip is one of every window that holds the value. -/
theorem edit_pts {add : Bool} {X X' : Grid} {z : Point} (h : Edit add X X' z l r) (hw : w.Holds z.2) :
    Edit add (w.pts X l r) (w.pts X' l r) z l r := by
  have key : ∀ {lo hi : Grid}, Grew lo hi z l r → Grew (w.pts lo l r) (w.pts hi l r) z l r := fun {lo hi} g =>
    ⟨g.sorted.filter _, mem_win_pts.2 ⟨g.mem, ⟨g.left, g.right⟩, hw⟩, by unfold Win.pts; rw [g.eq, List.erase_filter], g.left, g.right⟩
  cases add
  · exact key h
  · exact key h

/-- A window that does not hold the value keeps its points. -/
theorem edit_far {add : Bool} {X X' : Grid} {z : Point} (h : Edit add X X' z l r) (hw : ¬ w.Holds z.2) : w.pts X' l r = w.pts X l r := by
  cases add
  · exact O6.pts_far hw (show Grew X' X z l r from h)
  · exact (O6.pts_far hw (show Grew X X' z l r from h)).symm

end DynLIS.CubeOuter
