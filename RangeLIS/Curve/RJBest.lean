import RangeLIS.Curve.RJointStatements
import RangeLIS.Curve.RShift

/-!
# R2, the choice between two halves: `Best`, `Dec`

**Paper:** `lem:joint`.

* `Best tie s t g w`: `w` is the least (`tie = false`) or the greatest (`tie = true`) place of the maximum of `g` on `s … t`.
* `beats`: "use both tie rules": the offer of the right half is taken, at the values of the two offers.
* `best_join`: the winner of two neighbouring intervals.
* `Dec`: "one gets the winner of the right half", as in `IsTh`.  `dec_pivot`, `dec_name`: the right half stays chosen when the pivot or the name grows.
* `coldTh_spec`: "until touched the initial threshold is given by bisection using the cold interval oracle".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood)
open DynLIS.CubeOuter (Price lg)

variable {tie : Bool} {g g' : ℤ → ℤ} {s t m w w' x y : ℤ}

/-- The offer `v` of the right half is taken against the offer `u` of the left half. -/
def beats (tie : Bool) (u v : ℤ) : Prop := u < v ∨ tie = true ∧ u = v

theorem beats_iff {u v : ℤ} : beats tie u v ↔ if tie then u ≤ v else u < v := by cases tie <;> simp [beats, le_iff_lt_or_eq]

/-- One for the tie rule that takes the right half, else zero. -/
def tieOne (tie : Bool) : ℤ := if tie then 1 else 0

theorem tieOne_range (tie : Bool) : 0 ≤ tieOne tie ∧ tieOne tie ≤ 1 := by cases tie <;> simp [tieOne]

theorem beats_lt {u v : ℤ} : beats tie u v ↔ u < v + tieOne tie := by cases tie <;> simp [beats, tieOne] <;> omega

/-- The least or the greatest place of the maximum on `s … t`. -/
def Best (tie : Bool) (s t : ℤ) (g : ℤ → ℤ) (w : ℤ) : Prop := (s ≤ w ∧ w ≤ t) ∧ ∀ u, s ≤ u → u ≤ t → (u < w → beats tie (g u) (g w)) ∧ (w < u → ¬ beats tie (g w) (g u))

theorem best_least : Best false s t g w ↔ IsLeast (Winners s t g) w := by
  constructor
  · rintro ⟨h, k⟩
    have top : ∀ u, s ≤ u → u ≤ t → g u ≤ g w := fun u h1 h2 => by
      have := k u h1 h2; simp only [beats_iff] at this
      rcases lt_trichotomy u w with c | rfl | c
      · have := this.1 c; simp at this; omega
      · exact le_rfl
      · have := this.2 c; simp at this; omega
    refine ⟨⟨h, top⟩, fun u hu => ?_⟩
    by_contra c
    have := (k u hu.1.1 hu.1.2).1 (not_le.1 c)
    have := hu.2 w h.1 h.2
    simp only [beats_iff] at *; simp at *; omega
  · rintro ⟨⟨h, k⟩, l⟩
    refine ⟨h, fun u h1 h2 => ⟨fun c => ?_, fun c => ?_⟩⟩
    · rw [beats_iff, if_neg Bool.false_ne_true]
      rcases (k u h1 h2).lt_or_eq with d | d
      · exact d
      · have := l (show u ∈ Winners s t g from ⟨⟨h1, h2⟩, fun z z1 z2 => d ▸ k z z1 z2⟩); omega
    · have := k u h1 h2; simp only [beats_iff]; simp; omega

theorem best_greatest : Best true s t g w ↔ IsGreatest (Winners s t g) w := by
  constructor
  · rintro ⟨h, k⟩
    have top : ∀ u, s ≤ u → u ≤ t → g u ≤ g w := fun u h1 h2 => by
      have := k u h1 h2; simp only [beats_iff] at this
      rcases lt_trichotomy u w with c | rfl | c
      · have := this.1 c; simp at this; omega
      · exact le_rfl
      · have := this.2 c; simp at this; omega
    refine ⟨⟨h, top⟩, fun u hu => ?_⟩
    by_contra c
    have := (k u hu.1.1 hu.1.2).2 (not_le.1 c)
    have := hu.2 w h.1 h.2
    simp only [beats_iff] at *; simp at *; omega
  · rintro ⟨⟨h, k⟩, l⟩
    refine ⟨h, fun u h1 h2 => ⟨fun c => ?_, fun c => ?_⟩⟩
    · have := k u h1 h2; simp only [beats_iff]; simp; omega
    · rw [beats_iff, if_pos rfl, not_le]
      rcases (k u h1 h2).lt_or_eq with d | d
      · exact d
      · have := l (show u ∈ Winners s t g from ⟨⟨h1, h2⟩, fun z z1 z2 => d ▸ k z z1 z2⟩); omega

theorem Best.top (h : Best tie s t g w) {u : ℤ} (h1 : s ≤ u) (h2 : u ≤ t) : g u ≤ g w := by
  cases tie
  · exact (best_least.1 h).1.2 u h1 h2
  · exact (best_greatest.1 h).1.2 u h1 h2

theorem Best.unique (h : Best tie s t g w) (h' : Best tie s t g w') : w = w' := by
  cases tie
  · exact (best_least.1 h).unique (best_least.1 h')
  · exact (best_greatest.1 h).unique (best_greatest.1 h')

/-- Only the differences of the scores count. -/
theorem Best.congr (h : Best tie s t g w) (e : ∀ u v, s ≤ u → u ≤ t → s ≤ v → v ≤ t → g u - g v = g' u - g' v) : Best tie s t g' w := by
  refine ⟨h.1, fun u h1 h2 => ?_⟩
  have := h.2 u h1 h2
  have := e u w h1 h2 h.1.1 h.1.2
  constructor
  · intro c; have := (h.2 u h1 h2).1 c; simp only [beats_lt] at *; have := tieOne_range tie; omega
  · intro c; have := (h.2 u h1 h2).2 c; simp only [beats_lt] at *; have := tieOne_range tie; omega

/-- **The winner of two neighbouring intervals.** -/
theorem best_join {l r : ℤ} (hl : Best tie s m g l) (hr : Best tie (m + 1) t g r) : (beats tie (g l) (g r) → Best tie s t g r) ∧ (¬ beats tie (g l) (g r) → Best tie s t g l) := by
  have a := hl.1; have b := hr.1
  constructor
  · intro h
    refine ⟨⟨by omega, b.2⟩, fun u h1 h2 => ⟨fun c => ?_, fun c => (hr.2 u (by omega) h2).2 c⟩⟩
    by_cases d : u ≤ m
    · have := hl.top h1 d; simp only [beats_lt] at *; have := tieOne_range tie; omega
    · exact (hr.2 u (by omega) h2).1 c
  · intro h
    refine ⟨⟨a.1, by omega⟩, fun u h1 h2 => ⟨fun c => (hl.2 u h1 (by omega)).1 c, fun c => ?_⟩⟩
    by_cases d : u ≤ m
    · exact (hl.2 u h1 d).2 c
    · have := hr.top (u := u) (by omega) h2; simp only [beats_lt] at *; have := tieOne_range tie; omega

/-! ### The decision of a node -/

/-- "The right half wins", for the scores `g`; the halves are `x … m` and `m + 1 … y`. -/
def Dec (tie : Bool) (g : ℤ → ℤ) (x m y : ℤ) : Prop := ∃ w, (m < w ∧ w ≤ y) ∧ ∀ u, x ≤ u → u ≤ m → beats tie (g u) (g w)

theorem dec_iff {l r : ℤ} (hl : Best tie x m g l) (hr : Best tie (m + 1) y g r) : Dec tie g x m y ↔ beats tie (g l) (g r) := by
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, h⟩
    have a := h l hl.1.1 hl.1.2
    have b := hr.top (u := w) (by omega) h2
    simp only [beats_lt] at *; have := tieOne_range tie; omega
  · intro h
    refine ⟨r, ⟨by have := hr.1; omega, hr.1.2⟩, fun u h1 h2 => ?_⟩
    have := hl.top h1 h2
    simp only [beats_lt] at *; have := tieOne_range tie; omega

theorem Dec.congr (h : Dec tie g x m y) (e : ∀ u v, x ≤ u → u ≤ m → m < v → v ≤ y → g u - g v = g' u - g' v) : Dec tie g' x m y := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w, hw, fun u h1 h2 => ?_⟩
  have := h u h1 h2
  have := e u w h1 h2 hw.1 hw.2
  simp only [beats_lt] at *; have := tieOne_range tie; omega

/-- The decision grows if all differences "right minus left" grow. -/
theorem Dec.grow (h : Dec tie g x m y) (e : ∀ u v, x ≤ u → u ≤ m → m < v → v ≤ y → g v - g u ≤ g' v - g' u) : Dec tie g' x m y := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w, hw, fun u h1 h2 => ?_⟩
  have := h u h1 h2
  have := e u w h1 h2 hw.1 hw.2
  simp only [beats_lt] at *; have := tieOne_range tie; omega

/-- The decision of the whole interval: a winner is in the right half. -/
theorem dec_best (h : Best tie x y g w) (h1 : x ≤ m) (h2 : m < y) : Dec tie g x m y ↔ m < w := by
  constructor
  · rintro ⟨v, hv, k⟩
    by_contra c
    have a := (h.2 v (by omega) hv.2).2 (by omega)
    exact a (k w h.1.1 (by omega))
  · intro c
    exact ⟨w, ⟨c, h.1.2⟩, fun u u1 u2 => (h.2 u u1 (by omega)).1 (by omega)⟩

/-- The scores of one question. -/
def sc (f A : Mat) (i p : ℤ) : ℤ → ℤ := fun x => f i x + A x p

variable {X : Slab} {f A f' A' f₀ A₀ : Mat} {C : Pick} {n κ : ℕ}

theorem isTh_iff {v i : ℤ} : IsTh X f A tie x y i v ↔ (X.p₀ ≤ v ∧ v ≤ X.p₁ + 1) ∧ ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (v ≤ p ↔ Dec tie (sc f A i p) x ((x + y) / 2) y) := Iff.rfl

theorem dec_pivot (hA : Rising X.right A) (hx : X.x₀ ≤ x) (hy : y ≤ X.x₁) {i p p' : ℤ} (hp : X.p₀ ≤ p) (h : p ≤ p') (hp' : p' ≤ X.p₁) (k : Dec tie (sc f A i p) x m y) : Dec tie (sc f A i p') x m y :=
  k.grow fun u v h1 h2 h3 h4 => by
    have := rising_full.1 hA u v p p' (hx.trans h1) (by omega) (h4.trans hy) hp h hp'
    simp only [sc]; omega

theorem dec_name (hf : Rising X.left f) (hx : X.x₀ ≤ x) (hy : y ≤ X.x₁) {i i' p : ℤ} (hi : X.i₀ ≤ i) (h : i ≤ i') (hi' : i' ≤ X.i₁) (k : Dec tie (sc f A i p) x m y) : Dec tie (sc f A i' p) x m y :=
  k.grow fun u v h1 h2 h3 h4 => by
    have := rising_full.1 hf i i' u v hi h hi' (hx.trans h1) (by omega) (h4.trans hy)
    simp only [sc]; omega

/-- `Pick.Good` in the words of `Best`. -/
theorem Pick.Good.best (h : C.Good X f A κ) {i p : ℤ} (a : X.Asks i p s t) (tie : Bool) : Best tie s t (sc f A i p) (if tie then (C i p s t).val.2 else (C i p s t).val.1) := by
  obtain ⟨h1, h2, -⟩ := h i p s t a
  cases tie
  · exact best_least.2 h1
  · exact best_greatest.2 h2

/-! ### The initial thresholds -/

theorem coldTh_spec (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) (tie : Bool) (hx : X.x₀ ≤ x) (hy : y ≤ X.x₁) (hxy : x < y) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) :
    IsTh X f₀ A₀ tie x y i (((coldTh C X tie x y).1 i).val) ∧ ((coldTh C X tie x y).1 i).cost ≤ lg n * (κ + 1) + 1 := by
  set q : ℤ → Steps Bool := fun p => do let r ← C i p x y; return decide ((x + y) / 2 < if tie then r.2 else r.1) with hq
  have e : (coldTh C X tie x y).1 i = DynLIS.CubeBlock.K3.first X.p₀ X.p₁ q := rfl
  have asks : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.Asks i p x y := fun p h1 h2 => ⟨hi, ⟨h1, h2⟩, hx, hxy.le, hy⟩
  have qv : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → ((q p).val = true ↔ Dec tie (sc f₀ A₀ i p) x ((x + y) / 2) y) := fun p h1 h2 => by
    rw [dec_best (hC.best (asks p h1 h2) tie) (by omega) (by omega)]
    simp only [hq, val_bind, val_pure, decide_eq_true_eq]
  have up : DynLIS.CubeBlock.K3.Up X.p₀ X.p₁ q := fun p p' h1 h2 h3 h4 => (qv p' (h1.trans h2) h3).2 (dec_pivot hA hx hy h1 h2 h3 ((qv p h1 (h2.trans h3)).1 h4))
  have hp := hX.pivots
  rw [e]
  refine ⟨⟨DynLIS.CubeBlock.K3.first_range q (by omega), fun p h1 h2 => ?_⟩, DynLIS.CubeBlock.K3.first_cost_le (by omega) fun p h1 h2 => ?_⟩
  · exact (DynLIS.CubeBlock.K3.first_iff up h1 h2).symm.trans (qv p h1 h2)
  · simp only [hq, cost_bind, cost_pure, add_zero]; exact (hC i p x y (asks p h1 h2)).2.2

/-- Thresholds see only differences. -/
theorem IsTh.congr {i v : ℤ} (h : IsTh X f A tie x y i v) (e : ∀ p u w, X.p₀ ≤ p → p ≤ X.p₁ → x ≤ u → u ≤ y → x ≤ w → w ≤ y → sc f A i p u - sc f A i p w = sc f' A' i p u - sc f' A' i p w) (hxy : x ≤ y) :
    IsTh X f' A' tie x y i v := by
  refine ⟨h.1, fun p h1 h2 => ((isTh_iff.1 h).2 p h1 h2).trans ⟨fun k => Dec.congr k fun u w a b c d => e p u w h1 h2 a (by omega) (by omega) d, fun k => Dec.congr k fun u w a b c d => (e p u w h1 h2 a (by omega) (by omega) d).symm⟩⟩

end RangeLIS.Curve
