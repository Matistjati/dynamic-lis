module

public import RangeLIS.CubeOuter.Spec

/-!
# Outer half of the `Õ(n^(1/3))` algorithm: the mathematical statements between the parts

Each part proves some of these and takes the others as hypotheses. **This file is not a result**: it has no proofs. What the
counted programs must satisfy is in `CubeOuter/Programs.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

/-! ### The profiles between the blocks -/

/-- What enters a block is a profile. -/
def FrontStmt : Prop := ∀ (a : Arr) (x : ℤ), IsProfile (front a x)

/-- A block turns the profile at its start into the profile at its end. -/
def ComposeStmt : Prop := ∀ (a : Arr) (l r j : ℤ), l ≤ r → IsBest none (front a l) (points a) l (r, j) (front a r j)

/-! ### One column -/

/-- There is always an answer (so no statement below about `Ends` is empty). -/
def EndsStmt : Prop := ∀ (a : Option ℤ) (V : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (l : ℤ) (q : Point), IsProfile D → Sorted X →
  (∀ x ∈ a, x ≤ q.2) → ∃ f, Ends a V D X l q f

/-- Only thresholds just below a row value of the strip matter, besides the target's own value. -/
def RowsStmt : Prop := ∀ (V : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (l i v : ℤ) (q : Point), IsProfile D → HasRows V X l q.1 →
  i < v → v ≤ q.2 → (∀ v' ∈ V, i < v' → v ≤ v') → entry D X l i q ≤ entry D X l (v - 1) q

/-- As the target moves to the northwest (`(r, j)` for growing `j`, or the next pivot), both extreme winners grow, seen from a
row value or from a value where the profile steps. This justifies every binary search. -/
def SweepStmt : Prop := ∀ (a : Option ℤ) (V : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (l u : ℤ) (q q' : Point) (f f' : Found),
  IsProfile D → Sorted X → HasRows V X l q.1 → NW q q' → Ends a V D X l q f → Ends a V D X l q' f' →
  f.hi ≤ f'.hi ∧ (u ∈ V ∨ D u = D (u - 1) + 1 → u ≤ f.lo → u ≤ f'.lo)

/-! ### A change of the profile that enters -/

/-- The value at a target drops when the profile is lowered on an interval if and only if, in the higher state, both extreme
winners lie in the interval. -/
def ExternalStmt : Prop := ∀ (a : Option ℤ) (V : Finset ℤ) (D D' : ℤ → ℤ) (I : Jump) (X : Grid) (l g : ℤ) (q : Point) (f : Found),
  IsProfile D → IsProfile D' → Raised D D' (some I) → Sorted X → HasRows V X l q.1 → Ends a V D' X l q f → IsBest a D X l q g →
  (g = f.value ∨ g = f.value - 1) ∧ (g = f.value - 1 ↔ I.At f.lo ∧ I.At f.hi)

/-- A window that contains neither end of the interval (as a value of its half-open range) sees one constant. -/
def SkipStmt : Prop := ∀ (w : Win) (I : Jump) (i i' : ℤ), ¬ w.Holds I.first → (∀ b ∈ I.stop, ¬ w.Holds b) →
  i ≤ i' → w.Covers i i' → bump (some I) i = bump (some I) i'

/-! ### What leaves a block -/

/-- A profile that leaves changes only at keys. -/
def KeyStmt : Prop := ∀ (S : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (l r j j' g g' : ℤ), IsProfile D → Sorted X → Keys S D D X X l r →
  j ≤ j' → (∀ s ∈ S, ¬ (j < s ∧ s ≤ j')) → IsBest none D X l (r, j) g → IsBest none D X l (r, j') g' → g = g'

/-- Below all keys nothing has changed. -/
def FloorStmt : Prop := ∀ (S : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (l r j g : ℤ), IsProfile D → Keys S D D X X l r →
  (∀ s ∈ S, j < s) → IsBest none D X l (r, j) g → g = 0

/-- After a local event the columns that changed are an interval. -/
def ConvexStmt : Prop := ∀ (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r : ℤ) (g g' : ℤ → ℤ), IsProfile D → Grew lo hi z l r →
  (∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D hi l (r, j) (g' j)) →
  (∀ j, g' j = g j ∨ g' j = g j + 1) ∧ ∀ j j' j'', j ≤ j' → j' ≤ j'' → g j < g' j → g j'' < g' j'' → g j' < g' j'

/-! ### A local event: finding one column that changed -/

/-- Where the value grew, every winner after the change was a winner before, and lies below the new value; and the least winner
before the change is seen below it, if the new value has a row. -/
def InsideStmt : Prop := ∀ (V : Finset ℤ) (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r j : ℤ) (f f' : Found),
  IsProfile D → Grew lo hi z l r → HasRows V hi l r → Ends none V D lo l (r, j) f → Ends none V D hi l (r, j) f' →
  f.value < f'.value → z.2 ≤ j ∧ f.lo < z.2 ∧ f'.hi < z.2 ∧ Winner none D lo l (r, j) f'.lo

/-- A column that changed and whose winners before the change are all in a short window lies in a band and passes its test, and the
first column of the band that passes the test has changed. -/
def BandStmt : Prop := ∀ (V S : Finset ℤ) (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r j : ℤ) (w : Win) (bs : List Band)
    (f f' : ℤ → Found),
  IsProfile D → Grew lo hi z l r → HasRows V hi l r → IsBands w lo hi l r bs → (∀ a ∈ w.a, a ∈ V) →
  (∀ j, Ends none V D lo l (r, j) (f j) ∧ Ends none V D hi l (r, j) (f' j)) →
  j ∈ S → (f j).value < (f' j).value → w.Covers (f j).lo j →
  ∃ b ∈ bs, let ok := fun s => b.Col s ∧ ∀ c ∈ b.r0, c ≤ (f' s).lo
    ok j ∧ ∀ s ∈ S, ok s → (∀ s' ∈ S, ok s' → s ≤ s') → (f s).value < (f' s).value

/-- One pivot `p` that is on a best chain before the change at the keys `s` and `e`. If some key between them changed, then `s` did,
or `e`, or the first key at which the chain from `p` grew. -/
def WalkStmt : Prop := ∀ (S : Finset ℤ) (D : ℤ → ℤ) (lo hi : Grid) (z p : Point) (l r W s e j : ℤ) (o : Option Jump) (g g' : ℤ → ℤ),
  IsProfile D → Grew lo hi z l r → (∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D hi l (r, j) (g' j)) →
  l ≤ p.1 → p.1 ≤ r → p.2 ≤ s → IsBest none D lo l p W → W + score lo p (r, s) = g s → W + score lo p (r, e) = g e →
  (∀ j, s ≤ j → j ≤ e → score hi p (r, j) = score lo p (r, j) + bump o j) →
  s ∈ S → e ∈ S → j ∈ S → s ≤ j → j ≤ e → g j < g' j →
  g s < g' s ∨ g e < g' e ∨ ∃ t ∈ S, s ≤ t ∧ t ≤ e ∧ (∃ I ∈ o, I.At t) ∧
    (∀ t' ∈ S, s ≤ t' → (∃ I ∈ o, I.At t') → t ≤ t') ∧ g t < g' t

/-- The columns at which one pivot is on a best chain are an interval, so each pivot is met once in a walk. -/
def OnceStmt : Prop := ∀ (D : ℤ → ℤ) (X : Grid) (p : Point) (l r W : ℤ) (g : ℤ → ℤ), IsProfile D → Sorted X → l ≤ p.1 → p.1 ≤ r →
  (∀ j, IsBest none D X l (r, j) (g j)) → IsBest none D X l p W → ∀ j j' j'', p.2 ≤ j → j ≤ j' → j' ≤ j'' →
  W + score X p (r, j) = g j → W + score X p (r, j'') = g j'' → W + score X p (r, j') = g j'

/-- A chain through a pivot never beats the best one, also when its first half is only searched in a window. -/
def ThroughStmt : Prop := ∀ (a : Option ℤ) (D : ℤ → ℤ) (X : Grid) (p : Point) (l r j W g : ℤ), IsProfile D → Sorted X → l ≤ p.1 →
  p.1 ≤ r → p.2 ≤ j → IsBest a D X l p W → IsBest none D X l (r, j) g → W + score X p (r, j) ≤ g

/-! ### Row trees: the three matrices, and what the marks are -/

def ShortStairStmt : Prop := ∀ (V : Finset ℤ) (rows : List ℤ) (D : ℤ → ℤ) (X : Grid) (l r : ℤ) (w : Win), Sorted X →
  IsProfile D → (∀ v ∈ rows, v ∈ V ∧ w.Holds v) → rows.Pairwise (· < ·) → HasRows V X l r →
  Staircase (shortM D X l r w) rows {v | v ∈ V ∧ w.Holds v}

def FirstStairStmt : Prop := ∀ (rows : List ℤ) (D : ℤ → ℤ) (X : Grid) (l : ℤ) (ps : List Point), Sorted X →
  Stairs ps → rows.Pairwise (· < ·) → (∀ p ∈ ps, l ≤ p.1) → Staircase (firstM D X l ps) rows {t | 0 ≤ t ∧ t < ps.length}

def SecondStairStmt : Prop := ∀ (V : Finset ℤ) (W : ℕ → ℤ) (X : Grid) (l r : ℤ) (w : Win) (ps : List Point), Sorted X → Stairs ps →
  (∀ p ∈ ps, p.2 ∈ V ∧ w.Holds p.2 ∧ l ≤ p.1 ∧ p.1 ≤ r) → HasRows V X l r →
  Staircase (secondM W X r w ps) ((List.range ps.length).map fun t => (t : ℤ)) {v | v ∈ V ∧ w.Holds v}

/-- Two marks where a list of numbers was raised on an interval. -/
def WeightMarksStmt : Prop := ∀ (W W' : ℕ → ℤ) (X : Grid) (r : ℤ) (w : Win) (ps : List Point) (t0 t1 : ℕ),
  (∀ t, W' t = W t + if t0 ≤ t ∧ t < t1 then 1 else 0) →
  Marked (secondM W X r w ps) (secondM W' X r w ps) ((List.range ps.length).map fun t => (t : ℤ)) [(t0 : ℤ), (t1 : ℤ)]

/-- The marks of a band, or of the thresholds `r0 … r1` at which the first half of a pivot grew. -/
def Band.marks (b : Band) : List ℤ := (b.r1 + 2) :: (b.r0.toList.map (· + 1))

/-! ### Windows -/

/-- The proved coverage theorem, for windows with infinite ends. -/
def CoverStmt : Prop := ∀ (T M R c : ℕ) (X Y : Grid) (l r : ℤ) (ω : Tape (Shared.Scale M) R), 0 < T → l ≤ r → Sorted Y →
  Fixed.Complete T c X Y l r ω → Covered T M c X Y l r ω

/-- The windows depend on the points of the strip only. -/
def StripStmt : Prop := ∀ (T M : ℕ) (Y : Grid) (l r : ℤ), Sorted Y → 0 < T →
  winsOf T M (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) l r = winsOf T M Y l r

/-- At most two windows of a scale contain a value, at most three meet a column. -/
def HitStmt : Prop := ∀ (T M k : ℕ) (Y : Grid) (l r y : ℤ), Sorted Y → 0 < T →
  ((winsOf T M Y l r).filter fun w => w.k = k ∧ w.Holds y).card ≤ 2 ∧
  ((winsOf T M Y l r).filter fun w => w.k = k ∧ w.Covers y y).card ≤ 3

/-- All windows of a scale together have at most twice the points of the strip. -/
def LoadStmt : Prop := ∀ (T M k : ℕ) (Y : Grid) (l r : ℤ), Sorted Y → 0 < T → l ≤ r →
  (((winsOf T M Y l r).filter fun w => w.k = k).sum fun w => (w.pts Y l r).length) ≤ 2 * (r - l).toNat

/-- The ends of a window are values of the strip; its height is at most two chunks; its pivots, sorted by `(value, −position)`, are in the order of the trees. -/
def PivotStmt : Prop := ∀ (T M c x : ℕ) (Y : Grid) (l r : ℤ), Sorted Y → 0 < T → ∀ w ∈ winsOf T M Y l r,
  (∀ a, w.a = some a ∨ w.b = some a → ∃ z ∈ Y, l < z.1 ∧ z.1 ≤ r ∧ z.2 = a) ∧ (w.a = none ∨ w.b = none ∨ w.a ≠ w.b) ∧
  lis ((w.pts Y l r).map Prod.snd) ≤ 800 * (T * 2 ^ w.k) ∧
  (w.layer Y l r T c x).card * (T * 2 ^ w.k) ≤ c * (w.pts Y l r).length ∧
  ∀ ps : List Point, ps.Nodup → (∀ p, p ∈ ps ↔ p ∈ w.layer Y l r T c x) →
    ps.Pairwise (fun p q => p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1)) → Stairs ps

end DynLIS.CubeOuter
