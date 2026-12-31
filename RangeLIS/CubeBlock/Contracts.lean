module

public import RangeLIS.CubeOuter.Programs

/-!
# Inside a block of the `Õ(n^(1/3))` algorithm: vocabulary, and the mathematical statements between the parts

**This file is not a result**: it has no proofs. Each part proves some statements and takes the others as hypotheses. One that is false
or useless is reported, not changed.

**Setting.** Points have distinct positions `1 … X` and distinct keys `1 … Y`. A *cut* runs from `(X, 0)` to `(0, Y)` in unit steps,
first up or west. Its vertices are numbered by the diagonal `s = key − position`, from `−X` to `Y`, and all rows and columns below are
such numbers. Edge `e` of a cut joins the vertices `e` and `e + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

/-! ### Vocabulary -/

structure InGrid (X Y : ℤ) (Z : Grid) : Prop where
  sorted : Sorted Z
  keys : (Z.map Prod.snd).Nodup
  box : ∀ z ∈ Z, 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y

/-- `C s` is the position of the vertex on the diagonal `s`. -/
structure IsCut (X Y : ℤ) (C : ℤ → ℤ) : Prop where
  first : C (-X) = X
  last : C Y = 0
  step : ∀ s, -X ≤ s → s < Y → C (s + 1) = C s ∨ C (s + 1) = C s - 1

def vertex (C : ℤ → ℤ) (s : ℤ) : Point := (C s, C s + s)

/-- The number of a vertex or of an edge. -/
def IsV (X Y s : ℤ) : Prop := -X ≤ s ∧ s ≤ Y
def IsE (X Y e : ℤ) : Prop := -X ≤ e ∧ e < Y

def Under (X Y : ℤ) (P Q : ℤ → ℤ) : Prop := ∀ s, IsV X Y s → P s ≤ Q s

/-- `z` is on the far side of the cut. -/
def Past (C : ℤ → ℤ) (z : Point) : Prop := C (z.2 - z.1) < z.1

instance (C : ℤ → ℤ) (z : Point) : Decidable (Past C z) := inferInstanceAs (Decidable (_ < _))

/-- The points between two cuts. -/
def between (P Q : ℤ → ℤ) (Z : Grid) : Grid := Z.filter fun z => decide (Past P z ∧ ¬ Past Q z)

/-- The score, continued to pairs that are not comparable by minus the excess. No case distinction is needed after this. -/
def ext (Z : Grid) (u v : Point) : ℤ := if u ≤ v then score Z u v else - max 0 (u.1 - v.1) - max 0 (u.2 - v.2)

/-- The transfer matrix from `P` to `Q`. -/
def mat (P Q : ℤ → ℤ) (Z : Grid) (s t : ℤ) : ℤ := ext (between P Q Z) (vertex P s) (vertex Q t)

/-- The density of a matrix at the row edge `e` and the column edge `c`. -/
def raw (m : ℤ → ℤ → ℤ) (e c : ℤ) : ℤ := m (e + 1) (c + 1) + m e c - m e (c + 1) - m (e + 1) c

/-- What an edge crosses: a key (`true`) if it goes up, a position if it goes west. -/
def label (C : ℤ → ℤ) (e : ℤ) : Bool × ℤ := if C (e + 1) < C e then (false, C e) else (true, C e + e + 1)

def labels (Z : Grid) : Finset (Bool × ℤ) := (Z.map fun z => (false, z.1)).toFinset ∪ (Z.map fun z => (true, z.2)).toFinset

/-! ### Part 1: the grid -/

/-- Only the points between the cuts count. -/
def StripStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (s t : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → IsV X Y s → IsV X Y t →
  vertex P s ≤ vertex Q t → score Z (vertex P s) (vertex Q t) = score (between P Q Z) (vertex P s) (vertex Q t)

/-- Two strips one after the other: a (max,+) product over **all** vertices of the middle cut. -/
def SplitStmt : Prop := ∀ (X Y : ℤ) (P C Q : ℤ → ℤ) (Z : Grid) (s t : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y C → IsCut X Y Q →
  Under X Y P C → Under X Y C Q → IsV X Y s → IsV X Y t →
  (∀ w, IsV X Y w → mat P C Z s w + mat C Q Z w t ≤ mat P Q Z s t) ∧ ∃ w, IsV X Y w ∧ mat P C Z s w + mat C Q Z w t = mat P Q Z s t

/-- The density is a permutation matrix. -/
def UnitStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → Under X Y P Q →
  (∀ e c, IsE X Y e → IsE X Y c → raw (mat P Q Z) e c = 0 ∨ raw (mat P Q Z) e c = 1) ∧
  (∀ e, IsE X Y e → ∃! c, IsE X Y c ∧ raw (mat P Q Z) e c = 1) ∧ ∀ c, IsE X Y c → ∃! e, IsE X Y e ∧ raw (mat P Q Z) e c = 1

/-- Without points it joins equal labels, and with points it does so outside their labels. So a strip with `m` points is stored as `2m` cells. -/
def LabelStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (e c : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → Under X Y P Q → IsE X Y e →
  IsE X Y c → (label P e ∉ labels (between P Q Z) ∨ label Q c ∉ labels (between P Q Z)) →
  raw (mat P Q Z) e c = if label P e = label Q c then 1 else 0

/-- How an entry is read. -/
def ReadStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (s t : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → Under X Y P Q → IsV X Y s →
  IsV X Y t → mat P Q Z s t = mat P Q [] s t +
    ∑ e ∈ Finset.Ico (-X) s, ∑ c ∈ Finset.Ico (-X) t, (raw (mat P Q Z) e c - if label P e = label Q c then 1 else 0)

/-- Cells at row edges `≥ s` and column edges `< t` whose row label is in `L`. -/
def dom (X Y : ℤ) (L : Finset (Bool × ℤ)) (P Q : ℤ → ℤ) (Z : Grid) (s t : ℤ) : ℤ :=
  ∑ e ∈ (Finset.Ico s Y).filter (fun e => label P e ∈ L), ∑ c ∈ Finset.Ico (-X) t, raw (mat P Q Z) e c

/-- On the labels that matter two strips compose by `MinPlusAt` (`RangeLIS/StaticDefs.lean`), which the counted `ant` computes. -/
def ProductStmt : Prop := ∀ (X Y : ℤ) (L : Finset (Bool × ℤ)) (P C Q : ℤ → ℤ) (Z : Grid) (s t : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y C →
  IsCut X Y Q → Under X Y P C → Under X Y C Q → labels (between P Q Z) ⊆ L → IsV X Y s → IsV X Y t →
  (∀ w, IsV X Y w → dom X Y L P Q Z s t ≤ dom X Y L P C Z s w + dom X Y L C Q Z w t) ∧
    ∃ w, IsV X Y w ∧ dom X Y L P Q Z s t = dom X Y L P C Z s w + dom X Y L C Q Z w t

/-- Row edges and column edges at the box of the pairs that see `z`. -/
def RowAt (P : ℤ → ℤ) (z : Point) (e : ℤ) : Prop := Dom (vertex P e) z ∨ Dom (vertex P (e + 1)) z
def ColAt (Q : ℤ → ℤ) (z : Point) (c : ℤ) : Prop := z ≤ vertex Q c ∨ z ≤ vertex Q (c + 1)

/-- One new point: entries grow by 0 or 1 inside its box only; the cells at the box keep their rows and columns, and there are few. -/
def ToggleStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z Z' : Grid) (z : Point), InGrid X Y Z' → z ∈ Z' → Z = Z'.erase z → IsCut X Y P →
  IsCut X Y Q → Under X Y P Q → Past P z → ¬ Past Q z → let m := mat P Q Z; let m' := mat P Q Z'
  (∀ s t, IsV X Y s → IsV X Y t → (m' s t = m s t ∨ m' s t = m s t + 1) ∧ (m' s t ≠ m s t → Dom (vertex P s) z ∧ z ≤ vertex Q t)) ∧
  (∀ e, IsE X Y e → RowAt P z e →
    ((∃ c, IsE X Y c ∧ ColAt Q z c ∧ raw m e c = 1) ↔ ∃ c, IsE X Y c ∧ ColAt Q z c ∧ raw m' e c = 1)) ∧
  (∀ c, IsE X Y c → ColAt Q z c →
    ((∃ e, IsE X Y e ∧ RowAt P z e ∧ raw m e c = 1) ↔ ∃ e, IsE X Y e ∧ RowAt P z e ∧ raw m' e c = 1)) ∧
  ∀ E : Finset ℤ, (∀ e ∈ E, IsE X Y e ∧ RowAt P z e ∧ ∃ c, IsE X Y c ∧ ColAt Q z c ∧ raw m' e c = 1) →
    E.card ≤ 2 * lis ((between P Q Z').map Prod.snd) + 4

/-! ### Part 1, continued: cuts by rank -/

/-- The longest chain that ends in `z`. -/
def rank (Z : Grid) (z : Point) : ℕ := lis ((Z.filter fun p => decide (p.1 < z.1 ∧ p.2 < z.2)).map Prod.snd) + 1

/-- Every turn from west to up has a point of `Z` in its corner. -/
def Tight (X Y : ℤ) (C : ℤ → ℤ) (Z : Grid) : Prop :=
  ∀ s, -X < s → s < Y → C s < C (s - 1) → C (s + 1) = C s → (C s + 1, C s + s + 1) ∈ Z

/-- The highest cut with all points of `Z` past it. -/
def above (X Y : ℤ) (Z : Grid) (s : ℤ) : ℤ :=
  max (max 0 (-s)) (Z.foldr (fun z a => min a (max (z.1 - 1) (z.2 - 1 - s))) (min X (Y - s)))

/-- The cut below the points of rank `a + 1`. -/
def RankCutStmt : Prop := ∀ (X Y : ℤ) (Z : Grid) (a : ℕ), 0 ≤ X → 0 ≤ Y → InGrid X Y Z →
  let C := above X Y (Z.filter fun z => rank Z z = a + 1)
  IsCut X Y C ∧ Tight X Y C (Z.filter fun z => rank Z z = a + 1) ∧ ∀ z ∈ Z, Past C z ↔ a < rank Z z

/-- A strip of `T` ranks has no chain longer than `T`. -/
def HeightStmt : Prop := ∀ (X Y : ℤ) (Z : Grid) (a T : ℕ), InGrid X Y Z →
  lis ((Z.filter fun z => decide (a < rank Z z ∧ rank Z z ≤ a + T)).map Prod.snd) ≤ T

/-- On a stretch `a … b` of `P` without labels of the points at the build (`Z₀`) or now (`Z`), the best vertex is the last one before the cut first goes west. -/
def CornerStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z₀ Z : Grid) (p : Point) (a b w t : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → Under X Y P Q →
  Tight X Y P Z₀ → IsV X Y a → IsV X Y b → IsV X Y t → (∀ e, a ≤ e → e < b → label P e ∉ labels Z₀ ∧ label P e ∉ labels (between P Q Z)) →
  (∀ w, a ≤ w → w ≤ b → p ≤ vertex P w ∧ vertex P w ≤ vertex Q t) → a ≤ w → w ≤ b → P w = P a → (w = b ∨ P (w + 1) < P w) →
  ∀ w', a ≤ w' → w' ≤ b → score Z p (vertex P w') + mat P Q Z w' t ≤ score Z p (vertex P w) + mat P Q Z w t

/-! ### Part 4: when the later half wins -/

/-- It stays so for later sources and later columns: thresholds exist, and they do not grow with the source. -/
def LaterStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (p p' : Point) (w w' t t' : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → Under X Y P Q →
  NW p p' → w ≤ w' → t ≤ t' → IsV X Y w → IsV X Y w' → IsV X Y t → IsV X Y t' → p' ≤ vertex P w → p ≤ vertex P w' →
  p ≤ vertex P w → p' ≤ vertex P w' → vertex P w ≤ vertex Q t' → vertex P w' ≤ vertex Q t → vertex P w ≤ vertex Q t → vertex P w' ≤ vertex Q t' →
  score Z p (vertex P w) + mat P Q Z w t ≤ score Z p (vertex P w') + mat P Q Z w' t →
  score Z p' (vertex P w) + mat P Q Z w t' ≤ score Z p' (vertex P w') + mat P Q Z w' t'

/-- It can begin only right after a cell of the half-open set of row edges `a … b − 1` in between. -/
def EventStmt : Prop := ∀ (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (a b t w w' : ℤ), InGrid X Y Z → IsCut X Y P → IsCut X Y Q → Under X Y P Q →
  IsV X Y a → IsV X Y b → IsE X Y t → (∀ e, a ≤ e → e < b → raw (mat P Q Z) e t = 0) → a ≤ w → w ≤ w' → w' ≤ b →
  mat P Q Z w' (t + 1) - mat P Q Z w (t + 1) = mat P Q Z w' t - mat P Q Z w t

/-! ### Part 5: one node of the strip tree, on one side of the key of the new point -/

/-- `x` is the greatest `C s k + U k t` with `K ≤ k` and `ok k t`. -/
def IsMaxAt (C U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (K top s t x : ℤ) : Prop :=
  (∃ k, K ≤ k ∧ k ≤ top ∧ ok k t ∧ C s k + U k t = x) ∧ ∀ k, K ≤ k → k ≤ top → ok k t → C s k + U k t ≤ x

/-- What is stored for the rows `a … b` and columns `c … d`: the steps `r₀ < r₁ < …` of the last row above `K`, for each the first row `lam i`
that has it, and the first column `D i` (`d + 1` if none) where `r i` beats all earlier ones. -/
structure Side (C U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (K top a b c d : ℤ) (q : ℕ) (r lam D : ℕ → ℤ) : Prop where
  mono : ∀ i j, i < j → j < q → r i < r j
  steps : ∀ k, (∃ i < q, r i = k) ↔ K < k ∧ k ≤ top ∧ C b (k - 1) < C b k
  rows : ∀ i < q, a ≤ lam i ∧ lam i ≤ b ∧ ∀ s, a ≤ s → s ≤ b → (C s (r i - 1) < C s (r i) ↔ lam i ≤ s)
  cols : ∀ i < q, c ≤ D i ∧ D i ≤ d + 1 ∧ ∀ t, c ≤ t → t ≤ d →
    (D i ≤ t ↔ ok (r i) t ∧ U K t + ((Finset.range i).filter fun j => D j ≤ t).card < i + 1 + U (r i) t)

/-- Theorem Z for these data. The side below `K` is the same statement with both axes reversed. -/
def SideStmt : Prop := ∀ (C U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (K top a b c d : ℤ) (q : ℕ) (r lam D : ℕ → ℤ), a ≤ b → K ≤ top →
  (∀ s k, a ≤ s → s ≤ b → K ≤ k → k < top → C s k ≤ C s (k + 1) ∧ C s (k + 1) ≤ C s k + 1) →
  (∀ s s' k, a ≤ s → s ≤ s' → s' ≤ b → K ≤ k → k < top → C s (k + 1) - C s k ≤ C s' (k + 1) - C s' k) →
  (∀ k t, K ≤ k → k < top → c ≤ t → t ≤ d → ok (k + 1) t → ok k t ∧ U (k + 1) t ≤ U k t) →
  (∀ k k' t t', K ≤ k → k ≤ k' → k' ≤ top → c ≤ t → t ≤ t' → t' ≤ d → ok k' t → ok k' t' ∧ U k' t - U k t ≤ U k' t' - U k t') →
  (∀ t, c ≤ t → t ≤ d → ok K t) → Side C U ok K top a b c d q r lam D → ∀ s t, a ≤ s → s ≤ b → c ≤ t → t ≤ d →
  IsMaxAt C U ok K top s t (C s K + U K t + (Finset.range (q + 1)).sup' Finset.nonempty_range_add_one fun j =>
    ∑ i ∈ Finset.range j, ((if D i ≤ t then 1 else 0) - if s < lam i then 1 else 0))

/-! ### Part 8: values with ties become distinct even integers -/

/-- `W = 2M + 1` keys for each value: its points (later positions first), then its pivots, then the threshold itself. -/
def slot (M U v s : ℤ) : ℤ := 2 * ((v + U) * (2 * M + 1) + s) + 2
def codePoint (M U l : ℤ) (z : Point) : Point := (2 * (z.1 - l), slot M U z.2 (M - (z.1 - l)))
def codePivot (M U l : ℤ) (p : Point) : Point := (2 * (p.1 - l), slot M U p.2 (2 * M - (p.1 - l)))
def codeValue (M U i : ℤ) : ℤ := slot M U i (2 * M)

end DynLIS.CubeBlock
