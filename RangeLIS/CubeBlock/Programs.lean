module

public import RangeLIS.CubeBlock.Contracts

/-!
# Inside a block of the `Õ(n^(1/3))` algorithm: what the counted programs must satisfy

One record of operations and one contract for each part; a program takes the records of the parts it uses as arguments. **This file is
not a result**, and a contract says nothing by itself, since the count of a `Run` can be written by hand: it means something only for
programs in the cost model (`COST_MODEL.md`). `inv` is chosen by the part that proves the contract. States are values: after an
operation the old state can still be read.

**`n` bounds sizes and also all coordinates**: searches run over integers, so costs are polylogarithmic in the size of the values.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

def Fit (n : ℕ) (x : ℤ) : Prop := -n ≤ x ∧ x ≤ n

/-! ### Part 2: stores -/

/-- Weighted cells in the plane; `sum s t` adds the cells with `e < s` and `c < t`. -/
structure DomOps (δ : Type) where
  empty : ℕ → Run δ
  add : δ → ℤ → ℤ → ℤ → Run δ
  sum : δ → ℤ → ℤ → Run ℤ

def DomGood {δ : Type} (O : DomOps δ) (inv : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (P : Price) : Prop := ∀ n : ℕ,
  (inv n (O.empty n).val (fun _ _ => 0) ∧ (O.empty n).cost ≤ P.unit n 0) ∧ ∀ d F, inv n d F →
    (∀ e c v, Fit n e → Fit n c → inv n (O.add d e c v).val (fun s t => F s t + if e < s ∧ c < t then v else 0) ∧
      (O.add d e c v).cost ≤ P.unit n 0) ∧
    ∀ s t, Fit n s → Fit n t → (O.sum d s t).val = F s t ∧ (O.sum d s t).cost ≤ P.unit n 0

/-- A function on integers; `set lo hi v` gives it the value `v` on `lo … hi`. -/
structure MapOps (μ : Type) where
  const : ℕ → ℤ → Run μ
  set : μ → ℤ → ℤ → ℤ → Run μ
  get : μ → ℤ → Run ℤ

def MapGood {μ : Type} (O : MapOps μ) (inv : ℕ → μ → (ℤ → ℤ) → Prop) (P : Price) : Prop := ∀ n : ℕ,
  (∀ v, inv n (O.const n v).val (fun _ => v) ∧ (O.const n v).cost ≤ P.unit n 0) ∧ ∀ m F, inv n m F →
    (∀ lo hi v, Fit n lo → Fit n hi → inv n (O.set m lo hi v).val (fun i => if lo ≤ i ∧ i ≤ hi then v else F i) ∧
      (O.set m lo hi v).cost ≤ P.unit n 0) ∧
    ∀ i, Fit n i → (O.get m i).val = F i ∧ (O.get m i).cost ≤ P.unit n 0

/-! ### Part 3: static scores from the sources to every vertex -/

def Antichain (src : List Point) : Prop := src.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2

structure SnapOps (σ : Type) where
  build : ℕ → List Point → List Point → Run σ
  read : σ → ℕ → Point → Run ℤ

/-- `src = []` is allowed. No point has a coordinate of a source. -/
def SnapGood {σ : Type} (O : SnapOps σ) (P : Price) : Prop := ∀ (n : ℕ) (src : List Point) (Z : Grid), Sorted Z → (Z.map Prod.snd).Nodup →
  Antichain src → (∀ z ∈ Z ++ src, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n) → (∀ z ∈ Z, ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) →
  (O.build n src Z).cost ≤ P.unit n 0 * (Z.length + src.length + 1) ∧
  ∀ (i : ℕ) (p v : Point), src[i]? = some p → p ≤ v → v.1 ≤ n → v.2 ≤ n →
    (O.read (O.build n src Z).val i v).val = score Z p v ∧ (O.read (O.build n src Z).val i v).cost ≤ P.unit n 0

/-! ### Part 4: the shared selector of one strip -/

/-- A strip from `P` to `Q` with the points `Z` between them (`Z₀` at the build), and the scores `f i w` from source `i` to vertex `w` of `P`. -/
structure Shelf where
  X : ℤ
  Y : ℤ
  P : ℤ → ℤ
  Q : ℤ → ℤ
  Z₀ : Grid
  Z : Grid
  src : List Point
  f : ℕ → ℤ → ℤ

/-- The scores of source `i` are those of a grid `W`. -/
def Shelf.From (S : Shelf) (i : ℕ) (W : Grid) : Prop :=
  InGrid S.X S.Y W ∧ between S.P S.Q W = S.Z ∧ ∀ p, S.src[i]? = some p → ∀ w, IsV S.X S.Y w → p ≤ vertex S.P w → S.f i w = score W p (vertex S.P w)

structure Shelf.Good (S : Shelf) (n : ℕ) : Prop where
  size : S.X + S.Y ≤ n ∧ S.src.length ≤ n
  cutP : IsCut S.X S.Y S.P
  cutQ : IsCut S.X S.Y S.Q
  under : Under S.X S.Y S.P S.Q
  tight : Tight S.X S.Y S.P S.Z₀
  old : InGrid S.X S.Y S.Z₀ ∧ between S.P S.Q S.Z₀ = S.Z₀
  anti : Antichain S.src
  src : ∀ p ∈ S.src, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∃ s, IsV S.X S.Y s ∧ p ≤ vertex S.P s
  each : ∀ i < S.src.length, ∃ W, S.From i W

/-- All sources see the same grid. In the middle of a wave this fails; `source` and `probe` do not need it. -/
def Shelf.Coherent (S : Shelf) : Prop := ∃ W, ∀ i < S.src.length, S.From i W

/-- How a program reads the strip and the scores. -/
structure Eyes where
  P : ℤ → Run ℤ
  Q : ℤ → Run ℤ
  f : ℕ → ℤ → Run ℤ
  A : ℤ → ℤ → Run ℤ

def Shelf.See (S : Shelf) (o : Eyes) (κ : ℕ) : Prop := Reads S.P o.P κ ∧ Reads S.Q o.Q κ ∧
  (∀ i p w, S.src[i]? = some p → IsV S.X S.Y w → p ≤ vertex S.P w → (o.f i w).val = S.f i w ∧ (o.f i w).cost ≤ κ) ∧
  ∀ w t, IsV S.X S.Y w → IsV S.X S.Y t → (o.A w t).val = mat S.P S.Q S.Z w t ∧ (o.A w t).cost ≤ κ

/-- The rows `a … b` between source `i` and column `t`. -/
def Shelf.Row (S : Shelf) (i : ℕ) (t a b w : ℤ) : Prop :=
  IsV S.X S.Y w ∧ a ≤ w ∧ w ≤ b ∧ ∃ p, S.src[i]? = some p ∧ p ≤ vertex S.P w ∧ vertex S.P w ≤ vertex S.Q t

def Shelf.Best (S : Shelf) (i : ℕ) (t a b : ℤ) : Option ℤ → Prop
  | none => ∀ w, ¬ S.Row i t a b w
  | some x => (∃ w, S.Row i t a b w ∧ S.f i w + mat S.P S.Q S.Z w t = x) ∧ ∀ w, S.Row i t a b w → S.f i w + mat S.P S.Q S.Z w t ≤ x

abbrev Cells := List (ℤ × ℤ)

/-- The cells of a strip that have a label of one of its points. -/
def IsCells (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (cs : Cells) : Prop :=
  cs.Nodup ∧ ∀ e c, (e, c) ∈ cs ↔ IsE X Y e ∧ IsE X Y c ∧ label P e ∈ labels Z ∧ raw (mat P Q Z) e c = 1

/-- The cells at the box of `z`. -/
def IsBox (X Y : ℤ) (P Q : ℤ → ℤ) (Z : Grid) (z : Point) (cs : Cells) : Prop :=
  cs.Nodup ∧ ∀ e c, (e, c) ∈ cs ↔ IsE X Y e ∧ IsE X Y c ∧ RowAt P z e ∧ ColAt Q z c ∧ raw (mat P Q Z) e c = 1

/-- The rows whose cell moved from column `c` to `c'`. -/
def IsMoves (X Y : ℤ) (P Q : ℤ → ℤ) (Z Z' : Grid) (mv : List (ℤ × ℤ × ℤ)) : Prop := mv.Nodup ∧ ∀ e c c', (e, c, c') ∈ mv ↔
  IsE X Y e ∧ IsE X Y c ∧ IsE X Y c' ∧ c ≠ c' ∧ raw (mat P Q Z) e c = 1 ∧ raw (mat P Q Z') e c' = 1

/-- `Z'` has one point more or less than `Z`. -/
def Flip (Z Z' : Grid) (z : Point) : Prop := (z ∉ Z ∧ z ∈ Z' ∧ Z = Z'.erase z) ∨ (z ∈ Z ∧ Z' = Z.erase z)

structure SelOps (σ : Type) where
  build : ℕ → ℤ → ℤ → Eyes → List Point → Cells → Run σ
  probe : Eyes → σ → ℕ → ℤ → ℤ → ℤ → Run (Option ℤ)
  source : Eyes → σ → ℕ → ℤ → ℤ → Run σ
  strip : Eyes → σ → Point → List (ℤ × ℤ × ℤ) → Cells → Run σ

/-- The eyes see the state after the operation. (`build` also pays for reading the list of the sources, `Sel*.lean`.) -/
def SelGood {σ : Type} (O : SelOps σ) (inv : σ → Shelf → Prop) (P : Price) : Prop := ∀ (n κ : ℕ) (S : Shelf) (o : Eyes), S.Good n → S.See o κ →
  (∀ cs, S.Coherent → S.Z = S.Z₀ → IsCells S.X S.Y S.P S.Q S.Z cs → inv (O.build n S.X S.Y o S.src cs).val S ∧
    (O.build n S.X S.Y o S.src cs).cost ≤ P.unit n κ * (cs.length + S.src.length + 1)) ∧
  (∀ s i t a b, inv s S → i < S.src.length → IsV S.X S.Y t →
    S.Best i t a b (O.probe o s i t a b).val ∧ (O.probe o s i t a b).cost ≤ P.unit n κ) ∧
  (∀ s (S' : Shelf) i a b δ, inv s S' → S'.Good n → i < S.src.length → IsV S.X S.Y a → IsV S.X S.Y b → a ≤ b →
    S = { S' with f := fun j w => S'.f j w + if j = i ∧ a ≤ w ∧ w ≤ b then δ else 0 } →
    inv (O.source o s i a b).val S ∧ (O.source o s i a b).cost ≤ P.unit n κ) ∧
  ∀ s (S' : Shelf) z mv box, inv s S' → S'.Good n → S'.Coherent → S.Coherent → S = { S' with Z := S.Z } → Flip S'.Z S.Z z →
    IsMoves S.X S.Y S.P S.Q S'.Z S.Z mv → IsBox S.X S.Y S.P S.Q S.Z z box →
    inv (O.strip o s z mv box).val S ∧ (O.strip o s z mv box).cost ≤ P.unit n κ * (mv.length + box.length + S.src.length + 1)

/-! ### Part 5: the transfer of one strip -/

structure StripOps (τ : Type) where
  build : ℕ → ℤ → ℤ → (ℤ → Run ℤ) → (ℤ → Run ℤ) → List Point → Run (τ × Cells)
  read : τ → ℤ → ℤ → Run ℤ
  /-- also returns the moved cells and the new cells at the box of the point -/
  toggle : τ → Point → Run (τ × List (ℤ × ℤ × ℤ) × Cells)

/-- `P` and `Q` are fixed, and the state may keep their eyes; `n` bounds the grid. -/
def StripGood {τ : Type} (O : StripOps τ) (inv : ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → (ℤ → ℤ) → τ → Grid → Prop) (R : Price) : Prop :=
  ∀ (n κ : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ), 0 ≤ X → 0 ≤ Y → X + Y ≤ n → IsCut X Y P → IsCut X Y Q → Under X Y P Q →
  (∀ p q Z, Reads P p κ → Reads Q q κ → InGrid X Y Z → between P Q Z = Z → let out := O.build n X Y p q Z
    inv n κ X Y P Q out.val.1 Z ∧ IsCells X Y P Q Z out.val.2 ∧ out.cost ≤ R.unit n κ * (Z.length + 1)) ∧
  ∀ s Z, inv n κ X Y P Q s Z → (∀ i t, IsV X Y i → IsV X Y t → (O.read s i t).val = mat P Q Z i t ∧ (O.read s i t).cost ≤ R.unit n κ) ∧
    ∀ Z' z, Flip Z Z' z → InGrid X Y (if z ∈ Z then Z else Z') → Past P z → ¬ Past Q z → let out := O.toggle s z
      inv n κ X Y P Q out.val.1 Z' ∧ IsMoves X Y P Q Z Z' out.val.2.1 ∧ IsBox X Y P Q Z' z out.val.2.2 ∧
      out.cost ≤ R.unit n κ * (lis (Z.map Prod.snd) + 2)

/-! ### Part 6: one change passes one strip -/

abbrev Span := Option (ℤ × ℤ)

/-- Source `p` gains exactly at the vertices of `C` in `o` when `lo` grows to `hi`. -/
def Gains (X Y : ℤ) (C : ℤ → ℤ) (lo hi : Grid) (p : Point) (o : Span) : Prop :=
  ∀ t, IsV X Y t → p ≤ vertex C t → score hi p (vertex C t) = score lo p (vertex C t) + if ∃ I ∈ o, I.1 ≤ t ∧ t ≤ I.2 then 1 else 0

structure WaveOps where
  /-- a change on `a … b` of `P`: the probe of one source, the source, the cut `Q` -/
  pass : ℕ → ℤ → ℤ → (ℤ → ℤ → ℤ → Run (Option ℤ)) → Point → (ℤ → Run ℤ) → ℤ → ℤ → Run Span
  /-- a new point in the strip: the probes, the sources, the cut `Q`, the moves of the cells from `lo` to `hi` -/
  edit : ℕ → ℤ → ℤ → (ℕ → ℤ → ℤ → ℤ → Run (Option ℤ)) → List Point → (ℤ → Run ℤ) → List (ℤ × ℤ × ℤ) → Run (List Span)

/-- Always in the state `hi`, the one with the point. -/
def WaveGood (O : WaveOps) (R : Price) : Prop := ∀ (n κ : ℕ) (S : Shelf) (pr : ℕ → ℤ → ℤ → ℤ → Run (Option ℤ)) (q : ℤ → Run ℤ) (lo hi : Grid) (z : Point),
  S.Good n → Reads S.Q q κ → z ∈ hi → lo = hi.erase z →
  (∀ i p a b, S.src[i]? = some p → S.From i hi → a ≤ b → IsV S.X S.Y a → IsV S.X S.Y b → ¬ Past S.P z → Gains S.X S.Y S.P lo hi p (some (a, b)) →
    (∀ t a b, IsV S.X S.Y t → S.Best i t a b (pr i t a b).val ∧ (pr i t a b).cost ≤ κ) → let out := O.pass n S.X S.Y (pr i) p q a b
    Gains S.X S.Y S.Q lo hi p out.val ∧ out.cost ≤ R.unit n κ) ∧
  ∀ mv, (∀ i < S.src.length, S.From i hi) → Past S.P z → ¬ Past S.Q z → IsMoves S.X S.Y S.P S.Q (between S.P S.Q lo) S.Z mv →
    (∀ i t a b, i < S.src.length → IsV S.X S.Y t → S.Best i t a b (pr i t a b).val ∧ (pr i t a b).cost ≤ κ) →
    let out := O.edit n S.X S.Y pr S.src q mv
    out.val.length = S.src.length ∧ (∀ (i : ℕ) p (o : Span), S.src[i]? = some p → out.val[i]? = some o → Gains S.X S.Y S.Q lo hi p o) ∧
      out.cost ≤ R.unit n κ * (mv.length + S.src.length + 1)

/-! ### Part 7: all legs on one side of a layer -/

structure SideOps (σ : Type) where
  build : ℕ → ℕ → ℤ → ℤ → (ℤ → Run ℤ) → List Point → List Point → Run σ
  /-- source, key of the target on the line `position = X` -/
  read : σ → ℕ → ℤ → Run ℤ
  toggle : σ → Point → Run (σ × List Span)

/-- `src` lie on the cut `V` and all points are past it. `H` bounds the height at the build. Spans are intervals of keys, not clipped to
`0 … Y`. `v` may cost anything: `build` need not read it, it can make a cut through `src` itself (`Legs*.lean`). -/
def SideGood {σ : Type} (O : SideOps σ) (inv : ℕ → ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → List Point → σ → Grid → ℕ → Prop) (R : Price) : Prop :=
  ∀ (n T H : ℕ) (X Y : ℤ) (V : ℤ → ℤ) (src : List Point), 1 ≤ T → 0 ≤ X → 0 ≤ Y → X + Y ≤ n → IsCut X Y V → Antichain src → src.length ≤ n →
    (∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y) →
  (∀ v Z κ, Reads V v κ → InGrid X Y Z → (∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) → lis (Z.map Prod.snd) ≤ H →
    let out := O.build n T X Y v src Z
    inv n T H X Y V src out.val Z 0 ∧ out.cost ≤ R.unit n 0 * (Z.length + (src.length + 1) * (1 + H / T))) ∧
  ∀ s Z age, inv n T H X Y V src s Z age →
    (∀ i p j, src[i]? = some p → p.2 ≤ j → j ≤ Y → (O.read s i j).val = score Z p (X, j) ∧ (O.read s i j).cost ≤ R.unit n 0) ∧
    ∀ Z' z, age < T → Flip Z Z' z → InGrid X Y (if z ∈ Z then Z else Z') → Past V z → let out := O.toggle s z
      inv n T H X Y V src out.val.1 Z' (age + 1) ∧ out.val.2.length = src.length ∧
      (∀ (i : ℕ) p (o : Span), src[i]? = some p → out.val.2[i]? = some o → ∀ j, p.2 ≤ j → j ≤ Y →
        score (if z ∈ Z then Z else Z') p (X, j) = score (if z ∈ Z then Z' else Z) p (X, j) + if ∃ I ∈ o, I.1 ≤ j ∧ j ≤ I.2 then 1 else 0) ∧
      out.cost ≤ R.unit n 0 * (T + (src.length + 1) * (1 + H / T))

/-! ### Part 8: the interface to the outer half (`CubeOuter/Programs.lean`), amended

`LegsGood` and `ShortGood` promise costs that do not depend on the values, and `LegsGood` has no bound on the height of the window. Neither can be
met by this design. The amended contracts have the hypotheses `Small` and `Low`; the outer half has both facts at hand. -/

/-- Values of the points of the strip, and its width, are at most `n`. -/
def Small (n : ℕ) (l r : ℤ) (Y : Grid) : Prop := l ≤ r ∧ r - l ≤ n ∧ ∀ z ∈ Y, l < z.1 → z.1 ≤ r → Fit n z.2

/-- No chain of the window is longer than 800 times its scale. -/
def Low (T : ℕ) (w : Win) (Y : Grid) (l r : ℤ) : Prop := lis ((w.pts Y l r).map Prod.snd) ≤ 800 * (T * 2 ^ w.k)

def LegsGoodS {σ : Type} (O : LegOps σ) (inv : σ → Win → Grid → List Point → ℕ → Prop) (P : Price) (T n : ℕ) (l r : ℤ) : Prop := 1 ≤ T →
  (∀ s w X ps age, inv s w X ps age → LegReads O P n l r s w X ps) ∧
  (∀ (w : Win) (Y : Grid) (ps : List Point), Sorted Y → Small n l r Y → Low T w Y l r → Stairs ps → (∀ p ∈ ps, p ∈ w.pts Y l r) →
    (w.pts Y l r).length ≤ n → let out := O.build w (w.pts Y l r) ps
    inv out.val w Y ps 0 ∧ out.cost ≤ P.unit n 0 * ((w.pts Y l r).length + (ps.length + 1) * (1 + 2 ^ w.k))) ∧
  ∀ s w X ps age (X' : Grid) (z : Point) (add : Bool), inv s w X ps age → age < T → w.Holds z.2 → Fit n z.2 →
    (if add then Grew X X' z l r else Grew X' X z l r) → let out := O.event s z add
    let lo := if add then X else X'; let hi := if add then X' else X
    inv out.val.1 w X ps age ∧ inv out.val.2.1 w X' ps (age + 1) ∧ out.val.2.2.length = ps.length ∧
    (∀ (t : ℕ) (p : Point) o, ps[t]? = some p → out.val.2.2[t]? = some o →
      (∀ i ≤ p.2, w.Covers i p.2 → (score hi (l, i) p ≠ score lo (l, i) p ↔ ∃ b ∈ o.1, b.Row i)) ∧
      ∀ j ≥ p.2, w.Covers p.2 j → score hi p (r, j) = score lo p (r, j) + bump o.2 j) ∧
    out.cost ≤ P.unit n 0 * (T + (ps.length + 1) * (1 + 2 ^ w.k))

def ShortGoodS {σ : Type} (O : ShortOps σ) (inv : σ → Win → Grid → ℕ → Prop) (P : Price) (T n : ℕ) (l r : ℤ) : Prop := 1 ≤ T →
  (∀ s w X age, inv s w X age → ∀ i j, i ≤ j → w.Covers i j →
    (O.read s i j).val = score X (l, i) (r, j) ∧ (O.read s i j).cost ≤ P.unit n 0) ∧
  (∀ (w : Win) (Y : Grid), Sorted Y → Small n l r Y → w.k = 0 → (w.pts Y l r).length ≤ n → Low T w Y l r →
    inv (O.build w (w.pts Y l r)).val w Y 0 ∧ (O.build w (w.pts Y l r)).cost ≤ P.unit n 0 * ((w.pts Y l r).length + T)) ∧
  ∀ s w X age (X' : Grid) (z : Point) (add : Bool), inv s w X age → age < T → w.Holds z.2 → Fit n z.2 →
    (if add then Grew X X' z l r else Grew X' X z l r) → let out := O.event s z add
    inv out.val.1 w X age ∧ inv out.val.2.1 w X' (age + 1) ∧
    IsBands w (if add then X else X') (if add then X' else X) l r out.val.2.2 ∧
    out.val.2.2.length ≤ P.unit n 0 * T ∧ out.cost ≤ P.unit n 0 * T

end DynLIS.CubeBlock
