module

public import RangeLIS.CubeOuter.Spec

/-!
# Outer half of the `Õ(n^(1/3))` algorithm: what the counted programs must satisfy

One record of operations and one contract for each part. A program takes the records of the parts it uses as arguments, so that
its contract is proved from theirs. **This file is not a result**: it has no proofs, and a contract says nothing by itself, since the
count of a `Run` can be written by hand. It means something only for programs written in the cost model
(`COST_MODEL.md`), where every step is paid by `tick`.

`inv` in a contract is the invariant of the stored state; the part that proves the contract chooses it. States are values: after an
event both the old and the new state can be read. `age` counts events since the build; everything is promised up to `T` events.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

/-- `d` reads the function `D` in at most `κ` steps. -/
def Reads (D : ℤ → ℤ) (d : ℤ → Run ℤ) (κ : ℕ) : Prop := ∀ i, (d i).val = D i ∧ (d i).cost ≤ κ

/-! ### Part 1: row trees -/

abbrev Entry := ℤ → ℤ → Run (Option ℤ)

/-- Columns are given as a few sorted arrays: the values at the build, and the values since. -/
structure TreeOps (τ : Type) where
  build : Entry → List (Array ℤ) → List ℤ → Run τ
  ask : Entry → Bool → τ → ℤ → Run (Option (ℤ × ℤ))
  repair : Entry → List (Array ℤ) → List ℤ → τ → Run τ

def ReadsM (m : ℤ → ℤ → Option ℤ) (e : Entry) (rows : List ℤ) (cols : Set ℤ) (κ : ℕ) : Prop :=
  ∀ v ∈ rows, ∀ j ∈ cols, (e v j).val = m v j ∧ (e v j).cost ≤ κ

def colsOf (cs : List (Array ℤ)) : Set ℤ := {c | ∃ a ∈ cs, c ∈ a.toList}

/-- `inv m rows t`: all switches of `t` are right for `m` (at every integer column). `N` bounds the numbers of rows and columns. First clause: a
tree stays right when all rows change by the same amount in every column (`Layer*.lean`). -/
def TreeGood {τ : Type} (O : TreeOps τ) (inv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (P : Price) : Prop :=
  (∀ m₀ m rows t, inv m₀ rows t → Marked m₀ m rows [] → inv m rows t) ∧
  ∀ (N κ : ℕ) (m : ℤ → ℤ → Option ℤ) (rows : List ℤ), rows.length ≤ N →
    (∀ cs e, Staircase m rows (colsOf cs) → ReadsM m e rows (colsOf cs) κ → cs.length ≤ 2 →
      (∀ a ∈ cs, a.toList.Pairwise (· < ·) ∧ a.size ≤ N) →
      (inv m rows (O.build e cs rows).val ∧ (O.build e cs rows).cost ≤ P.unit N κ * (rows.length + 1)) ∧
      ∀ m₀ t marks, inv m₀ rows t → Marked m₀ m rows marks → marks.Pairwise (· ≤ ·) →
        inv m rows (O.repair e cs marks t).val ∧ (O.repair e cs marks t).cost ≤ P.unit N κ * (marks.length + 1)) ∧
    ∀ e t j tie, inv m rows t → ReadsM m e rows {j} κ →
      Extreme m rows tie j (O.ask e tie t j).val ∧ (O.ask e tie t j).cost ≤ P.unit N κ

/-! ### Part 2: windows and layers -/

structure WinData where
  win : Win
  /-- the points of the window, by position -/
  pts : List Point
  /-- the distinct values of the window, sorted -/
  vals : List ℤ
  /-- for each repetition the pivots, sorted by `(value, −position)` -/
  layers : List (List Point)

/-- `cut T M c ω S`: the windows of the strip with the points `S`, given by position. -/
abbrev Cutter (M R : ℕ) := ℕ → ℕ → Tape (Shared.Scale M) R → List Point → Run (List WinData)

def CutterGood {M R : ℕ} (cut : Cutter M R) (P : Price) : Prop :=
  ∀ (T c : ℕ) (ω : Tape (Shared.Scale M) R) (S : List Point) (l r : ℤ), 1 ≤ T → T ≤ M → Sorted S → (∀ z ∈ S, l < z.1 ∧ z.1 ≤ r) →
    S.length ≤ M → let out := cut T c ω S
    (out.val.map WinData.win).Nodup ∧ (out.val.map WinData.win).toFinset = winsOf T M S l r ∧ (∀ d ∈ out.val,
      d.pts = d.win.pts S l r ∧ d.vals.Pairwise (· < ·) ∧ (∀ v, v ∈ d.vals ↔ v ∈ d.pts.map Prod.snd) ∧ d.layers.length = R ∧
      ∀ (q : Fin R) (ps : List Point), d.layers[q.val]? = some ps → ps.Nodup ∧ (∀ p, p ∈ ps ↔ p ∈ d.win.pivots S l r T c ω q) ∧
        ps.Pairwise (fun p p' => p.2 < p'.2 ∨ (p.2 = p'.2 ∧ p'.1 < p.1))) ∧
    out.cost ≤ P.unit M 0 * (R + 1) * (M + 1)

/-! ### The operations of the inside of a block

Their contracts are `CubeBlock.LegsGoodS` and `CubeBlock.ShortGoodS` in `CubeBlock/Programs.lean`; there is no other version. -/

structure LegOps (σ : Type) where
  build : Win → List Point → List Point → Run σ
  readF : σ → ℕ → ℤ → Run ℤ
  readB : σ → ℕ → ℤ → Run ℤ
  /-- a point appears (`true`) or disappears: the state before it, the state after it, and for each pivot the thresholds and the
  columns at which its halves differ -/
  event : σ → Point → Bool → Run (σ × σ × List (Option Band × Option Jump))

/-- `s` holds the leg profiles of the pivots `ps` for the points `X`. -/
def LegReads {σ : Type} (O : LegOps σ) (P : Price) (n : ℕ) (l r : ℤ) (s : σ) (w : Win) (X : Grid) (ps : List Point) : Prop :=
  ∀ (t : ℕ) (p : Point), ps[t]? = some p →
    (∀ i ≤ p.2, w.Covers i p.2 → (O.readF s t i).val = score X (l, i) p ∧ (O.readF s t i).cost ≤ P.unit n 0) ∧
    ∀ j ≥ p.2, w.Covers p.2 j → (O.readB s t j).val = score X p (r, j) ∧ (O.readB s t j).cost ≤ P.unit n 0

structure ShortOps (σ : Type) where
  build : Win → List Point → Run σ
  read : σ → ℤ → ℤ → Run ℤ
  event : σ → Point → Bool → Run (σ × σ × List Band)

end DynLIS.CubeOuter
