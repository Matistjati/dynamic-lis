module

public import RangeLIS.CubeBlock.LegsDefs

/-!
# All legs on one side of a layer: the programs, build, read and toggle

* `isNewS`: whether the point is new; the contract does not say it. A store holds the present points.
* `toggleS`: `stripsS` changes the strip of the point and passes the later ones; the spans at the last cut, the line `position = X`, are logged.
* `buildS`: the rank of a point is read from a snapshot with the single source `(0, 0)`. The points go to an array of pieces, `T` ranks each;
  each piece is read twice, for its strip and for the cut below it (`layerS`: the points of its first rank). The argument `v`, the eye of the
  cut `V`, is not used.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K8

open RangeLIS Steps K3

variable {γ τ σ δ : Type} (A : Parts γ τ σ δ) (E : Env γ)

/-! ### The three operations -/

/-- Is the point not present? -/
def isNewS (live : δ) (z : Point) : Steps Bool := do
  tick
  let a ← A.dom.sum live (z.1 + 1) (z.2 + 1)
  let b ← A.dom.sum live z.1 (z.2 + 1)
  let c ← A.dom.sum live (z.1 + 1) z.2
  let d ← A.dom.sum live z.1 z.2
  return decide (a - b - c + d = 0)

/-- From diagonals to keys on the line `position = X`. -/
def toKeys (X : ℤ) : Span → Span
  | none => none
  | some I => some (I.1 + X, I.2 + X)

/-- The strip of the point and all later ones. -/
def stripsS (up : Bool) (z : Point) (L : Leg γ τ σ δ) : Steps (τ × List (Stage τ σ δ) × List Span) := do
  tick
  let x ← cutS L.env.X L.env.Y L.hi (z.2 - z.1)
  if x < z.1 then
    let r ← enterS A L.env up z L.rest
    return (L.strip, r)
  else
    let e ← headS A L.env up z L.strip
    let r ← carryS A L.env up L.rest e.2
    return (e.1, r)

def toggleS (L : Leg γ τ σ δ) (z : Point) : Steps (Leg γ τ σ δ × List Span) := do
  tick
  let up ← isNewS A L.live z
  let v : ℤ := if up then 1 else -1
  let live ← A.dom.add L.live z.1 z.2 v
  let r ← stripsS A up z L
  let log ← eachS (fun d i a b => boxS A d i a b v) L.log 0 r.2.2
  let out ← mapL (toKeys L.env.X) r.2.2
  return ({ L with live := live, strip := r.1, rest := r.2.1, log := log }, out)

def readS (L : Leg γ τ σ δ) (i : ℕ) (j : ℤ) : Steps ℤ := do
  tick
  let b ← A.snap.read L.env.snap i (L.env.X, j)
  let l ← A.dom.sum L.log i (j - L.env.X)
  return b + l

/-! ### The build -/

/-- The corners between the sources, last first; `y` is the key of the source before. -/
def cornersS : List Point → ℤ → List Point → Steps (List Point)
  | [], y, acc => do
    tick
    return (1, y + 1) :: acc
  | p :: ps, y, acc => do
    tick
    cornersS ps p.2 ((p.1 + 1, y + 1) :: acc)

/-- A point with its rank minus one. -/
abbrev Ranked := ℕ × Point

def topS : List Ranked → Steps ℕ
  | [] => do
    tick
    return 0
  | r :: l => do
    tick
    let m ← topS l
    return max r.1 m

/-- Each point goes to its piece. -/
def fillS (T : ℕ) : List Ranked → Array (List Ranked) → Steps (Array (List Ranked))
  | [], B => do
    tick
    return B
  | r :: l, B => do
    tick
    let B ← fillS T l B
    writeA B (r.1 / T) (r :: B.getD (r.1 / T) [])

def liveS : List Point → δ → Steps δ
  | [], d => do
    tick
    return d
  | z :: l, d => do
    tick
    let d ← A.dom.add d z.1 z.2 1
    liveS l d

/-- The cut below piece `a`: the points of its first rank. -/
def layerS (T : ℕ) (B : Array (List Ranked)) (a : ℕ) : Steps Cut := do
  let l ← filterL (fun r => decide (r.1 = a * T)) (B.getD a [])
  let l ← mapL Prod.snd l
  toArrayL l

/-- `c` stages, from piece `a` on; `lo` is the cut below it. -/
def stagesS (T : ℕ) (B : Array (List Ranked)) : ℕ → ℕ → Cut → Steps (List (Stage τ σ δ))
  | 0, _, _ => do
    tick
    return []
  | c + 1, a, lo => do
    tick
    let hi ← layerS T B (a + 1)
    let Z ← mapL Prod.snd (B.getD a [])
    let t ← A.strip.build E.n E.X E.Y (cutS E.X E.Y lo) (cutS E.X E.Y hi) Z
    let log ← A.dom.empty (E.n + 1)
    let s ← A.sel.build E.n E.X E.Y (eyes A E lo hi t.1 log) E.src t.2
    let r ← stagesS T B c (a + 1) hi
    return ⟨lo, hi, t.1, s, log⟩ :: r

def piecesS (n T : ℕ) (Z : List Point) : Steps (ℕ × Array (List Ranked)) := do
  let one ← A.snap.build n [(0, 0)] Z
  let l ← traverseL (fun z => do
    let r ← A.snap.read one 0 (z.1 - 1, z.2 - 1)
    return (r.toNat, z)) Z
  let h ← topS l
  let B ← replicateL (h / T + 1) []
  let B ← toArrayL B
  let B ← fillS T l B
  return (h / T, B)

def buildS (n T : ℕ) (X Y : ℤ) (_ : ℤ → Steps ℤ) (src Z : List Point) : Steps (Leg γ τ σ δ) := do
  tick
  let c ← cornersS src 0 []
  let lo ← toArrayL c
  let B ← piecesS A n T Z
  let snap ← A.snap.build n src Z
  let live ← A.dom.empty (n + 1)
  let live ← liveS A Z live
  let E : Env γ := ⟨n, X, Y, src, snap⟩
  let hi ← layerS T B.2 1
  let Z ← mapL Prod.snd (B.2.getD 0 [])
  let t ← A.strip.build n X Y (cutS X Y lo) (cutS X Y hi) Z
  let rest ← stagesS A E T B.2 B.1 1 hi
  let log ← A.dom.empty (n + 1)
  return ⟨E, live, hi, t.1, rest, log⟩

end K8

/-- The program of part 7. -/
def legsOps {γ τ σ δ : Type} (D : DomOps δ) (N : SnapOps γ) (S : SelOps σ) (T : StripOps τ) (W : WaveOps) :
    SideOps (K8.Leg γ τ σ δ) :=
  let A : K8.Parts γ τ σ δ := ⟨D, N, S, T, W⟩
  ⟨K8.buildS A, K8.readS A, K8.toggleS A⟩

end DynLIS.CubeBlock
