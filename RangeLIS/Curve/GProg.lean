import RangeLIS.Curve.GSplit
import RangeLIS.Curve.GDefs
import RangeLIS.Curve.HTree
import RangeLIS.Curve.RLayerDefs

/-!
# One group: the reads of H (definitions only)

**Paper:** `thm:ordered-maxima`.

Source: H3, steps 1–3, and P2, the paragraph on an ordinary term.

| text | here |
|---|---|
| "On clipping a correction list, read its initial scalar and just the internal jumps, up to logarithmic search cost" | `cutT` |
| H3, 1 and 2: "Start with one scalar and implement the internal jumps of the supplied weight correction on `S_i` by signed unit suffix additions" | `privateT` |
| "Thus `C̄_i - R_i` is obtained in runs" | `oneT` |
| H3, 3: "Apply the ordered-box form of R3 on all `S_i × F` of this layer at this depth … the old optimizer just obtained for `C̄_i`, and the difference `A - A⁰`" | `runsAtT`, `manyRunsT` |
| "Obtain the last-leg differences by H1 on the ordered segments `F × {j_i}`" | `linesT` in `runsAtT` |
| "Batch probes of accepted offers after the trials" | `sitesAtT` |
| P2: "Build a private R2 tree on each such site interval with `M_v` … Compare all parts, keeping the least tie" | `lowAtT`, `otherT` |

**Differences against the text.**  (1) An ordinary term is asked by R3 on ordered boxes with one column each (`manyPointsT`), not by bisecting the site interval with the screen of `M_t - M_v`: the same tests and the same count, and the program is proved.  (2) The scalar of a correction list is never put into an optimizer; it is added to the answers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.Curve.High (Ask Reads LayerBox)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeBlock.K3 (last)

variable {σ τ α : Type}

/-! ### Lists -/

/-- The members with their numbers from `n` on, and the next number. -/
def numT : ℕ → List α → Steps (List (ℕ × α) × ℕ)
  | n, [] => do tick; return ([], n)
  | n, x :: L => do
    tick
    let r ← numT (n + 1) L
    return ((n, x) :: r.1, r.2)

/-- The sum of two functions, given by pieces on the same interval. -/
def plusT : List Piece → List Piece → Steps (List Piece)
  | p :: P, q :: Q => do
    tick
    if p.2.1 < q.2.1 then do
      let r ← plusT P ((p.2.1 + 1, q.2.1, q.2.2) :: Q)
      return (p.1, p.2.1, p.2.2 + q.2.2) :: r
    else if q.2.1 < p.2.1 then do
      let r ← plusT ((q.2.1 + 1, p.2.1, p.2.2) :: P) Q
      return (p.1, q.2.1, p.2.2 + q.2.2) :: r
    else do
      let r ← plusT P Q
      return (p.1, p.2.1, p.2.2 + q.2.2) :: r
  | _, _ => do tick; return []
termination_by P Q => P.length + Q.length

/-- Member by member the sum of three functions, "coalesced". -/
def sumT : List (List Piece) → List (List Piece) → List (List Piece) → Steps (List (List Piece))
  | P :: L, Q :: M, R :: N => do
    tick
    let a ← plusT P Q
    let b ← plusT a R
    let c ← mergeT b
    let r ← sumT L M N
    return c :: r
  | _, _, _ => do tick; return []

/-! ### Corrections -/

/-- `m` pieces from number `a` on, cut to `s … t`. -/
def partT (K : Array Piece) (s t : ℤ) : ℕ → ℕ → Steps (List Piece)
  | 0, _ => do tick; return []
  | m + 1, a => do
    tick
    let p := K.getD a (0, 0, 0)
    let r ← partT K s t m (a + 1)
    return (max p.1 s, min p.2.1 t, p.2.2) :: r

/-- **The runs on `s … t`**, found by bisection. -/
def cutT (K : Array Piece) (s t : ℤ) : Steps (List Piece) := do
  let a ← last 0 ((K.size : ℤ) - 1) fun k => return decide ((K.getD k.toNat (0, 0, 0)).1 ≤ s)
  let b ← last 0 ((K.size : ℤ) - 1) fun k => return decide ((K.getD k.toNat (0, 0, 0)).1 ≤ t)
  partT K s t (b + 1 - a).toNat a.toNat

/-- **The private optimizer of one name**: a box with the changed weights, less the scalar; the scalar; the pieces of the correction; the first version, with the old weights. -/
structure Own (τ : Type) where
  job : Job τ
  h : ℤ
  R : List Piece
  w : τ

/-- The name `n` on the sites `s … t` and the columns `q … q'`; `id`: a number for the job. -/
def privateT (U : Side τ) (id : ℕ) (n : ℤ) (K : Array Piece) (s t q q' : ℤ) : Steps (Own τ) := do
  let R ← cutT K s t
  let w ← U.start n s t q q'
  let v ← jumpsT (U.line n s t q q') t false w (headV R) R
  return ⟨⟨id, U.line n s t q q', v, s, t, q, q'⟩, headV R, R, w⟩

/-- The runs of `C̄_i - R_i` on the pivots of the box. -/
def oneT (d : ℕ) (X : Own τ) : Steps (List Piece) := do
  let W₀ ← Stripe.zeroT X.job.r₀ X.job.r₁
  let P ← mapL (fun x : Piece => (x.1, x.2.1, x.2.2 - X.h)) X.R
  let W ← W₀.addAllT 1 P
  let g ← runsT X.job.O (zeroScreen.plusRows W) ⟨X.job.r₀, X.job.r₁, X.job.c₀, X.job.c₁, d⟩ X.w
  mapL (fun x : Piece => (x.1, x.2.1, x.2.2 + X.h)) g

/-! ### One call -/

/-- A visited layer: the number of its cell in the order of the visits, the first and the last request (and one) with an exit in `Z`, the cell, the layer. -/
structure Seen (σ τ : Type) where
  cell : ℕ
  a : ℤ
  e : ℤ
  box : Box
  lay : LayerS σ τ

/-- What one call keeps in arrays: the requests, their corrections "after coalescing", the visited layers, the visited ordinary terms, and for each request the ordinary terms with its exit; `g`: a number of halvings for the visited terms. -/
structure Call (σ τ : Type) where
  d : ℕ
  g : ℕ
  J : Array Probe
  K : Array (Array Piece)
  A : Array (Seen σ τ)
  O : Array (LowS τ)
  S : Array (List (ℕ × LowS τ))

namespace Call

variable (C : Call σ τ)

def req (i : ℤ) : Probe := C.J.getD i.toNat ⟨0, 0, 0, 0, []⟩

def corr (i : ℤ) : Array Piece := C.K.getD i.toNat #[]

/-- What H sees of a layer. -/
def box (c : ℕ) : LayerBox :=
  match C.A[c]? with
  | some Y => ⟨Y.box.r₁, Y.box.r₂, Y.box.c₁, Y.box.c₂, Y.lay.p₀, Y.lay.p₁, Y.a, Y.e⟩
  | none => ⟨0, 0, 0, 0, 0, -1, 0, 0⟩

/-- A read of the first leg. -/
def firstT (c : ℕ) (i s t p : ℤ) : Steps (ℤ × ℤ × ℤ) :=
  match C.A[c]? with
  | some Y => do tick; Y.lay.first.ask (C.req i).i p s t
  | none => do tick; return (0, 0, 0)

/-- **All boxes of one layer**: the runs of `C*_i - R_i + E_i`. -/
def runsAtT (c : ℕ) (qs : List (Ask ℕ)) : Steps (List (List Piece)) :=
  match C.A[c]? with
  | none => do tick; return []
  | some Y => do
    let N ← numT 0 qs
    let X ← traverseL (fun q : ℕ × Ask ℕ => privateT Y.lay.first q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s0 q.2.s1 q.2.lo q.2.hi) N.1
    let G ← traverseL (oneT C.d) X
    let js ← mapL Own.job X
    let B ← manyRunsT Y.lay.first.change C.d js
    let ls ← mapL (fun q : Ask ℕ => (⟨q.lo, q.hi, (C.req q.i).j⟩ : Line)) qs
    let E ← linesT Y.lay.last C.d ls
    sumT B G E

/-- **The least sites at given pivots** of one layer. -/
def sitesAtT (c : ℕ) (qs : List (Ask ℕ)) : Steps (List ℤ) :=
  match C.A[c]? with
  | none => do tick; return []
  | some Y => do
    let N ← numT 0 qs
    let X ← traverseL (fun q : ℕ × Ask ℕ => do
      let x ← privateT Y.lay.first q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s0 q.2.s1 q.2.lo q.2.lo
      return (x.job, [q.2.lo])) N.1
    let A ← manyPointsT Y.lay.first.change C.d false X
    mapL (fun a : List (ℤ × ℤ) => (a.headD (0, 0)).2) A

/-- A question to an ordinary term: its number, the name, the sites and the exit. -/
structure Part where
  v : ℕ
  i : ℤ
  s : ℤ
  t : ℤ
  j : ℤ

/-- The questions of one request. -/
def partsT (q : ℤ × ℤ × ℤ) : Steps (List Part) := do
  let R ← mapL (fun x : ℕ × LowS τ => (⟨x.1, q.1, max q.2.1 x.2.box.r₁, min (min q.2.2 x.2.box.r₂) (C.req q.1).j, (C.req q.1).j⟩ : Part)) (C.S.getD q.1.toNat [])
  filterL (fun x : Part => decide (x.s ≤ x.t)) R

/-- **All questions to one ordinary term**: the score and the least site. -/
def lowAtT (v : ℕ) (ps : List Part) : Steps (List (ℤ × ℤ)) :=
  match C.O[v]? with
  | none => do tick; return []
  | some Z => do
    let N ← numT 0 ps
    let X ← traverseL (fun q : ℕ × Part => do
      let x ← privateT Z.side q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s q.2.t q.2.j q.2.j
      return ((x.job, [q.2.j]), x.h)) N.1
    let js ← mapL Prod.fst X
    let A ← manyPointsT Z.side.change C.d false js
    let z ← High.zipL X A
    mapL (fun x : ((Job τ × List ℤ) × ℤ) × List (ℤ × ℤ) => ((x.2.headD (0, 0)).1 + x.1.2, (x.2.headD (0, 0)).2)) z

/-- The greatest score, with its least site. -/
def bestT : List (ℤ × ℤ) → Steps (Option (ℤ × ℤ))
  | [] => do tick; return none
  | a :: L => do
    tick
    let r ← bestT L
    return some (r.elim a fun b => if a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2) then b else a)

/-- **All ordinary candidates of one depth.** -/
def otherT (qs : List (ℤ × ℤ × ℤ)) : Steps (List (Option (ℤ × ℤ))) := do
  let L ← traverseL C.partsT qs
  let A ← High.ask (byT Part.v C.lowAtT C.g 0 (C.O.size - 1)) L
  traverseL bestT A

/-- **The reads of H.** -/
def reads [Inhabited σ] : Reads ℕ σ where
  old c := match C.A[c]? with
    | some Y => Y.lay.old
    | none => ⟨fun _ _ => return (0, 0, 0), fun s _ _ _ => return s⟩
  start c i := match C.A[c]? with
    | some Y => do tick; Y.lay.live (C.req i).i
    | none => return default
  W c i p := do let r ← C.firstT c i (C.box c).x0 (C.box c).x1 p; return r.1
  site c i p := do let r ← C.firstT c i (C.box c).x0 (C.box c).x1 p; return r.2.1
  R c i s0 s1 p := do let r ← C.firstT c i s0 s1 p; return r.1
  runs := byT Ask.c C.runsAtT C.g 0 (C.A.size - 1)
  sites := byT Ask.c C.sitesAtT C.g 0 (C.A.size - 1)
  other := C.otherT

end Call

end RangeLIS.Curve.One
