import RangeLIS.Curve.BTriDefs
import RangeLIS.Curve.TOffer
import RangeLIS.Curve.SRawWords
import RangeLIS.BelowHalf.PieceAOwn

/-!
# B4: the words of the statements

**Paper:** `lem:small`, `lem:small-lists`.

* `Site.Good`: the numbers of a small triangle; `Site.unit`: one price `≲ 1`, with the powers of `M` and of the number of draws.
* `Story`: the points and the events of the triangle at the dates `s₀ … now`.  A date is any common count of time (in the induction: the events of the whole file); `act s` is what happens between the dates `s` and `s + 1`, `none` if it is not an event of this triangle.
* `evT t act`: the events on the span of the term `t`.
* `triAt`: the program, run along the dates.
* `Dense`: **the only place of the sample**: at every date of the life every pair of a high term has a contact in all but the part `1/η` of its layers, the empty layers included.  From B3 (`Sample.cell_dense`, `cell_good`) and the lifetime `Q_s = ⌊S/M⌋`.
* `Quick`: the build of the imported short transfer costs `≲ 1 + m` (the library's contract has `≲ m + S`); proved for the programs of paper 2 (`short_parts`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term Part layersS partS band IsPart perNode)
open RangeLIS.BelowHalf.Piece (Turns Keep Imported winOf)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type}

structure Site.Good (q : Site) : Prop where
  bins : 2 ≤ q.M ∧ 2 * q.M ≤ q.S ∧ q.S ≤ q.n
  slab : q.a ≤ q.b ∧ q.b - q.a ≤ q.n
  labels : 0 ≤ q.d ∧ q.d ≤ q.e ∧ q.e ≤ q.n
  /-- the slope of the legs is more than all ranges of the labels together; `n` may be larger, since there are more slots than labels -/
  slope : 4 * q.e + 4 ≤ q.L
  words : 0 < q.ws.length ∧ q.ws.length ≤ q.n
  sample : 100 ≤ q.η
  logs : q.deep = lg (q.b - q.a).toNat ∧ q.span = lg (q.e - q.d).toNat

/-- `≲ 1`. -/
def Site.unit (q : Site) (P : Price) (m : ℕ) : ℕ := P.unit q.n 0 * (q.M * (q.ws.length + 1)) ^ m

/-- The imported programs of paper 2 are right, and the short transfer is built in `≲ 1 + m`. -/
structure Quick (K : Kit σs σl) (V : Keep σs σl) (PL PS : Price) : Prop extends Imported K V PL PS where
  quick : ∀ (q : Site) (t : Term) (Y : List Point), q.Good → Pts Y q.a q.b t.l t.w → q.d ≤ t.l → t.l ≤ t.w → t.w ≤ q.e → Y.length ≤ q.n → DynLIS.lis (Y.map Prod.snd) ≤ 800 * q.S →
    ((K.shorts q.spot).build (winOf t 0) Y).cost ≤ PS.unit q.n 0 * (Y.length + 1)

/-- **The life of a triangle from the date `s₀` to `now`.** -/
structure Story (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) : Prop where
  span : s₀ ≤ now
  pts : ∀ s, s₀ ≤ s → s ≤ now → Pts (Z s) q.a q.b q.d q.e ∧ (Z s).length ≤ q.n
  turn : ∀ s, s₀ ≤ s → s < now → match act s with
    | none => Z (s + 1) = Z s
    | some a => Turns a.1 a.2 (Z s) (Z (s + 1))

/-- One event of the triangle, or none. -/
def evAll (act : ℕ → Act) (s : ℕ) : ℕ := if (act s).isSome then 1 else 0

/-- One event on the span `(l, w]`, or none. -/
def evT (t : Term) (act : ℕ → Act) (s : ℕ) : ℕ := match act s with
  | none => 0
  | some a => if t.Sees a.2.2 then 1 else 0

/-- **The program, `i` dates after the birth.** -/
def triAt (K : Kit σs σl) (q : Site) (s₀ : ℕ) (Z₀ : List Point) (act : ℕ → Act) : ℕ → Tri σs σl
  | 0 => (triBuildT K q s₀ Z₀).val
  | i + 1 => match act (s₀ + i) with
    | none => triAt K q s₀ Z₀ act i
    | some a => (triEventT K q (s₀ + i + 1) a.1 a.2 (triAt K q s₀ Z₀ act i)).val

/-- The terms for the points `Z₀`. -/
def partOf (q : Site) (Z₀ : List Point) : BelowHalf.Part := (partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z₀).val.1

/-- The raw scores at a date. -/
def Story.T (q : Site) (Z : ℕ → List Point) (s : ℕ) : Mat := trans (Z s) q.a q.b

/-- The layer `P` has a contact for the pair `(x, j)` and the points `Y`. -/
def Contact (q : Site) (Y P : List Point) (x j : ℤ) : Prop := ∃ v ∈ P, (x ≤ v.2 ∧ v.2 ≤ j) ∧ score Y (q.a, x) v + score Y v (q.b, j) = trans Y q.a q.b x j

/-! ### The legs of a layer -/

/-- The pivots of a layer. -/
def Lay.pt (l : Lay) (p : ℤ) : Point := l.ps.getD p.toNat (0, 0)

/-- **The legs of a layer of the term `t` for the points `Y`**: `legFirst`, `legSecond` of R5 for the points of the span. -/
def Lay.one (q : Site) (t : Term) (l : Lay) (Y : List Point) : Mat := legFirst (band Y t.l t.w) q.a l.pt q.L

def Lay.two (q : Site) (t : Term) (l : Lay) (Y : List Point) : Mat := legSecond (band Y t.l t.w) q.b l.pt q.L

/-! ### The sample -/

/-- **B3 on this triangle.** -/
def Dense (q : Site) (Z : ℕ → List Point) (s₀ now : ℕ) : Prop := ∀ e ∈ (partOf q (Z s₀)).entries, e.term.kind = .high → ∀ s, s₀ ≤ s → s ≤ now → ∀ x j, e.term.Has x j →
  let Ls := (layersS q.M q.ws e.pts).val.2
  q.η * Nat.card {γ : Fin Ls.length // ¬ Contact q (Z s) (Ls.get γ) x j} ≤ Ls.length

/-- "A triangle with `m ≤ S²` points at birth lasts at most `Q_s = ⌊S/M⌋` local events"; renewals start with at most `S² + Q_s` points. -/
structure Lasts (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) : Prop where
  small : (Z s₀).length ≤ q.S ^ 2 + q.quota
  few : evs (evAll act) s₀ now ≤ q.quota

/-- All that is given about one small triangle. -/
structure Given (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) : Prop where
  site : q.Good
  story : Story q Z act s₀ now
  lasts : Lasts q Z act s₀ now
  dense : Dense q Z s₀ now

end RangeLIS.Curve.Little
