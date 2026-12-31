import RangeLIS.Short.GroupBoxText

/-!
# Short proof: lem:group-intervals, the program

**Paper:** `lem:group-intervals`: "We halve the intervals. At each depth the ends of the present intervals are solved by lem:group-points, where the solved ends around them are their neighbours. An interval is a box with one name. If `ΔF^{f-1}_i` is constant on its hull, which we see from the runs, we apply lem:group-boxes. Otherwise, or if the box is refused, we halve it. Two neighbouring ends need no test."

* `Bit`: a present interval with its solved ends and the runs of `ΔF^{f-1}_i` on its hull.
* `bitT`: one depth; `intsG`: all depths, then the last end is added and neighbouring runs are joined.

As in lem:along, the answer of an interval leaves its last end out.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box Turn cutLowT cutHighT mergeT batchT)
open RangeLIS.Curve.Text (L)

/-- The interval `a.z … b.z` of the name `i`. -/
structure Bit where
  i : ℤ
  (a b : Rep)
  runs : List Piece

/-- The box of an interval with more than two ends and a constant `ΔF^{f-1}` on the hull. -/
def Bit.block (S : Bit) : Option Block := if S.a.z + 1 < S.b.z then (constOf S.runs).map fun c => ⟨⟨S.i, S.i, S.a.z, S.b.z⟩, S.a, S.b, c⟩ else none

/-- The middle end, if the interval is not finished. -/
def Bit.quest (S : Bit) (r : Option (Option ℤ)) : Option Quest := if S.a.z + 1 < S.b.z ∧ r.bind id = none then some ⟨S.i, (S.a.z + S.b.z) / 2, (S.a.z + S.b.z) / 2, some S.a, some S.b, S.runs⟩ else none

section
variable {τ : Type} (Y : Station τ)

/-- The change of `F^f_i(z)`, from the present value. -/
def chgT (i z v : ℤ) : Steps ℤ := do let o ← oldT Y i z; return v - o.1

/-- Finished or cut. -/
def turnT (S : Bit × Option (Option ℤ) × Option Rep) : Steps (Turn Bit (List Piece) Unit) := match S.2.2 with
  | some e => do
    let P ← cutLowT e.x S.1.runs
    let R ← cutHighT e.x S.1.runs
    return .split ⟨S.1.i, S.1.a, e, P⟩ ⟨S.1.i, e, S.1.b, R⟩ ()
  | none => match S.2.1.bind id with
    | some c => return .done [(S.1.a.z, S.1.b.z - 1, c)]
    | none => if S.1.a.z = S.1.b.z then return .done [] else do
      let d ← chgT Y S.1.i S.1.a.z S.1.a.v
      return .done [(S.1.a.z, S.1.a.z, d)]

/-- **One depth.** -/
def bitT (L : List Bit) : Steps (List (Turn Bit (List Piece) Unit)) := do
  let U ← mapL Bit.block L
  let B ← optT (groupB Y) U
  let V ← zipT Bit.quest L B
  let M ← optT (pointsG Y) V
  let Z ← zipT Prod.mk B M
  let Z ← zipT Prod.mk L Z
  traverseL (turnT Y) Z

def Quest.fst (q : Quest) : Quest := ⟨q.i, q.z₁, q.z₁, q.lo, q.up, q.runs⟩
def Quest.lst (q : Quest) : Quest := ⟨q.i, q.z₂, q.z₂, q.lo, q.up, q.runs⟩

/-- The whole interval with its solved ends; the runs are cut to the hull. -/
def firstBit (q : Quest × Rep × Rep) : Steps Bit := do
  let P ← cutLowT q.2.2.x q.1.runs
  let R ← cutHighT q.2.1.x P
  return ⟨q.1.i, q.2.1, q.2.2, R⟩

/-- The last end is added, and neighbouring runs are joined. -/
def closeBit (S : Bit × List Piece) : Steps (List Piece) := do
  let d ← chgT Y S.1.i S.1.b.z S.1.b.v
  let A ← appendL S.2 [(S.1.b.z, S.1.b.z, d)]
  mergeT A

/-- **Program of lem:group-intervals.** -/
def intsG (qs : List Quest) : Steps (List (List Piece)) := do
  let a ← mapL Quest.fst qs
  let A ← pointsG Y a
  let b ← mapL Quest.lst qs
  let B ← pointsG Y b
  let E ← zipT Prod.mk A B
  let E ← zipT Prod.mk qs E
  let S ← traverseL firstBit E
  let R ← batchT (bitT Y) (fun _ => appendL) (L Y.n) S
  let Z ← zipT Prod.mk S R
  traverseL (closeBit Y) Z
end

end RangeLIS.Short.Grp
