import RangeLIS.PaperText.DBackDefs

/-! # "Every single assignment: copies in the background", 2: the program for the whole array

`WSt` is the state, `eventW` the procedure `Event` with the copies in the background, `assignW` an assignment, `runW` the run, `initW` preprocessing. The arrays of the state (`A`, `tl`, `cp`,
`rw`, `jb`) are written in place; no job has one of them (header of `DBackDefs.lean`). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps RangeLIS.Corridor DynLIS.CubeOuter.Slow Background

variable {c : Par} {Q τ b1 lam β : ℕ} {b2 : ℕ → ℕ → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- **The state**: the array, the trees of the tails at the boundaries `0, …, n'`, and for each block `1, …, n'` (slot `0` is not used) its present copy, the tree of its cells, its job. -/
structure WSt (c : Par) (Q : ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) where
  A : Array (Option ℤ)
  tl : Array Dc.δ
  cp : Array (Slot Q Sc Dc)
  rw : Array Row
  jb : Array (JobW Q Sc Dc)

/-- The state of the amortised program inside of it: the array, the tails, the present copies. -/
def WSt.main (T : WSt c Q Sc Dc) : TSt c Q Sc Dc := ⟨T.A, T.tl, T.cp⟩

/-- "*external event*: do it on the present copy; append it to the log; do `1` round." -/
def outerW (N g : ℕ) (it : Item Dc) (s : Slot Q Sc Dc) (j : JobW Q Sc Dc) : Steps (Slot Q Sc Dc × Option (ℕ × ℕ) × JobW Q Sc Dc) := do
  let r ← applyW Sc Dc N s it
  let log ← j.log.push it
  let j' ← roundW N g ⟨j.cur, log, j.cnt⟩
  return (r.1, r.2, j')

/-- **The loop of `Event`**, as `loopT`; block `k+1` has an external event, with its job. -/
def loopW (c : Par) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (N g : ℕ) (up : Bool) :
    ℕ → ℕ → Option (ℕ × ℕ) → Array Dc.δ → Array (Slot Q Sc Dc) → Array (JobW Q Sc Dc) → Steps (Array Dc.δ × Array (Slot Q Sc Dc) × Array (JobW Q Sc Dc))
  | 0, _, _, tl, cp, jb => do tick; return (tl, cp, jb)
  | _+1, _, none, tl, cp, jb => do tick; return (tl, cp, jb)
  | m+1, k, some (a, b), tl, cp, jb => do
    tick
    if k ≤ c.n' then
      let t' ← moveT Dc up a b tl[k]!
      if k + 1 ≤ c.n' then
        let r ← outerW N g (.ext tl[k]! t' a b up) cp[k+1]! jb[k+1]!
        let tl' ← writeA tl k t'
        let cp' ← writeA cp (k+1) r.1
        let jb' ← writeA jb (k+1) r.2.2
        loopW c Sc Dc N g up m (k+1) r.2.1 tl' cp' jb'
      else
        let tl' ← writeA tl k t'
        return (tl', cp, jb)
    else return (tl, cp, jb)

/-- "*local event*: do it on the present copy; append it to the log; do `V+X` rounds; if it is the `q`-th one since the last order: the new copy replaces the present one, and the next copy is
ordered." `row` is the tree of the cells after the event. If the job is late, "such a job is thrown away, and a new copy is built at once": with the budget of `thm_cube_program` this
branch is never taken on the event of the theorem. Without the interval, which does not depend on the job. -/
def innerW (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N g k : ℕ) (row : Row) (t : Dc.δ) (p : ℕ × ℕ) (up : Bool) (s : Slot Q Sc Dc) (j : JobW Q Sc Dc) :
    Steps (Slot Q Sc Dc × Option (ℕ × ℕ) × JobW Q Sc Dc) := do
  let r ← applyW Sc Dc N s (.loc t p up)
  let log ← j.log.push (.loc t p up)
  let j' ← roundsW N g (VV c.S c.M + XX c.S c.M) ⟨j.cur, log, j.cnt + 1⟩
  if j'.cnt = qq c.S then
    match j'.ready with
    | some s' => return (s', r.2, orderW Jb χ row k t j'.log.a)
    | none => do
      let s' ← buildW Jb χ row k t
      return (s', r.2, orderW Jb χ row k t j'.log.a)
  else return (r.1, r.2, j')

/-- **The procedure `Event`, with copies in the background.** The position `h` gets the content `v`; `up`: a point appears. -/
def eventW (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N g h : ℕ) (v : Option ℤ) (up : Bool) (T : WSt c Q Sc Dc) : Steps (WSt c Q Sc Dc) := do
  tick
  let k := c.blockOf h
  let p := evPt c h (if up then v else T.A[h]!)
  let A' ← writeA T.A h v
  let row ← putS v T.rw[k]! (h - ((k-1) * c.M + 1))
  let rw' ← writeA T.rw k row
  let r ← innerW Jb χ N g k row T.tl[k-1]! p up T.cp[k]! T.jb[k]!
  let cp' ← writeA T.cp k r.1
  let jb' ← writeA T.jb k r.2.2
  let o ← loopW c Sc Dc N g up (c.n' + 1) k r.2.1 T.tl cp' jb'
  return ⟨A', o.1, o.2.1, rw', o.2.2⟩

/-- **An assignment `A[h] := y`** and its report, as `assignT`. -/
def assignW (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N g : ℕ) (a : ℕ × ℤ) (T : WSt c Q Sc Dc) : Steps (WSt c Q Sc Dc × ℕ) := do
  tick
  let T1 ← (if (T.A[a.1]!).isSome then eventW Jb χ N g a.1 none false T else pure T)
  let T2 ← eventW Jb χ N g a.1 (some a.2) true T1
  let l ← Dc.size T2.tl[c.n']!
  return (T2, l)

/-- **The run**: `i` assignments from the state `T0`; the state and the reports. The adversary and the list of its reports are not counted. -/
def runW (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N g : ℕ) (T0 : WSt c Q Sc Dc) (adv : List ℕ → ℕ × ℤ) : ℕ → Steps (WSt c Q Sc Dc × List ℕ)
  | 0 => pure (T0, [])
  | i+1 => do
    let r ← runW Jb χ N g T0 adv i
    let s ← assignW Jb χ N g (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-! ## Preprocessing -/

/-- For `m` blocks from number `k+1` on: make the tree of the cells and an empty log for `M+2` events, and order the second copy. (The last block can end
behind the position `n`: `rowS` reads no cell behind the array.) -/
def orderL (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (tl : Array Dc.δ) :
    ℕ → ℕ → Array Row → Array (JobW Q Sc Dc) → Steps (Array Row × Array (JobW Q Sc Dc))
  | 0, _, rw, jb => do tick; return (rw, jb)
  | m+1, k, rw, jb => do
    tick
    let row ← rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)
    let rw' ← writeA rw (k+1) row
    let l ← replicateL (c.M + 2) (default : Item Dc)
    let q ← toArrayL l
    let jb' ← writeA jb (k+1) (orderW Jb χ row (k+1) tl[k]! q)
    orderL Jb χ a tl m (k+1) rw' jb'

/-- **Preprocessing**: "in preprocessing we build the first copy and order the second one." The first copies and the tails are made by `initT`. -/
def initW {β' : ℕ} (Bd : Builder c Q Sc Dc lam β') (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) : Steps (WSt c Q Sc Dc) := do
  let T ← initT Bd χ a
  let l1 ← replicateL (c.n' + 1) (Row.cell none)
  let rw ← toArrayL l1
  let l2 ← replicateL (c.n' + 1) (default : JobW Q Sc Dc)
  let jb ← toArrayL l2
  let r ← orderL Jb χ a T.tl c.n' 0 rw jb
  return ⟨T.A, T.tl, T.cp, r.1, r.2⟩

end RangeLIS.PaperText.Cube
