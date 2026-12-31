module

public import RangeLIS.BelowHalf.StoreFindDefs

/-!
# Part 5, one live weighted maximum: the program (definitions only)

Contract: `LiveContracts.lean`. Rows (sites) `lo … hi`, arguments `x0 … x1`, both ends included. Row `z` has the entries `M z x` for `adm z ≤ x
≤ x1`.

**State.** Four lazy stores (`Roots`): the weights `b`, the maxima `G x = max_z (b z + M z x)`, a witness `u z`, i.e. an argument where `G x - M z x` is least,
and the gap `z z = (least G x - M z x) - b z`. Their initial functions are given by counted readers (`Base`), and no other reader of a maximum, a minimum or a
witness is ever used. The matrix is not in the state: the caller gives a reader of the version he asks about. Nothing is overwritten.

**Reading.** `span`: from one minimizer of a row both ends of the interval `I_z` of all of them, by two searches. `tied`: the rows with `x ∈ I_z`; the winners at `x`
are those among them with gap zero (`ask`).

**An event** (`Event`) adds one to some entries of `b z + M z x`, or takes it away (`up = false`). `rows z`: the changed arguments of row `z` *of the matrix*,
`[α, β)`; `cols x`: the changed rows at `x`, `[a, e)`; `hull l h`: first and last row in `l … h` whose slice is not empty; `wt`: the interval of
the weights, if the event is one on the weights (then the matrix has no changed entry, see `Event.weight`).

`edit`, in this order: the interval `J` of changed maxima (`changed`), from the old state only; the new maxima; the rows whose minimum changes, from the tests `meets`,
`below`, `above`, the first for the lower and the others for the higher state; the new witness (`place`), clamped to the new interval of each row. The new
intervals come from the old witness (`fresh`): one of nine candidates is a new minimizer.

**Two simplifications against the proof on paper.** `fresh` tries the old witness, the four ends and the arguments before them, and does not cut the row into parts.
`place` writes every one of the eight possible values on *all* rows whose clamped witness has it, so that the rows that change need not be found.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open DynLIS.CubeBlock.K3 (first last)

/-- What never changes: the axes, the begin of every row, and the four initial functions. -/
structure Base where
  lo : ℤ
  hi : ℤ
  x0 : ℤ
  x1 : ℤ
  adm : ℤ → Steps ℤ
  b : Cold
  G : Cold
  u : Cold
  z : Cold

/-- One version. -/
structure Roots where
  b : Vec
  G : Vec
  u : Vec
  z : Vec

/-- One change by one. -/
structure Event where
  up : Bool
  rows : ℤ → Steps (ℤ × ℤ)
  cols : ℤ → Steps (ℤ × ℤ)
  hull : ℤ → ℤ → Steps (ℤ × ℤ)
  wt : Option (ℤ × ℤ)

/-- The initial version. Nothing is computed. -/
def start (B : Base) : Steps Roots := do
  let b ← Vec.start B.lo B.hi
  let G ← Vec.start B.x0 B.x1
  let u ← Vec.start B.lo B.hi
  let z ← Vec.start B.lo B.hi
  return ⟨b, G, u, z⟩

/-! ### Rows and winners -/

/-- `G x - M z x`. -/
def gapAt (M : ℤ → ℤ → Steps ℤ) (g : ℤ → Steps ℤ) (z x : ℤ) : Steps ℤ := do
  let v ← g x
  let m ← M z x
  return v - m

/-- All minimizers `[p, q)` of row `z`, from one of them, `w`. -/
def span (B : Base) (M : ℤ → ℤ → Steps ℤ) (g : ℤ → Steps ℤ) (z w : ℤ) : Steps (ℤ × ℤ) := do
  let a ← B.adm z
  let h ← gapAt M g z w
  let r ← around a B.x1 w fun x => do
    let v ← gapAt M g z x
    return decide (v = h)
  return (r.1, r.2 + 1)

/-- The minimizers of row `z` in the version `R`. -/
def ends (B : Base) (M : ℤ → ℤ → Steps ℤ) (R : Roots) (z : ℤ) : Steps (ℤ × ℤ) := do
  let w ← R.u.get B.u z
  span B M (R.G.get B.G) z w

/-- The rows with `x ∈ I_z`. -/
def tied (B : Base) (I : ℤ → Steps (ℤ × ℤ)) (x : ℤ) : Steps (ℤ × ℤ) :=
  both B.lo B.hi
    (fun z => do let i ← I z; return decide (x < i.2))
    (fun z => do let i ← I z; return decide (i.1 ≤ x))

/-- **The maximum at `x`, and the first and the last row that attain it.** -/
def ask (B : Base) (M : ℤ → ℤ → Steps ℤ) (R : Roots) (x : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let v ← R.G.get B.G x
  let r ← tied B (ends B M R) x
  let l ← R.z.firstLe B.z r.1 r.2 0
  let g ← R.z.lastLe B.z r.1 r.2 0
  return (v, l.getD B.lo, g.getD B.lo)

/-! ### Which rows have a minimizer on, below or above the changed arguments, within `k … l` -/

/-- On them. Right in the lower state only. -/
def meets (B : Base) (I : ℤ → Steps (ℤ × ℤ)) (E : Event) (k l : ℤ) : Steps (ℤ × ℤ) := do
  let r ← both B.lo B.hi
    (fun z => do let i ← I z; let a ← E.rows z; return decide (a.1 < i.2 ∧ a.1 ≤ l ∧ k < i.2))
    (fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.2 ∧ i.1 ≤ l ∧ k < a.2))
  if k ≤ l then E.hull r.1 r.2 else return (B.lo + 1, B.lo)

def below (B : Base) (I : ℤ → Steps (ℤ × ℤ)) (E : Event) (k l : ℤ) : Steps (ℤ × ℤ) :=
  both B.lo B.hi
    (fun z => do let i ← I z; return decide (k < i.2))
    (fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.1 ∧ i.1 ≤ l ∧ k < a.1))

def above (B : Base) (I : ℤ → Steps (ℤ × ℤ)) (E : Event) (k l : ℤ) : Steps (ℤ × ℤ) :=
  both B.lo B.hi
    (fun z => do let i ← I z; let a ← E.rows z; return decide (a.2 < i.2 ∧ a.2 ≤ l ∧ k < i.2))
    (fun z => do let i ← I z; return decide (i.1 ≤ l))

/-! ### The changed maxima -/

/-- Is a row among `a … e - 1` a winner at `x`? -/
def hit (B : Base) (M : ℤ → ℤ → Steps ℤ) (R : Roots) (E : Event) (x : ℤ) : Steps Bool := do
  let r ← tied B (ends B M R) x
  let a ← E.cols x
  let z ← R.z.firstLe B.z (max r.1 a.1) (min r.2 (a.2 - 1)) 0
  return z.isSome

/-- An argument whose maximum grows, if there is one. -/
def spot (B : Base) (M : ℤ → ℤ → Steps ℤ) (R : Roots) (E : Event) : Steps (Option ℤ) := do
  match E.wt with
  | some w =>
    let z ← R.z.firstLe B.z (max B.lo w.1) (min B.hi w.2) 0
    match z with
    | none => return none
    | some z =>
      let x ← R.u.get B.u z
      return some x
  | none =>
    let r ← meets B (ends B M R) E B.x0 B.x1
    let z ← R.z.firstLe B.z (max B.lo r.1) (min B.hi r.2) 0
    match z with
    | none => return none
    | some z =>
      let i ← ends B M R z
      let a ← E.rows z
      return some (max i.1 a.1)

/-- **The arguments whose maximum changes**, from the old version. -/
def changed (B : Base) (M : ℤ → ℤ → Steps ℤ) (R : Roots) (E : Event) : Steps (ℤ × ℤ) := do
  if E.up then
    let m ← spot B M R E
    match m with
    | none => return (B.x0, B.x0 - 1)
    | some m => around B.x0 B.x1 m (hit B M R E)
  else gains B.x0 B.x1 (fun x => do let r ← ask B M R x; return r.2) E.cols

/-! ### The new version -/

/-- The best of `w`, with `f w = v`, and of the arguments of the list that are in `a … e`. -/
def pick (f : ℤ → Steps ℤ) (a e : ℤ) : ℤ → ℤ → List ℤ → Steps ℤ
  | w, _, [] => do tick; return w
  | w, v, c :: cs => do
    tick
    if a ≤ c ∧ c ≤ e then
      let v' ← f c
      if v' < v then pick f a e c v' cs else pick f a e w v cs
    else pick f a e w v cs

/-- **The minimizers of row `z` in the new version**, whose maxima `g` and matrix `M` are known: `u` reads the old witness, `J` are the changed maxima. -/
def fresh (B : Base) (M : ℤ → ℤ → Steps ℤ) (g u : ℤ → Steps ℤ) (E : Event) (J : ℤ × ℤ) (z : ℤ) : Steps (ℤ × ℤ) := do
  let w ← u z
  let a ← B.adm z
  let r ← E.rows z
  let v ← gapAt M g z w
  let x ← pick (gapAt M g z) a B.x1 w v [J.1, J.1 - 1, J.2 + 1, J.2, r.1, r.1 - 1, r.2, r.2 - 1]
  span B M g z x

/-- The old witness, moved to the nearest new minimizer. -/
def moved (I : ℤ → Steps (ℤ × ℤ)) (u : ℤ → Steps ℤ) (z : ℤ) : Steps ℤ := do
  let i ← I z
  let w ← u z
  return max i.1 (min w (i.2 - 1))

/-- **The eight values that a new witness can have in row `z`**, by number: the ends of the changed maxima and of the changed arguments, and what is next to them outside. -/
def candidate (E : Event) (J : ℤ × ℤ) (k : ℕ) (z : ℤ) : Steps ℤ :=
  if k = 0 then return J.1
  else if k = 1 then return J.1 - 1
  else if k = 2 then return J.2 + 1
  else if k = 3 then return J.2
  else do
    let a ← E.rows z
    if k = 4 then return a.1
    else if k = 5 then return a.1 - 1
    else if k = 6 then return a.2
    else return a.2 - 1

/-- Where `w`, which does not decrease, meets one of the functions `e k`, for the numbers `k` of the list; none of them increases, so at most one value each. Write it on all rows where
`w` has it. -/
def place (B : Base) (w : ℤ → Steps ℤ) (e : ℕ → ℤ → Steps ℤ) : Vec → List ℕ → Steps Vec
  | u, [] => do tick; return u
  | u, k :: ks => do
    tick
    let s ← first B.lo B.hi fun z => do
      let x ← w z
      let y ← e k z
      return decide (y ≤ x)
    if s ≤ B.hi then
      let c ← w s
      let r ← both B.lo B.hi (fun z => do let x ← w z; return decide (c ≤ x)) (fun z => do let x ← w z; return decide (x ≤ c))
      let u' ← u.set B.u r.1 r.2 c
      place B w e u' ks
    else place B w e u ks

/-- Add `c` once on the union of two intervals. -/
def addTwo (C : Cold) (v : Vec) (r s : ℤ × ℤ) (c : ℤ) : Steps Vec := do
  if r.1 ≤ r.2 ∧ s.1 ≤ s.2 ∧ max r.1 s.1 ≤ min r.2 s.2 then v.add C (min r.1 s.1) (max r.2 s.2) c
  else
    let v' ← v.add C r.1 r.2 c
    v'.add C s.1 s.2 c

/-- **One event.** `M` reads the old and `M'` the new version of the matrix. Returned: the new version, and the interval of the changed maxima. -/
def edit (B : Base) (M M' : ℤ → ℤ → Steps ℤ) (R : Roots) (E : Event) : Steps (Roots × (ℤ × ℤ)) := do
  let c : ℤ := if E.up then 1 else -1
  let J ← changed B M R E
  let G ← R.G.add B.G J.1 J.2 c
  let old := ends B M R
  let new := fresh B M' (G.get B.G) (R.u.get B.u) E J
  let low := if E.up then old else new
  let high := if E.up then new else old
  let d₁ ← meets B low E B.x0 (J.1 - 1)
  let d₂ ← meets B low E (J.2 + 1) B.x1
  let z ← addTwo B.z R.z d₁ d₂ (-c)
  let e₁ ← if J.1 ≤ J.2 then below B high E J.1 J.2 else pure (B.lo + 1, B.lo)
  let e₂ ← if J.1 ≤ J.2 then above B high E J.1 J.2 else pure (B.lo + 1, B.lo)
  let z ← addTwo B.z z e₁ e₂ c
  let u ← place B (moved new (R.u.get B.u)) (candidate E J) R.u [0, 1, 2, 3, 4, 5, 6, 7]
  match E.wt with
  | none => return (⟨R.b, G, u, z⟩, J)
  | some w =>
    let b ← R.b.add B.b w.1 w.2 c
    let z ← z.add B.z w.1 w.2 (-c)
    return (⟨b, G, u, z⟩, J)

/-! ### The two kinds of events -/

/-- One more or one less on the weights `v … w`. The matrix has no changed entry: both ends are the same argument in every row. -/
def Event.weight (B : Base) (up : Bool) (v w : ℤ) : Event where
  up := up
  rows _ := return (B.x1 + 1, B.x1 + 1)
  cols _ := return (v, w + 1)
  hull _ _ := return (B.lo + 1, B.lo)
  wt := some (v, w)

/-- An event on the matrix, from the two directories of its mask, each restricted to the rows and arguments of this maximum. -/
def Event.matrix (up : Bool) (D : Mask) (r c : Clip) : Event where
  up := up
  rows := r.ends D.rows
  cols := c.ends D.cols
  hull := r.hull D.rows
  wt := none

/-- The restrictions, once for each event. -/
def Event.clip (B : Base) (D : Mask) : Steps (Clip × Clip) := do
  let r ← Clip.make D.rows B.lo B.hi B.x0 B.x1
  let c ← Clip.make D.cols B.x0 B.x1 B.lo B.hi
  return (r, c)

end RangeLIS.BelowHalf.Dual
