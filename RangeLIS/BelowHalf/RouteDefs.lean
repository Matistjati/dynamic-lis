module

public import RangeLIS.BelowHalf.RouteShelf

/-!
# Part 8: current routes, the program (definitions only)

Contract and proof: `RouteGood.lean`, `RouteRefresh.lean`, `RouteBuild.lean`.

**A route family** has neighbouring pieces from column `x₀` to column `X` (`Slab`) and *lines* (`Line`), one for each source. Sources are vertices in the order northwest: later ones
have smaller columns and greater heights. A source may lie at a cut or **inside a piece**. Its line runs through all pieces that begin at its column or later, and enters the first one with
the distances that it has there (`0` at a cut). There is a vector at each cut from there on, and the last one has all distances from the source to the right border. The other direction is
the same program on the reflected grid.

* `Route.build`: `cuts` are the last columns of the pieces, `mk i p x` is the vector of the source number `i` at `p` for the column `x`, from the static oracle of the birth.
* `Route.edit`: one point. One piece gets the next version; every line that has begun there applies the ticket and corrects its later vectors. For the sources strictly inside this piece
  the family does not know the change of the vector at the end of the piece: the caller gives these waves, `es`, in the order of the lines (`RouteDuo*.lean` has them from an inner row).
* `Route.refresh m`: installs anew every piece that is `m` edits old or older, **on its present vectors**. Ordinary routes call it with `m = T` after each edit; the replay calls it with
  `m = ⌈T/2⌉` at a capture and at no other time.

The lists are read as a whole in every operation. This is in the price of the proof on paper: a family with `r` sources and `g` pieces may cost `(r + 1) (g + 1)` for each edit.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν : Type}

/-- A piece at one time: columns `(a, b]`, version, number of edits since its installation, present points. -/
structure Slab (γ : Type) where
  a : ℤ
  b : ℤ
  ver : γ
  age : ℕ
  pts : Shelf

/-- One source with its strand. -/
structure Line (ρ γ ν : Type) where
  src : Point
  run : Strand ρ γ ν

/-! ### Installation -/

/-- The points up to the column `b`, and the others. -/
def upTo (b : ℤ) : List Point → Steps (List Point × List Point)
  | [] => do tick; return ([], [])
  | z :: Z => do
    tick
    if z.1 ≤ b then
      let r ← upTo b Z
      return (z :: r.1, r.2)
    else return ([], z :: Z)

/-- Start and vector at the cut `x` of all sources that begin there or before. -/
def feeds (mk : ℕ → Point → ℤ → Steps ρ) (x : ℤ) : ℕ → List Point → Steps (List (ℤ × ρ))
  | _, [] => do tick; return []
  | i, p :: ps => do
    tick
    let r ← feeds mk x (i + 1) ps
    if p.1 ≤ x then
      let v ← mk i p x
      return (p.2, v) :: r
    else return r

/-- One more cell, with the last column `b` and the version `g`, at the front of all lines that begin at `x` or before. -/
def front (x b : ℤ) (g : γ) : List (ℤ × ρ) → List ν → List (Line ρ γ ν) → Steps (List (Line ρ γ ν))
  | i :: is, y :: ys, L :: Ls => do
    tick
    if L.src.1 ≤ x then
      let r ← front x b g is ys Ls
      return ⟨L.src, ⟨b, g, i.2, y⟩ :: L.run.cells, L.run.out⟩ :: r
    else
      let r ← front x b g (i :: is) (y :: ys) Ls
      return L :: r
  | _, _, Ls => do tick; return Ls

/-- The last vector of every source, without pieces. -/
def ends (mk : ℕ → Point → ℤ → Steps ρ) (x : ℤ) : ℕ → List Point → Steps (List (Line ρ γ ν))
  | _, [] => do tick; return []
  | i, p :: ps => do
    tick
    let v ← mk i p x
    let r ← ends mk x (i + 1) ps
    return ⟨p, [], v⟩ :: r

/-- The pieces after the cut `x`, for the points `Z` after it. -/
def install (K : Kit ρ γ τ ν) (mk : ℕ → Point → ℤ → Steps ρ) (lo hi : ℤ) (ps : List Point) : ℤ → List ℤ → List Point → Steps (List (Slab γ) × List (Line ρ γ ν))
  | x, [], _ => do
    tick
    let Ls ← ends mk x 0 ps
    return ([], Ls)
  | x, b :: bs, Z => do
    tick
    let p ← upTo b Z
    let r ← install K mk lo hi ps b bs p.2
    let is ← feeds mk x 0 ps
    let g ← K.build ⟨x, b, lo, hi⟩ is p.1
    let S ← Shelf.fill x b p.1
    let Ls ← front x b g.1 is g.2 r.2
    return (⟨x, b, g.1, 0, S⟩ :: r.1, Ls)

/-! ### One edit -/

/-- The piece of the point `z`: its columns, the new version and the ticket. -/
def editSlabs (K : Kit ρ γ τ ν) (z : Point) (up : Bool) : List (Slab γ) → Steps (List (Slab γ) × Option ((ℤ × ℤ) × γ × τ))
  | [] => do tick; return ([], none)
  | s :: ss => do
    tick
    if s.b < z.1 then
      let r ← editSlabs K z up ss
      return (s :: r.1, r.2)
    else
      let g ← K.edit s.ver z up
      let S ← s.pts.put z up
      return (⟨s.a, s.b, g.1, s.age + 1, S⟩ :: ss, some ((s.a, s.b), g.1, g.2))

/-- The first wave of a list, and the others. -/
def headW : List Wave → Wave × List Wave
  | [] => (.none, [])
  | e :: es => (e, es)

/-- The ticket of the piece `(a, b]` for all lines that begin at the column `a` or before; a line that begins strictly inside takes the next wave of `es` for its first vector. Also the
changes of the last vectors. -/
def editLines (K : Kit ρ γ τ ν) (x a b : ℤ) (g : γ) (t : τ) : List Wave → List (Line ρ γ ν) → Steps (List (Line ρ γ ν) × List Wave)
  | _, [] => do tick; return ([], [])
  | es, L :: Ls => do
    tick
    if L.src.1 ≤ a then
      let r ← editLines K x a b g t es Ls
      let y ← editAt K x g t L.run.cells L.run.out
      return (⟨L.src, y.1⟩ :: r.1, y.2 :: r.2)
    else if L.src.1 < b then
      let r ← editLines K x a b g t (headW es).2 Ls
      let y ← wave K (headW es).1 L.run.cells L.run.out
      return (⟨L.src, y.1⟩ :: r.1, y.2 :: r.2)
    else
      let r ← editLines K x a b g t es Ls
      return (L :: r.1, .none :: r.2)

/-! ### New installations -/

/-- The vector before the piece with the last column `b`. -/
def cellAt (b : ℤ) : List (Cell ρ γ ν) → Steps (Option ρ)
  | [] => do tick; return none
  | c :: cs => do
    tick
    if c.b < b then cellAt b cs else return some c.inp

/-- The present vectors before the piece `(a, b]`, with their starts. -/
def inputsAt (a b : ℤ) : List (Line ρ γ ν) → Steps (List (ℤ × ρ))
  | [] => do tick; return []
  | L :: Ls => do
    tick
    let r ← inputsAt a b Ls
    if L.src.1 ≤ a then
      let i ← cellAt b L.run.cells
      match i with
      | some i => return (L.src.2, i) :: r
      | none => return r
    else return r

/-- A new version and state in the cell with the last column `b`. -/
def putAt (b : ℤ) (g : γ) (y : ν) : List (Cell ρ γ ν) → Steps (List (Cell ρ γ ν))
  | [] => do tick; return []
  | c :: cs => do
    tick
    if c.b < b then
      let r ← putAt b g y cs
      return c :: r
    else return ⟨c.b, g, c.inp, y⟩ :: cs

/-- The new states for the piece `(a, b]`, in the order of the lines. -/
def renew (a b : ℤ) (g : γ) : List ν → List (Line ρ γ ν) → Steps (List (Line ρ γ ν))
  | y :: ys, L :: Ls => do
    tick
    if L.src.1 ≤ a then
      let cs ← putAt b g y L.run.cells
      let r ← renew a b g ys Ls
      return ⟨L.src, cs, L.run.out⟩ :: r
    else
      let r ← renew a b g (y :: ys) Ls
      return L :: r
  | _, Ls => do tick; return Ls

/-- Every piece of age `m` or more is installed anew. -/
def refresh (K : Kit ρ γ τ ν) (lo hi : ℤ) (m : ℕ) : List (Slab γ) → List (Line ρ γ ν) → Steps (List (Slab γ) × List (Line ρ γ ν))
  | [], Ls => do tick; return ([], Ls)
  | s :: ss, Ls => do
    tick
    let r ← refresh K lo hi m ss Ls
    if m ≤ s.age then
      let Z ← s.pts.list
      let is ← inputsAt s.a s.b r.2
      let g ← K.build ⟨s.a, s.b, lo, hi⟩ is Z
      let S ← Shelf.fill s.a s.b Z
      let Ls' ← renew s.a s.b g.1 g.2 r.2
      return (⟨s.a, s.b, g.1, 0, S⟩ :: r.1, Ls')
    else return (s :: r.1, r.2)

/-! ### The family -/

structure Family (ρ γ ν : Type) where
  lo : ℤ
  hi : ℤ
  slabs : List (Slab γ)
  lines : List (Line ρ γ ν)

namespace Family

/-- `x₀` is the first column, `ps` are the sources, `Z` the points by column. -/
def build (K : Kit ρ γ τ ν) (mk : ℕ → Point → ℤ → Steps ρ) (lo hi x₀ : ℤ) (cuts : List ℤ) (ps Z : List Point) : Steps (Family ρ γ ν) := do
  let r ← install K mk lo hi ps x₀ cuts Z
  return ⟨lo, hi, r.1, r.2⟩

/-- One edit; `es` are the changes for the sources strictly inside the piece of `z`, at its end. Also the new version with its ticket, and the changes of the last vectors. -/
def edit (K : Kit ρ γ τ ν) (R : Family ρ γ ν) (z : Point) (up : Bool) (es : List Wave) : Steps (Family ρ γ ν × Option (γ × τ) × List Wave) := do
  let s ← editSlabs K z up R.slabs
  match s.2 with
  | none => return (⟨R.lo, R.hi, s.1, R.lines⟩, none, [])
  | some e =>
    let L ← editLines K z.1 e.1.1 e.1.2 e.2.1 e.2.2 es R.lines
    return (⟨R.lo, R.hi, s.1, L.1⟩, some e.2, L.2)

def refresh (K : Kit ρ γ τ ν) (m : ℕ) (R : Family ρ γ ν) : Steps (Family ρ γ ν) := do
  let r ← Route.refresh K R.lo R.hi m R.slabs R.lines
  return ⟨R.lo, R.hi, r.1, r.2⟩

/-- One edit of an ordinary family, whose pieces live for `T` edits. -/
def push (K : Kit ρ γ τ ν) (T : ℕ) (R : Family ρ γ ν) (z : Point) (up : Bool) (es : List Wave) : Steps (Family ρ γ ν × List Wave) := do
  let r ← R.edit K z up es
  let R' ← r.1.refresh K T
  return (R', r.2.2)

end Family

/-! ### Cuts -/

/-- The cuts after `x`: `X`, all multiples of `d`, and the columns of the list `cs`, which increases. -/
def cutsOf (d X : ℤ) : ℤ → List ℤ → Steps (List ℤ)
  | x, [] => do
    tick
    if h : x < X ∧ 0 < d then
      let r ← cutsOf d X (min X ((x / d + 1) * d)) []
      return min X ((x / d + 1) * d) :: r
    else return []
  | x, c :: cs => do
    tick
    if c ≤ x then cutsOf d X x cs
    else if h : x < X ∧ 0 < d then
      let y := min (min X ((x / d + 1) * d)) c
      let r ← cutsOf d X y (c :: cs)
      return y :: r
    else return []
termination_by x cs => (X - x).toNat + cs.length
decreasing_by
  · have := Int.lt_ediv_add_one_mul_self x h.2; simp only [List.length_nil]; omega
  · simp
  · have := Int.lt_ediv_add_one_mul_self x h.2; simp only [List.length_cons]; omega

end RangeLIS.BelowHalf.Route
