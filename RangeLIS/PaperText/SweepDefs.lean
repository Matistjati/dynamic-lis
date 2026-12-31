import RangeLIS.PaperText.XGapSpec

/-!
# Every single insertion in polylogarithmically many assignments: the program (definitions only)

**Paper:** `lem:sweeps` (cor:single of paper 1).

| paper | Lean |
|---|---|
| "a complete tree of height `h` in which every inner node has `k + 2` slots; a leaf is a page" | `T i`: a tree of height `i`; a page is the list of its records, an inner node (`Nd`) has the list `sl` of its children in the order of the array |
| the direction, the present target, the number of records it has received | `d` (`true`: the targets go from left to right, and the sources lie to the right), `m` (its number in the direction of the sweep, `ab` is the place in the list), `g` |
| `F_i = k^i (2h - i)` | `Par.F`, counted: `FS` |
| "A sweep … ends when there is no source" | `sw`: an unfinished sweep |
| "a node that becomes a target is closed" | not stored: a child is closed if it is the target of a closed node, or of a node with an unfinished sweep, and has not yet received `F` records (`cl'` in `ins`).  So a whole path of closed nodes becomes open without any work |
| "A move takes the last source and puts it in front of all records of the target" | `move`: `seekS`, `sub none`, `put` |
| "each open node on the path makes `r` moves of its sweep, or fewer" | `ins`, `loop` |

`a`, `b` count the insertions that arrive during the present and during the last filling or sweep.  The program never looks at them; they are there for the proof.

Every change is written to the array: the second component is the list of the assignments (`Moves`, position and new content), whole pages at a time.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

/-- The numbers: `k + 2` slots, height `h`, `r` moves, `P` positions in a page. -/
structure Par where
  k : ℕ
  h : ℕ
  r : ℕ
  P : ℕ

structure Nd (β : Type) where
  c : ℕ
  d : Bool
  sw : Bool
  m : ℕ
  g : ℕ
  a : ℕ
  b : ℕ
  sl : List β

/-- Trees of height `i`. -/
def T : ℕ → Type
  | 0 => List ℤ
  | i + 1 => Nd (T i)

/-! ### Numbers -/

def Par.K (p : Par) : ℕ := p.k + 2
def Par.F (p : Par) (i : ℕ) : ℕ := p.k ^ i * (2 * p.h - i)
def Par.sz (p : Par) (i : ℕ) : ℕ := p.K ^ i * p.P

def powS (x : ℕ) : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | i + 1 => do tick; let y ← powS x i; return y * x

def FS (p : Par) (i : ℕ) : Steps ℕ := do let x ← powS p.k i; return x * (2 * p.h - i)
def szS (p : Par) (i : ℕ) : Steps ℕ := do let x ← powS p.K i; return x * p.P

/-- The place in the list of the slot number `j` of the direction `d`; and back. -/
def ab (d : Bool) (K j : ℕ) : ℕ := if d then j else K - 1 - j

/-! ### Pages and lists of children -/

/-- The number of records. -/
def cntS : (i : ℕ) → T i → Steps ℕ
  | 0, l => lenL l
  | _ + 1, x => do tick; return Nd.c x

/-- The positions of a page. -/
def page (P : ℕ) (l : List ℤ) : List (Option ℤ) := l.map some ++ List.replicate (P - l.length) none

def wrS : ℕ → List (Option ℤ) → Steps Moves
  | _, [] => do tick; return []
  | off, c :: cs => do tick; let r ← wrS (off + 1) cs; return (off, c) :: r

/-- The assignments that write a whole page. -/
def pageS (P off : ℕ) (l : List ℤ) : Steps Moves := do
  let n ← lenL l
  let e ← replicateL (P - n) none
  let a ← mapL some l
  let s ← appendL a e
  wrS off s

section lists
variable {β γ : Type}

/-- Change the element number `j` of a list; each element has `s` positions of the array, the first one begins at `off`. -/
def atL (f : β → ℕ → Steps (β × γ)) (s : ℕ) (e : γ) : ℕ → ℕ → List β → Steps (List β × γ)
  | _, _, [] => do tick; return ([], e)
  | off, 0, y :: l => do tick; let r ← f y off; return (r.1 :: l, r.2)
  | off, j + 1, y :: l => do tick; let r ← atL f s e (off + s) j l; return (y :: r.1, r.2)

def revT : List β → List β → Steps (List β)
  | [], acc => do tick; return acc
  | y :: l, acc => do tick; revT l (y :: acc)

end lists

/-- The child with the record number `p`, and the number of the record there. -/
def rankL {i : ℕ} : List (T i) → ℕ → Steps (ℕ × ℕ)
  | [], p => do tick; return (0, p)
  | y :: l, p => do
    tick
    let n ← cntS i y
    if p < n then return (0, p)
    else let r ← rankL l (p - n); return (r.1 + 1, r.2)

/-- The first child with a record. -/
def firstL {i : ℕ} : List (T i) → Steps (Option ℕ)
  | [] => do tick; return none
  | y :: l => do
    tick
    let n ← cntS i y
    if 0 < n then return some 0
    else let r ← firstL l; return r.map (· + 1)

/-- The first slot with a record, from the number `f` on, in the direction `d`. -/
def seekS {i : ℕ} (d : Bool) (f : ℕ) (sl : List (T i)) : Steps (Option ℕ) := do
  let l ← (if d then pure sl else revT sl [] : Steps (List (T i)))
  let l ← dropL f l
  let o ← firstL l
  return o.map (· + f)

/-! ### Sweeps -/

variable (p : Par)

/-- A node without records becomes a target: it is filled in the direction `d` from now on. -/
def fresh (d : Bool) : (i : ℕ) → T i → Steps (T i)
  | 0, l => do tick; return l
  | i + 1, x => do
    tick
    let r ← atL (γ := Unit) (fun y _ => do let y ← fresh d i y; return (y, ())) 0 () 0 (ab d p.K 0) (Nd.sl x)
    return (⟨Nd.c x, d, false, 0, 0, 0, 0, r.1⟩ : Nd (T i))

/-- If the target has received its `F` records, the next slot becomes the target. -/
def adv {i : ℕ} (x : Nd (T i)) : Steps (Nd (T i)) := do
  let f ← FS p i
  if x.g = f then
    let r ← atL (γ := Unit) (fun y _ => do let y ← fresh p x.d i y; return (y, ())) 0 () 0 (ab x.d p.K (x.m + 1)) x.sl
    return { x with m := x.m + 1, g := 0, sl := r.1 }
  else return x

/-- The record `z` comes behind all others (`d`), or in front of all others. -/
def put (d : Bool) (z : ℤ) : (i : ℕ) → T i → ℕ → Steps (T i × Moves)
  | 0, l, off => do
    tick
    let l ← (if d then appendL l [z] else pure (z :: l) : Steps (List ℤ))
    let w ← pageS p.P off l
    return (l, w)
  | i + 1, x, off => do
    tick
    let x ← adv p x
    let s ← szS p i
    let r ← atL (put d z i) s [] off (ab x.d p.K x.m) x.sl
    return (({ x with c := x.c + 1, g := x.g + 1, sl := r.1 } : Nd (T i)), r.2)

/-- The record number `q` gets the content `o`, or goes away (`none`); returns the old content. -/
def sub (o : Option ℤ) : (i : ℕ) → T i → ℕ → ℕ → Steps (T i × ℤ × Moves)
  | 0, l, q, off => do
    tick
    let a ← takeL q l
    let b ← dropL q l
    match b with
    | [] => return (l, 0, [])
    | y :: b =>
      let l ← appendL a (o.toList ++ b)
      let w ← pageS p.P off l
      return (l, y, w)
  | i + 1, x, q, off => do
    tick
    let j ← rankL (Nd.sl x) q
    let s ← szS p i
    let r ← atL (fun y off => sub o i y j.2 off) s (0, []) off j.1 (Nd.sl x)
    return (({ x with c := if o.isNone then Nd.c x - 1 else Nd.c x, sl := r.1 } : Nd (T i)), r.2)

/-- **One move** of the sweep of `x`; without a source the sweep ends. -/
def move {i : ℕ} (x : Nd (T i)) (off : ℕ) : Steps (Nd (T i) × Moves) := do
  let o ← seekS x.d (x.m + 1) x.sl
  match o with
  | none => return ({ x with sw := false }, [])
  | some j =>
    let x ← adv p x
    let s ← szS p i
    let r ← atL (fun y off => do let n ← cntS i y; sub p none i y (if x.d then 0 else n - 1) off) s (0, []) off (ab x.d p.K j) x.sl
    let r' ← atL (put p x.d r.2.1 i) s [] off (ab x.d p.K x.m) r.1
    let w ← appendL r.2.2 r'.2
    return ({ x with g := x.g + 1, sl := r'.1 }, w)

def loop {i : ℕ} (off : ℕ) : ℕ → Nd (T i) → Steps (Nd (T i) × Moves)
  | 0, x => do tick; return (x, [])
  | t + 1, x => do
    tick
    if x.sw then
      let r ← move p x off
      let l ← loop off t r.1
      let w ← appendL r.2 l.2
      return (l.1, w)
    else return (x, [])

/-- A sweep begins, in the other direction. -/
def flip {i : ℕ} (x : Nd (T i)) : Steps (Nd (T i)) := do
  let r ← atL (γ := Unit) (fun y _ => do let y ← fresh p (!x.d) i y; return (y, ())) 0 () 0 (ab (!x.d) p.K 0) x.sl
  return { x with d := !x.d, sw := true, m := 0, g := 0, a := 0, b := x.a, sl := r.1 }

/-- **An insertion** directly behind the record number `q`, and the sweeps of the open nodes above it, from the page up; `cl`: the node is closed. -/
def ins (z : ℤ) : (i : ℕ) → Bool → T i → ℕ → ℕ → Steps (T i × Moves)
  | 0, _, l, q, off => do
    tick
    let a ← takeL (q + 1) l
    let b ← dropL (q + 1) l
    let l ← appendL a (z :: b)
    let w ← pageS p.P off l
    return (l, w)
  | i + 1, cl, x, q, off => do
    tick
    let x ← (if Nd.sw x || cl then pure x else flip p x : Steps (Nd (T i)))
    let f ← FS p i
    let j ← rankL x.sl q
    let s ← szS p i
    let r ← atL (fun y off => ins z i (decide (j.1 = ab x.d p.K x.m ∧ x.g < f)) y j.2 off) s [] off j.1 x.sl
    let x := { x with c := x.c + 1, a := x.a + 1, sl := r.1 }
    if cl then return (x, r.2)
    else
      let l ← loop p off p.r x
      let w ← appendL r.2 l.2
      return (l.1, w)

/-! ### Reading, and the start -/

/-- The position of the record number `q`. -/
def pos : (i : ℕ) → T i → ℕ → ℕ → Steps ℕ
  | 0, _, q, off => do tick; return off + q
  | i + 1, x, q, off => do
    tick
    let j ← rankL (Nd.sl x) q
    let s ← szS p i
    let l ← dropL j.1 (Nd.sl x)
    match l with
    | [] => return off
    | y :: _ => pos i y j.2 (off + j.1 * s)

/-- A tree without records. -/
def mk : (i : ℕ) → Steps (T i)
  | 0 => do tick; return []
  | i + 1 => do
    tick
    let y ← mk i
    let sl ← replicateL p.K y
    return (⟨0, false, false, 0, 0, 0, 0, sl⟩ : Nd (T i))

def foldB {β : Type} (f : β → List (Option ℤ) → Steps (List (Option ℤ))) : List β → List (Option ℤ) → Steps (List (Option ℤ))
  | [], acc => do tick; return acc
  | y :: l, acc => do tick; let r ← foldB f l acc; f y r

/-- All positions, in front of `acc`. -/
def cellsS : (i : ℕ) → T i → List (Option ℤ) → Steps (List (Option ℤ))
  | 0, l, acc => do
    let n ← lenL l
    let e ← replicateL (p.P - n) none
    let a ← mapL some l
    let s ← appendL e acc
    appendL a s
  | i + 1, x, acc => do tick; foldB (cellsS i) (Nd.sl x) acc

/-- The records of a list are put into the tree, one after the other, each in front of the others. -/
def puts {i : ℕ} : List ℤ → T i → Steps (T i)
  | [], x => do tick; return x
  | z :: zs, x => do tick; let r ← put p false z i x 0; puts zs r.1

/-- "At the start the root is filled to the left with the whole list, and then opened." -/
def build (zs : List ℤ) : Steps (T p.h) := do
  let x ← mk p p.h
  let x ← fresh p false p.h x
  let l ← revT zs []
  puts p l x

end RangeLIS.PaperText.Sweep
