module

public import RangeLIS.CubeOuter.Blocks

/-!
# A point of the strip appears or disappears: the search (definitions only)

`searchS` finds a key at which the profile that leaves the block grew. `Look` is what it sees of the two blocks, without and with the point;
`y` is the value of the point.

* First the bands of the short windows that hold `y` (`bandS`): for each one test the first key whose least winner (with the point) is not
  below the first row of the band.
* If none of these keys grew, walk from `y` upwards (`stepS`): probe the state without the point at `q`. If the least winner is not below `y`, nothing
  changed from here on. If a short window sees `q` and the least winner, its bands were tested: go on after its end. Otherwise the probe names a
  pivot on a best chain; it stays on one up to a last key `e`. Test `q`, `e` and the first key at which the second half of the pivot can have
  grown, and go on after `e`.
* The keys that grew are an interval: two searches from the one that was found (`finishS`).

Tests on infinite ends of windows are written out, so that each is one step. The program of the event is in `EventProg.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

/-! ### Tests on ends that may be infinite -/

/-- `s ≤ b` -/
def upTo : Option ℤ → ℤ → Bool
  | none, _ => true
  | some b, s => decide (s ≤ b)

/-- `a ≤ s` -/
def since : Option ℤ → ℤ → Bool
  | none, _ => true
  | some a, s => decide (a ≤ s)

/-- `a < s` -/
def above : Option ℤ → ℤ → Bool
  | none, _ => true
  | some a, s => decide (a < s)

def sameEnd : Option ℤ → Option ℤ → Bool
  | none, none => true
  | some a, some b => decide (a = b)
  | none, some _ => false
  | some _, none => false

def sameWin (w w' : Win) : Bool := sameEnd w.a w'.a && sameEnd w.b w'.b && decide (w.k = w'.k)

def holds (w : Win) (y : ℤ) : Bool := above w.a y && upTo w.b y

/-! ### The search -/

/-- What the search sees: the keys, the probes without (`lo`) and with (`up`) the point, for a pivot its second half in `lo` and the
columns where it grew, and the short windows of `y` with their bands. -/
structure Look where
  find : Finder
  lo : ℤ → Run (Found × Option Tip)
  up : ℤ → Run (Found × Option Tip)
  half : Tip → ℤ → Run ℤ
  gain : Tip → Run (Option Jump)
  shorts : List (Win × List Band)

/-- Did the value at `j` grow? -/
def grewS (E : Look) (j : ℤ) : Run Bool := do
  tick
  let f ← E.lo j
  let f' ← E.up j
  return decide (f.1.value < f'.1.value)

/-- The key, if there is one and its value grew. -/
def testS (E : Look) (o : Option ℤ) : Run (Option ℤ) := do
  tick
  match o with
  | none => return none
  | some j =>
    let b ← grewS E j
    return if b then some j else none

/-- The first result. -/
def firstS {α : Type} (f : α → Run (Option ℤ)) : List α → Run (Option ℤ)
  | [] => do tick; return none
  | x :: l => do
    tick
    let o ← f x
    match o with
    | some j => return some j
    | none => firstS f l

/-- Test the first key of a band whose least winner is not below the first row of the band. -/
def bandS (E : Look) (b : Band) : Run (Option ℤ) := do
  let o ← E.find fun s => do
    tick
    if s < b.c0 then return false
    else
      let f ← E.up s
      return since b.r0 f.1.lo
  testS E o

/-- A short window that sees the threshold `i` and the column `q`. -/
def coverS (i q : ℤ) : List (Win × List Band) → Run (Option Win)
  | [] => do tick; return none
  | x :: l => do
    tick
    if since x.1.a i && upTo x.1.b q then return some x.1 else coverS i q l

/-- The first key after `b`. -/
def afterS (find : Finder) (b : ℤ) : Run (Option ℤ) := find fun s => do
  tick
  return decide (b < s)

/-- Is the pivot of the tip, on a best chain at `q`, on none at the key `s`, or `s` after its window? -/
def leftS (E : Look) (u : Tip) (q s : ℤ) : Run Bool := do
  tick
  if s ≤ q then return false
  else if upTo u.win.b s then
    let f ← E.lo s
    let h ← E.half u s
    return decide (u.W + h ≠ f.1.value)
  else return true

/-- The last key before the key `nx` (`none`: the last key). -/
def prevS (find : Finder) (nx : Option ℤ) : Run (Option ℤ) := find fun s => do
  tick
  let o ← afterS find s
  match o with
  | none => return true
  | some m =>
    match nx with
    | none => return false
    | some n => return decide (n ≤ m)

/-- The first key, from `q` on, at which the second half of the pivot can have grown. -/
def gainKeyS (find : Finder) (o : Option Jump) (q : ℤ) : Run (Option ℤ) := match o with
  | none => return none
  | some I => find fun s => do
    tick
    return decide (q ≤ s) && decide (I.first ≤ s)

/-- One step of the walk: stop, a key that grew, or the next key to look at. -/
inductive Next where
  | stop
  | hit (j : ℤ)
  | go (q : ℤ)

def goOn : Option ℤ → Next
  | none => .stop
  | some q => .go q

def stepS (E : Look) (y q : ℤ) : Run Next := do
  let f ← E.lo q
  if y ≤ f.1.lo then return .stop
  else
    let w ← coverS f.1.lo q E.shorts
    match w with
    | some w =>
      match w.b with
      | none => return .stop
      | some b =>
        let nx ← afterS E.find b
        return goOn nx
    | none =>
      match f.2 with
      | none => return .stop
      | some u =>
        let nx ← E.find (leftS E u q)
        let e ← prevS E.find nx
        let o ← E.gain u
        let t ← gainKeyS E.find o q
        let r ← firstS (testS E) [some q, e, t]
        match r with
        | some j => return .hit j
        | none => return goOn nx

def walkS (step : ℤ → Run Next) : ℕ → ℤ → Run (Option ℤ)
  | 0, _ => do tick; return none
  | k + 1, q => do
    tick
    let n ← step q
    match n with
    | .stop => return none
    | .hit j => return some j
    | .go q' => walkS step k q'

/-- A key at which the value grew, if there is one. -/
def searchS (E : Look) (fuel : ℕ) (y : ℤ) : Run (Option ℤ) := do
  let o ← firstS (fun x : Win × List Band => firstS (bandS E) x.2) E.shorts
  match o with
  | some j => return some j
  | none => walkS (stepS E y) fuel y

/-- The interval of the keys that grew, from one of them. -/
def finishS (E : Look) (o : Option ℤ) : Run (Option Jump) := do
  tick
  match o with
  | none => return none
  | some j =>
    let a ← E.find fun s => do
      tick
      if j ≤ s then return true else grewS E s
    let b ← E.find fun s => do
      tick
      if s ≤ j then return false
      else
        let x ← grewS E s
        return !x
    match a with
    | none => return none
    | some a => return some ⟨a, b⟩

end DynLIS.CubeOuter.O6
