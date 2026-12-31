module

public import RangeLIS.BelowHalf.StoreUse
public import RangeLIS.BelowHalf.StoreArr
public meta import RangeLIS.BelowHalf.StoreUse
public meta import RangeLIS.BelowHalf.StoreArr

/-!
# Tests of the stores and searches of part 3 against a naive model

1. **The lazy store**: random initial data, random additions and assignments (also empty ones and ones that stick out), every value, minima, first
   and last places, and steps, against an array; and all pairs of changes on four places.
2. **Searches**: `runs`, `write`, `both`, `around`.
3. **Arrays with sharing**: random writes, all entries of all versions, steps.
4. **Wrong variants**, each of which must be noticed: a value is set below a tag without taking the tag into account; the minimum of a node is not
   changed with its tag; the last place instead of the first; the reader of minima is asked for the whole range; an edit that does not stop at covered
   ranges (steps).
Masks and the test for a change: `Tests/BelowMasks.lean`. Counters are printed, and a test fails if what it is about did not occur. At the end: the
exponents of the prices.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf.Store RangeLIS.Steps
open DynLIS.CubeBlock.K3 (mid first last)

namespace StoreTests

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

def range (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun i => l + (i : ℕ)

/-- Some number of steps. -/
def pay : ℕ → Steps Unit
  | 0 => return ()
  | k + 1 => do tick; pay k

def lowest (f : ℤ → ℤ) (l h : ℤ) : ℤ := ((range l h).map f).foldl min 1000000

def coldOf (κ : ℕ) (f : ℤ → ℤ) : Cold := ⟨fun i => do pay κ; return f i, fun l h => do pay κ; return if h < l then -999 else lowest f l h⟩

def firstOf (f : ℤ → ℤ) (l h c : ℤ) : Option ℤ := (range l h).find? fun i => f i ≤ c
def lastOf (f : ℤ → ℤ) (l h c : ℤ) : Option ℤ := (range l h).reverse.find? fun i => f i ≤ c

/-! ### Wrong variants of the tree -/

/-- `bug`: 1 tags forgotten when a value is set below, 2 minimum not raised with the tag, 3 covered ranges are split further. -/
def editX (bug : ℕ) (C : Cold) (set : Bool) (l h : ℤ) : ℕ → ℤ → ℤ → ℤ → Node → Steps Node
  | 0, c, a, b, t => do
    tick
    if h < a ∨ b ≤ l then return t else t.whole C set c a b
  | d + 1, c, a, b, t => do
    tick
    if h < a ∨ b ≤ l then return t
    else if l ≤ a ∧ b ≤ h + 1 ∧ (bug ≠ 3 ∨ b ≤ a + 1) then
      let r ← t.whole C set c a b
      return if bug = 2 ∧ !set then (match r with | .tag k m x y => .tag k (m - c) x y | r => r) else r
    else
      let c' := if set ∧ bug ≠ 1 then c - t.tagOf else c
      let x ← editX bug C set l h d c' a (mid a b) t.left
      let y ← editX bug C set l h d c' (mid a b) b t.right
      let u ← x.top C a (mid a b)
      let v ← y.top C (mid a b) b
      return .tag t.tagOf (t.tagOf + min u v) x y

def change (bug : ℕ) (C : Cold) (v : Vec) (set : Bool) (l h c : ℤ) : Steps Vec :=
  if bug = 0 ∨ 3 < bug then (if set then v.set C l h c else v.add C l h c) else do
    let t ← editX bug C set l h v.d c v.lo (v.hi + 1) v.t
    return ⟨v.lo, v.hi, v.d, t⟩

/-- 4: the last place instead of the first; 5: the reader of minima gets the whole range. -/
def findX (bug : ℕ) (C : Cold) (v : Vec) (l h c : ℤ) : Steps (Option ℤ) := if bug = 4 then v.lastLe C l h c else v.firstLe C l h c

def lowX (C : Cold) (l h : ℤ) : Node → ℤ → ℤ → Steps ℤ
  | .cold, a, b => do tick; C.least a (b - 1)
  | .flat v, _, _ => return v
  | .tag k m x y, a, b => do
    if l ≤ a ∧ b ≤ h + 1 then return m
    else if h < mid a b then return k + (← lowX C l h x a (mid a b))
    else if mid a b ≤ l then return k + (← lowX C l h y (mid a b) b)
    else return k + min (← lowX C l h x a (mid a b)) (← lowX C l h y (mid a b) b)

/-- Is everything as in the model `f` on `lo … hi`? Returns values right, minima right, places right, steps within the bounds. -/
def compare (bug κ : ℕ) (C : Cold) (v : Vec) (f : ℤ → ℤ) (ivs : List (ℤ × ℤ)) : Bool × Bool × Bool × Bool := Id.run do
  let mut r := (true, true, true, true)
  for i in range v.lo v.hi do
    let q := v.get C i
    r := (r.1 && q.val == f i, r.2.1, r.2.2.1, r.2.2.2 && q.cost ≤ v.d + 2 + κ)
  for (l, h) in ivs do
    if l ≤ h then
      let q := if bug = 5 then lowX C l h v.t v.lo (v.hi + 1) else v.least C l h
      let m := lowest f l h
      r := (r.1, r.2.1 && q.val == m, r.2.2.1, r.2.2.2 && q.cost ≤ (4 * v.d + 5) * (κ + 1))
      for c in [m - 1, m, m + 1] do
        r := (r.1, r.2.1, r.2.2.1 && (findX bug C v l h c).val == firstOf f l h c && (v.lastLe C l h c).val == lastOf f l h c, r.2.2.2)
  return r

/-- Random changes; the number of steps after which the first difference was seen, for values, minima, places, steps. -/
def session (bug : ℕ) (n s m : ℕ) : IO (Array ℕ × ℕ) := do
  let κ := s % 4
  let lo : ℤ := (rnd s % 9 : ℕ) - 6
  let hi := lo + (n : ℤ) - 1
  let init := (List.range n).toArray.map fun i => ((rnd (s * 31 + i) % 5 : ℕ) : ℤ)
  let f0 := fun i : ℤ => init.getD (i - lo).toNat 0
  let C := coldOf κ f0
  let mut v := (Vec.start lo hi).val
  need ((Vec.start lo hi).cost ≤ v.d && v.d ≤ DynLIS.CubeOuter.lg n + 1) "start"
  let mut A := init; let mut bad := #[0, 0, 0, 0]; let mut deep := 0
  for t in [0:m] do
    let r := fun k => rnd (s * 1009 + 7 * t + k)
    let l := lo - 1 + (r 0 % (n + 2) : ℕ); let h := l - 1 + (r 1 % (n + 1) : ℕ)
    let set := r 2 % 3 == 0; let c : ℤ := (r 3 % 7 : ℕ) - 3
    let w := change bug C v set l h c
    v := w.val
    A := A.mapIdx fun i x => if l ≤ lo + (i : ℕ) ∧ lo + (i : ℕ) ≤ h then (if set then c else x + c) else x
    let B := A
    let ivs := (List.range 6).map fun k => let l := lo + (r (10 + k) % n : ℕ); (l, min hi (l + (r (20 + k) % n : ℕ)))
    let q := compare bug κ C v (fun i => B.getD (i - lo).toNat 0) ivs
    let ok := #[q.1, q.2.1, q.2.2.1, q.2.2.2 && w.cost ≤ (4 * v.d + 1) * (2 * κ + 1)]
    for k in [0:4] do if !ok[k]! && bad[k]! == 0 then bad := bad.set! k (t + 1)
    if v.t.tagOf ≠ 0 then deep := deep + 1
  return (bad, deep)

#eval show IO Unit from do
  let mut deep := 0; let mut sessions := 0
  for n in [1, 2, 3, 5, 8, 13, 40, 100] do
    for s in [1:20] do
      let r ← session 0 n (s * 100 + n) 40
      need (r.1 == #[0, 0, 0, 0]) s!"store n={n} s={s} {r.1}"
      sessions := sessions + 1; deep := deep + r.2
  IO.println s!"store: {sessions} sessions, tag at the root {deep} times"
  need (1000 ≤ deep) "no tags"
  for (bug, k) in [(1, 0), (2, 1), (3, 3), (4, 2), (5, 1)] do
    let mut seen := 0
    for s in [1:20] do
      let r ← session bug (if bug = 3 then 500 else 40) (s * 101 + 7) 40
      if r.1[k]! ≠ 0 then seen := seen + 1
      if bug = 3 then need (r.1[0]! == 0) "bug 3 changes only the steps"
    IO.println s!"wrong variant {bug}: noticed in {seen} of 19 sessions"
    need (10 ≤ seen) "wrong variant not noticed"

-- All pairs of changes of four places.
#eval show IO Unit from do
  let f0 := fun i : ℤ => if i = 2 then 0 else i
  let C := coldOf 1 f0
  let mut cases := 0
  let ops := (range 0 3).flatMap fun l => (range (l - 1) 3).flatMap fun h => [(true, l, h, (1 : ℤ)), (false, l, h, 1), (false, l, h, -1)]
  let all := (range 0 3).flatMap fun l => (range l 3).map fun h => (l, h)
  let act := fun (f : ℤ → ℤ) (o : Bool × ℤ × ℤ × ℤ) (i : ℤ) => if o.2.1 ≤ i ∧ i ≤ o.2.2.1 then (if o.1 then o.2.2.2 else f i + o.2.2.2) else f i
  for x in ops do
    for y in ops do
      let v := (Vec.start 0 3).val
      let v := (change 0 C v x.1 x.2.1 x.2.2.1 x.2.2.2).val
      let v' := (change 0 C v y.1 y.2.1 y.2.2.1 y.2.2.2).val
      need (compare 0 1 C v (act f0 x) all == (true, true, true, true) && compare 0 1 C v' (act (act f0 x) y) all == (true, true, true, true)) "pair"
      cases := cases + 1
  IO.println s!"store: all {cases} pairs of changes"

/-! ### Searches -/

#eval show IO Unit from do
  let mut many := 0
  for s in [1:60] do
    let n := 1 + rnd s % 30
    let up := s % 2 == 0
    let vals := Id.run do
      let mut a : Array ℤ := #[]; let mut x : ℤ := 0
      for i in [0:n] do
        if rnd (s * 77 + i) % 4 == 0 then x := if up then x + 1 + (rnd (s + i) % 3 : ℕ) else x - 1 - (rnd (s + i) % 3 : ℕ)
        a := a.push x
      return a
    let g := fun i : ℤ => (do tick; return vals.getD (i + 3).toNat 0 : Steps ℤ)
    let hi : ℤ := n - 4
    let r := runs g hi (-3)
    let k := vals.toList.eraseDups.length
    need (r.val.length == k && (r.val.flatMap fun (x : ℤ × ℤ × ℤ) => (range x.1 x.2.1).map fun i => (i, x.2.2)) == (range (-3) hi).map fun i => (i, (g i).val)) "runs"
    need (r.cost ≤ (k + 1) * (3 * (DynLIS.CubeOuter.lg n + 1))) s!"runs cost {r.cost} {k} {n}"
    if 3 ≤ k then many := many + 1
    let C := coldOf 0 fun i => i
    let v := (((Vec.start (-5) (n + 5)).val.add C (-5) 3 7).val)
    let l : ℤ := -3 + (rnd (s + 5) % 5 : ℕ)
    let w := (write C v l hi g).val
    need ((range (-5) (n + 5)).all fun i => (w.get C i).val == if l ≤ i ∧ i ≤ hi then (g i).val else (v.get C i).val) "write"
  need (20 ≤ many) "few values"
  IO.println s!"runs and write: 59 cases, {many} with three values or more"
  for lo in range (-3) 3 do
    for hi in range (lo - 1) 4 do
      for x in range lo (hi + 1) do
        for y in range (lo - 1) hi do
          need ((both lo hi (fun i => return decide (x ≤ i)) fun i => return decide (i ≤ y)).val == (x, y)) "both"
          if x ≤ y then
            for m in range x y do need ((around lo hi m fun i => return decide (x ≤ i ∧ i ≤ y)).val == (x, y)) "around"

/-! ### Arrays -/

#eval show IO Unit from do
  let mut reads := 0
  for n in ([1, 2, 3, 7, 20] : List ℕ) do
    for s in [1:6] do
      let lo : ℤ := (rnd s % 9 : ℕ) - 6
      let mut T := (Table.start (α := String) lo (lo + (n : ℤ) - 1)).val
      let mut A : Array (Option String) := Array.replicate n none
      let mut old := #[(T, A)]
      for t in [0:12] do
        let i : ℕ := rnd (s * 100 + t) % n
        let w := T.put (lo + (i : ℤ)) s!"{t}"
        need (w.cost ≤ DynLIS.CubeOuter.lg n + 2) "put cost"
        T := w.val; A := A.setIfInBounds i (some s!"{t}"); old := old.push (T, A)
      for q in old do
        for i in [0:n] do
          let g := q.1.get (lo + (i : ℤ))
          need (g.val == q.2.getD i none && g.cost ≤ DynLIS.CubeOuter.lg n + 2) "get"
          reads := reads + 1
  IO.println s!"arrays: {reads} readings of old and new versions"

/-! ### Prices -/

#eval IO.println s!"exponents: store {vecGood.1.e}, arrays {tableGood.1.e}, searches {findGood.1.e}, write {writeGood.1.e}, gains {gainsGood.1.e}, masks {maskGood.1.e}, clips {clipGood.1.e}"

#eval IO.println "BELOW Stores OK"

end StoreTests
