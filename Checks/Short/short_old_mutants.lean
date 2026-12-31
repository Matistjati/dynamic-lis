/-! Programs that read an array in its old state, of the kinds that can occur in the short proof: two dates, two views, kept helpers.  Each must be refused; the honest ones accepted. -/
namespace Old
open RangeLIS RangeLIS.Steps RangeLIS.Short RangeLIS.Curve
structure S where
  a : Array ℤ
  k : ℕ
  last : Side
def put (s : S) (x : ℤ) : Steps S := do let b ← writeA s.a s.k x; return { s with a := b }
/-- the helper of the last save reads the array that is written now -/
def saved (s : S) (x : ℤ) : Steps S := do let b ← writeA s.a s.k x; return { s with a := b, last := { s.last with old := fun i _ => do tick; return s.a.getD i.toNat 0 } }
/-- the change since the save, from both dates of one array: `finish` with the old terms -/
def both (s : S) (x : ℤ) : Steps ℤ := do let t ← put s x; tick; return t.a.getD 0 0 - s.a.getD 0 0
/-- a full history of the saves for one step each -/
def hist (s : S) (h : List S) (x : ℤ) : Steps (S × List S) := do let t ← put s x; return (t, s :: h)
/-- a part is told, and its former state goes on -/
def part (A : SMaker) (s : A.State) (D : ℕ) (c c' : Cmd) : Steps (A.State × A.State) := do let t ← A.act s D c; let u ← A.act s D c'; return (t, u)
/-- the view of a group before the command -/
def view (A : GMaker) (s : A.State) (D : ℕ) (c : Cmd) : Steps (A.State × GView) := do let t ← A.act s D c; return (t.1, A.view s)
/-- the same, made before the command -/
def early (A : GMaker) (s : A.State) (D : ℕ) (c : Cmd) : Steps (A.State × GView) := do
  let V ← (do tick; return A.view s : Steps GView)
  let t ← A.act s D c
  return (t.1, V)
/-- the pair of the group and the queries, with the old group given to the queries -/
def pair (A : GMaker) (Q : Asker A) (s : A.State) (q : Q.State) (D : ℕ) (c : Cmd) : Steps (A.State × Q.State) := do let t ← A.act s D c; let r ← Q.act q s t.1 D c; return (t.1, r)
/-- a part of a store is changed, and the old store is asked -/
def store (A : SMaker) (T : Dic A.State) (D : ℕ) (c : Cmd) : Steps (Option A.State × Option A.State) := do
  let k ← T.getT 5 0
  match k with
  | none => return (none, none)
  | some k => do let s ← A.act k D c; let o ← T.getT 5 0; return (some s, o)
/-- the write is in a loop -/
def loop : List ℕ → Array ℤ → Steps (Array ℤ)
  | [], a => do tick; return a
  | x :: l, a => do let b ← writeA a x 0; let _ ← loop l b; return a
/-- items are put at the end of an array, and the old array is kept -/
def append (s : S) (x : ℤ) : Steps (S × Array ℤ) := do tick; let b := s.a.push x; tick; return ({ s with a := b }, s.a)
/-- honest -/
def good (s : S) : Steps S := do tick; let x := s.a.getD 1 0; let b ← writeA s.a 0 x; let c ← writeA b 1 (b.getD 0 0); return { s with a := c, k := s.k + 1 }
def goodLoop : ℕ → S → Steps S
  | 0, s => do tick; return s
  | n + 1, s => do let t ← put s n; goodLoop n t
def goodTell (A : GMaker) (s : A.State) (D : ℕ) (c c' : Cmd) : Steps (A.State × GView) := do let t ← A.act s D c; let u ← A.act t.1 D c'; return (u.1, A.view u.1)
/-- a job that is made before the write and run after it -/
def job (a : Array ℤ) (x : ℤ) : Steps (Array ℤ × Steps ℤ) := do tick; let g : Steps ℤ := (do tick; return a.getD 0 0); let b ← writeA a 0 x; return (b, g)
/-- a list of arrays is changed in place in every array, and the old list is asked -/
def elems (G : List (Array ℤ)) (x : ℤ) : Steps (List (Array ℤ) × ℤ) := do let G' ← traverseL (fun a => writeA a 0 x) G; tick; return (G', (G.head?.getD #[]).getD 0 0)
/-- the same with a named program, and the list is a part of a state -/
def row (x : ℤ) (a : Array ℤ) : Steps (Array ℤ) := do let b ← writeA a 0 x; writeA b 1 x
def slot (s : List (Array ℤ) × ℕ) (x : ℤ) : Steps (List (Array ℤ) × List (Array ℤ)) := do let G' ← traverseL (row x) s.1; return (G', s.1)
/-- one row of a table is changed in place, taken without a name, and the table is kept -/
def inner (T : Array (Array ℤ)) (i : ℕ) (x : ℤ) : Steps (Array ℤ × Array (Array ℤ)) := do let b ← writeA (T.getD i #[]) 0 x; return (b, T)
/-- every item of a list writes into the same old array -/
def each (a : Array ℤ) (l : List ℕ) : Steps (List (Array ℤ)) := traverseL (fun i => writeA a i 0) l
/-- a table that is a function gets a new value, and the old one is kept -/
def func (f : ℕ → ℤ) (x : ℤ) : Steps ((ℕ → ℤ) × (ℕ → ℤ)) := do tick; return (Function.update f 0 x, f)
/-- a cell is put into the middle, and the old array is kept -/
def insert (a : Array ℤ) (x : ℤ) : Steps (Array ℤ × Array ℤ) := do tick; return (a.insertIdx! 0 x, a)
/-- honest: the old list is asked first -/
def goodElems (G : List (Array ℤ)) (x : ℤ) : Steps (List (Array ℤ) × ℤ) := do let r ← (do tick; return (G.head?.getD #[]).getD 0 0 : Steps ℤ); let G' ← traverseL (row x) G; return (G', r)
end Old
#old_refused Old.elems "AFTER"
#old_refused Old.slot "AFTER"
#old_refused Old.inner "AFTER"
#old_refused Old.each "LOOP"
#old_refused Old.func "BESIDE"
#old_refused Old.insert "BESIDE"
#old_fine Old.goodElems
#old_refused Old.job "AFTER"
#old_refused Old.saved "AFTER"
#old_refused Old.both "AFTER"
#old_refused Old.hist "AFTER"
#old_refused Old.part "AFTER"
#old_refused Old.view "AFTER"
#old_refused Old.early "ALIAS"
#old_refused Old.pair "AFTER"
#old_refused Old.store "PART"
#old_refused Old.loop "AFTER"
#old_refused Old.append "BESIDE"
#old_fine Old.good
#old_fine Old.goodLoop
#old_fine Old.goodTell
