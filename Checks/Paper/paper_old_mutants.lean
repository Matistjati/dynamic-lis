/-! Programs that read an array in its old state, of the kinds that can occur in the programs of paper 1. Each must be refused; the honest ones accepted.
The first eleven are those of short_old_mutants.lean, with an array or a small record of programs in place of the makers of the short proof. -/
namespace Old
open RangeLIS RangeLIS.Steps
structure S where
  a : Array ℤ
  k : ℕ
  last : ℤ → Steps ℤ
/-- a part with a state, as `Scores`, `Dict`, `Ops` -/
structure Mk where
  State : Type
  act : State → ℤ → Steps State
  ask : State → ℤ → Steps ℤ
  view : State → ℤ → Steps ℤ
def put (s : S) (x : ℤ) : Steps S := do let b ← writeA s.a s.k x; return { s with a := b }
/-- a job that is made before the write and run after it -/
def job (a : Array ℤ) (x : ℤ) : Steps (Array ℤ × Steps ℤ) := do tick; let g : Steps ℤ := (do tick; return a.getD 0 0); let b ← writeA a 0 x; return (b, g)
/-- a stored function reads the array that is written now -/
def saved (s : S) (x : ℤ) : Steps S := do let b ← writeA s.a s.k x; return { s with a := b, last := fun i => do tick; return s.a.getD i.toNat 0 }
/-- the change of an array, from both dates -/
def both (s : S) (x : ℤ) : Steps ℤ := do let t ← put s x; tick; return t.a.getD 0 0 - s.a.getD 0 0
/-- all old states, one step each -/
def hist (s : S) (h : List S) (x : ℤ) : Steps (S × List S) := do let t ← put s x; return (t, s :: h)
/-- a part acts twice, from the same state -/
def part (A : Mk) (s : A.State) (x y : ℤ) : Steps (A.State × A.State) := do let t ← A.act s x; let u ← A.act s y; return (t, u)
/-- the view of a part before the change -/
def view (A : Mk) (s : A.State) (x : ℤ) : Steps (A.State × (ℤ → Steps ℤ)) := do let t ← A.act s x; return (t, A.view s)
/-- the same, made before the change -/
def early (A : Mk) (s : A.State) (x : ℤ) : Steps (A.State × (ℤ → Steps ℤ)) := do
  let V ← (do tick; return A.view s : Steps (ℤ → Steps ℤ))
  let t ← A.act s x
  return (t, V)
/-- two parts, and the second one is given the old state of the first -/
def pair (A : Mk) (q : A.State → A.State → Steps ℤ) (s : A.State) (x : ℤ) : Steps (A.State × ℤ) := do let t ← A.act s x; let r ← q s t; return (t, r)
/-- a cell of a store is changed, and the store is asked again -/
def store (A : Mk) (T : Array (Option A.State)) (x : ℤ) : Steps (Option A.State × Option A.State) := do
  tick
  match T[5]! with
  | none => return (none, none)
  | some k => do let s ← A.act k x; tick; return (some s, T[5]!)
/-- the write is in a loop -/
def loop : List ℕ → Array ℤ → Steps (Array ℤ)
  | [], a => do tick; return a
  | x :: l, a => do let b ← writeA a x 0; let _ ← loop l b; return a
/-- items are put at the end of an array, and the old array is kept -/
def append (s : S) (x : ℤ) : Steps (S × Array ℤ) := do tick; let b := s.a.push x; tick; return ({ s with a := b }, s.a)
/-- as `loopT`: the root of a tree of tails is replaced, and the next block asks the array of the roots as it was -/
def tails (A : Mk) (tl : Array A.State) [Inhabited A.State] (k : ℕ) (t : A.State) : Steps (Array A.State × ℤ) := do let tl' ← writeA tl k t; let r ← A.ask tl[k]! 0; return (tl', r)
/-- as `innerW`: an event goes into the log, and the first event is taken from the log before -/
def ring (l : PaperText.Cube.Ring ℤ) (x : ℤ) : Steps (PaperText.Cube.Ring ℤ × Option (ℤ × PaperText.Cube.Ring ℤ)) := do let l' ← l.push x; return (l', l.pop?)
/-- as `localS` with the program of `externalS`: a copy, a list of arrays, is changed in place in every array, and the old copy is asked -/
def copy (G : List (Array ℤ)) (x : ℤ) : Steps (List (Array ℤ) × ℤ) := do let G' ← traverseL (fun a => writeA a 0 x) G; tick; return (G', (G.head?.getD #[]).getD 0 0)
/-- the same with a named program, and the copy is a part of a slot -/
def row (x : ℤ) (a : Array ℤ) : Steps (Array ℤ) := do let b ← writeA a 0 x; writeA b 1 x
def slot (s : List (Array ℤ) × ℕ) (x : ℤ) : Steps (List (Array ℤ) × List (Array ℤ)) := do let G' ← traverseL (row x) s.1; return (G', s.1)
/-- one row of a table is changed in place, taken without a name, and the table is kept -/
def inner (T : Array (Array ℤ)) (i : ℕ) (x : ℤ) : Steps (Array ℤ × Array (Array ℤ)) := do let b ← writeA (T.getD i #[]) 0 x; return (b, T)
/-- every item of a list writes into the same old array -/
def each (a : Array ℤ) (l : List ℕ) : Steps (List (Array ℤ)) := traverseL (fun i => writeA a i 0) l
/-- work that is paid in parts reads an array that is written in place meanwhile -/
def later (a : Array ℤ) (x : ℤ) : Steps (Array ℤ × Corridor.Later ℤ) := do
  tick
  let d := Corridor.Later.defer (do tick; return a.getD 0 0 : Steps ℤ)
  let b ← writeA a 0 x
  return (b, d)
/-- a table that is a function gets a new value, and the old one is kept -/
def func (f : ℕ → ℤ) (x : ℤ) : Steps ((ℕ → ℤ) × (ℕ → ℤ)) := do tick; return (Function.update f 0 x, f)
/-- a cell is put into the middle, and the old array is kept -/
def insert (a : Array ℤ) (x : ℤ) : Steps (Array ℤ × Array ℤ) := do tick; return (a.insertIdx! 0 x, a)
/-- honest -/
def good (s : S) : Steps S := do tick; let x := s.a.getD 1 0; let b ← writeA s.a 0 x; let c ← writeA b 1 (b.getD 0 0); return { s with a := c, k := s.k + 1 }
def goodLoop : ℕ → S → Steps S
  | 0, s => do tick; return s
  | n + 1, s => do let t ← put s n; goodLoop n t
def goodTell (A : Mk) (s : A.State) (x y : ℤ) : Steps (A.State × ℤ) := do let t ← A.act s x; let u ← A.act t y; let r ← A.ask u 0; return (u, r)
/-- as `externalS`: the old copy is asked first -/
def goodCopy (G : List (Array ℤ)) (x : ℤ) : Steps (List (Array ℤ) × ℤ) := do let r ← (do tick; return (G.head?.getD #[]).getD 0 0 : Steps ℤ); let G' ← traverseL (row x) G; return (G', r)
end Old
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
#old_refused Old.tails "AFTER"
#old_refused Old.ring "AFTER"
#old_refused Old.copy "AFTER"
#old_refused Old.slot "AFTER"
#old_refused Old.inner "AFTER"
#old_refused Old.each "LOOP"
#old_refused Old.later "AFTER"
#old_refused Old.func "BESIDE"
#old_refused Old.insert "BESIDE"
#old_fine Old.good
#old_fine Old.goodLoop
#old_fine Old.goodTell
#old_fine Old.goodCopy
