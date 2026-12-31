namespace Old
open RangeLIS RangeLIS.Steps RangeLIS.Curve RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp
structure S where
  a : Array ℕ
  k : ℕ
  f : ℕ → Steps ℕ
/-- `unseenCopy` of Checks/Curve/Charges.lean -/
def copy (a : Array ℕ) : Steps (Array ℕ × Array ℕ) := do let b ← writeA a 0 1; return (a, b)
/-- a copy of all cells for one step, kept in the new state: a full history for free -/
def history (s : S) (l : List (Array ℕ)) (x : ℕ) : Steps (S × List (Array ℕ)) := do let b ← writeA s.a s.k x; return ({ s with a := b }, s.a :: l)
/-- the function reads the old array -/
def closure (s : S) (x : ℕ) : Steps S := do let b ← writeA s.a s.k x; return { s with a := b, f := fun i => do tick; return s.a.getD i 0 }
/-- the same, made before the write -/
def early (s : S) (x : ℕ) : Steps S := do
  let g ← (do tick; return fun i => do tick; return s.a.getD i 0 : Steps (ℕ → Steps ℕ))
  let b ← writeA s.a s.k x
  return { s with a := b, f := g }
def put (s : S) (x : ℕ) : Steps S := do let b ← writeA s.a s.k x; return { s with a := b }
/-- undo without a log: the write is inside of another program -/
def undo (s : S) (x : ℕ) : Steps ℕ := do let t ← put s x; tick; return t.a.getD 0 0 + s.a.getD 0 0
def twice (F : S → Steps S) (s : S) : Steps S := do let t ← F s; let _ ← F s; return t
/-- a group that keeps its former state -/
def group (A : Maker) (q : Lent) (s : A.State) (D : ℕ) (c c' : Cmd A.Cap) : Steps (A.State × A.State) := do let t ← A.act q s D c; let u ← A.act q s D c'; return (t, u)
/-- the cells before the event, kept for later queries -/
def cells {T : Tools} {A A' : Maker} (D : ℕ) (v : PaperText.Below.Ev) (g : Gen) (s : GroupSt T A A') : Steps (GroupSt T A A' × (ℤ → Steps ℤ)) := do let s' ← genEventT D v g s; return (s', fun p => do let c ← s.kit.mark ⟨0, g.dom⟩ 0 p; return c.2)
/-- a change whose function sees the state that is written -/
def shared (s : S) (h : (ℕ → Steps ℕ) → S → Steps S) : Steps S := h (fun i => do tick; return s.a.getD i 0) s
/-- honest: read, write, go on with the new array -/
def good (s : S) : Steps S := do tick; let x := s.a.getD 1 0; let b ← writeA s.a 0 x; let c ← writeA b 1 (b.getD 0 0); return { s with a := c, k := s.k + 1 }
def goodLoop : ℕ → S → Steps S
  | 0, s => do tick; return s
  | n + 1, s => do let t ← put s n; goodLoop n t
/-- the write is in a loop, the array comes through a pattern -/
def loop : List ℕ → Array ℕ → Steps (Array ℕ)
  | [], a => do tick; return a
  | x :: l, a => do let b ← writeA a x 0; let _ ← loop l b; return a
/-- the former group stays in the table of the openings: a real case would be `Took` with the whole state -/
def whole {T : Tools} {A A' : Maker} (q : Lent) (D : ℕ) (v : PaperText.Below.Ev) (s : GroupSt T A A') : Steps (GroupSt T A A' × (Term → Bool)) := do let s' ← eventT q D v s; return (s', fun C => (s.kit.stand C).isEmpty)
/-- one group of a table is changed, and the old table is asked again -/
def table (A : Maker) (q : Lent) (K : RangeLIS.BelowHalf.Store.Table A.State) (D : ℕ) (c : Cmd A.Cap) : Steps (Option A.State × Option A.State) := do
  let k ← K.get 0
  match k with
  | none => return (none, none)
  | some k => do let s ← A.act q k D c; let o ← K.get 0; return (some s, o)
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
#old_refused Old.table "PART"
#old_refused Old.loop "AFTER"
#old_refused Old.whole "AFTER"
#old_refused Old.copy "AFTER"
#old_refused Old.history "AFTER"
#old_refused Old.closure "AFTER"
#old_refused Old.early "ALIAS"
#old_refused Old.undo "AFTER"
#old_refused Old.twice "AFTER"
#old_refused Old.group "AFTER"
#old_refused Old.cells "AFTER"
#old_refused Old.shared "SHARED"
#old_fine Old.good
#old_fine Old.goodLoop
