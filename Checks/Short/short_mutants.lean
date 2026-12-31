/-! Programs with hidden work of the kinds that can occur in the short proof.  Each must be refused, for its reason; the two honest ones must be accepted. -/
namespace ShortMut
open RangeLIS RangeLIS.Steps RangeLIS.Short RangeLIS.Curve
/-- honest: a view is asked, the list is passed -/
def ok (V : GView) (z : ℤ) : Steps ℕ := do let l ← V.ends z; lenL l
def okSide (s : Side) (i z : ℤ) : Steps ℤ := do let a ← s.old i z; let b ← s.new i z; return b - a
/-- the names of a view are searched, but not paid -/
def seek (l : List ℕ) (j : ℕ) : Steps Bool := do tick; return l.contains j
/-- the number of the sources is computed at each read -/
def srcLen (G : Given) : Steps ℕ := do tick; return G.src.length
def pick (l : List TermView) (j : ℕ) : Steps (Option TermView) := do tick; return l[j]?
/-- the points are filtered beside one tick -/
def sift (G : Given) (h : ℤ) : Steps (List PaperText.Below.Pt) := do tick; return G.Z.filter fun c => decide (c.2 ≤ h)
/-- a view whose lists are made without a price -/
def freeView (V : GView) (l : List ℕ) : GView := { V with ends := fun z => return l.filter fun j => decide ((j : ℤ) ≤ z) }
/-- a side whose reads walk through a list -/
def slowSide (s : Side) (l : List ℤ) : Side := { s with old := fun i _ => do tick; return l.getD i.toNat 0 }
/-- the steps of a helper are dropped -/
def freeAsk (s : Side) (l : List Box) : Steps (List (Option ℤ)) := do tick; return (s.diff.test l).val
def freeAct (A : SMaker) (s : A.State) (D : ℕ) (c : Cmd) : Steps A.State := do tick; return (A.act s D c).val
/-- a function is wrapped once more in every round -/
def pile : ℕ → (ℤ → ℤ) → Steps ℤ
  | 0, g => do tick; return g 0
  | n + 1, g => do tick; pile n fun x => g (x + 1)
/-- a recursion that does not tick -/
def quiet : List TermView → ℕ → Steps ℕ
  | [], n => return n
  | _ :: L, n => quiet L (n + 1)
/-- a fold and a clock of the statements are run as programs -/
def foldS (l : List (ℕ × Cmd)) : Steps ℕ := do tick; return l.foldl (fun n _ => n + 1) 0
def hand (l : List ℕ) : Steps ℕ := ⟨l.length, 1⟩
def copy (a : Array ℤ) : Steps (List ℤ) := do tick; return a.toList
/-- the counted reader of a state is wrapped once more at each event, and the layers have no step -/
structure WSt where
  read : ℤ → ℤ → Steps ℤ
  k : ℕ
def wrapAct (s : WSt) : Steps WSt := do tick; return { read := fun i z => do let v ← s.read i z; return v + 1, k := s.k + 1 }
/-- the same with a plain function, and with a function in a pair -/
structure PSt where
  f : ℤ → ℤ
def wrapPlain (s : PSt) : Steps PSt := do tick; return ⟨fun x => s.f x + 1⟩
/-- behind a `let`, and taken out by a `match` -/
def wrapLet (s : PSt) : Steps PSt := do tick; let g := s.f; let h := fun x => g x + 1; return ⟨h⟩
def wrapMatch (s : PSt) : Steps PSt := do tick; match s with | ⟨g⟩ => return ⟨fun x => g x + 1⟩
def wrapPair (s : (ℤ → ℤ) × ℕ) : Steps ((ℤ → ℤ) × ℕ) := do tick; return (fun x => s.1 x + 1, s.2 + 1)
/-- the same inside of a part of the contract, as a real mistake would look -/
def wrapS : SMaker := ⟨WSt, fun _ => return ⟨fun _ _ => return 0, 0⟩, fun s _ _ => do tick; return { read := fun i z => do let v ← s.read i z; return v + 1, k := s.k + 1 }, fun s => ⟨s.read, s.read, calmScreen, fun _ => return none⟩⟩
/-- a test of a whole list in a condition -/
def allBelow (l : List ℤ) (z : ℤ) : Steps Bool := do tick; return decide (∀ x ∈ l, x ≤ z)
/-- a number with 2^n digits after n steps, and one with n digits -/
def blow : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | n + 1, x => do tick; blow n (x * x)
def double : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | n + 1, x => do tick; double n (2 * x)
end ShortMut
#accepted ShortMut.ok ShortMut.okSide
#rejected ShortMut.seek "is not charged" ShortMut.srcLen "List.length is not charged" ShortMut.pick "List.instGetElem?NatLtLength is not charged" ShortMut.sift "List.filter is not charged"
  ShortMut.freeView "List.filter is not charged" ShortMut.slowSide "List.getD is not charged" ShortMut.freeAsk "drops the steps of a computation" ShortMut.freeAct "drops the steps of a computation"
  ShortMut.pile "the recursion carries a PLAIN function" ShortMut.quiet "recurses without a tick" ShortMut.foldS "List.foldl is not charged" ShortMut.hand "steps made by hand" ShortMut.copy "Array.toList is not charged"
  ShortMut.wrapAct "GROWS in" ShortMut.wrapPlain "GROWS in" ShortMut.wrapLet "GROWS in" ShortMut.wrapMatch "WRAPS in" ShortMut.wrapPair "PAIRS in" ShortMut.wrapS "GROWS in" ShortMut.allBelow "is not charged" ShortMut.blow "NUMBER SQUARE" ShortMut.double "NUMBER DOUBLE"
#lines ShortMut.seek ShortMut.srcLen ShortMut.pick ShortMut.sift ShortMut.freeView ShortMut.slowSide ShortMut.freeAsk ShortMut.freeAct ShortMut.pile ShortMut.quiet ShortMut.foldS ShortMut.hand ShortMut.copy ShortMut.wrapAct ShortMut.wrapPlain ShortMut.wrapLet ShortMut.wrapMatch ShortMut.wrapPair ShortMut.wrapS ShortMut.allBelow ShortMut.blow ShortMut.double
