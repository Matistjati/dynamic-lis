/-! Programs with hidden work of the kinds that occur in the full solution.  Each must be refused, for its reason. -/
namespace Mut
open RangeLIS RangeLIS.Steps RangeLIS.Curve RangeLIS.Curve.Ind
structure Memo where
  f : ℤ → ℤ
  l : List ℕ
def ok (T : Tools) (s : T.log.St) (y : ℤ) : Steps ℕ := do tick; let L ← T.log.sees s y; lenL L
def okStore (a : Array ℤ) (l : List ℕ) : Steps Memo := do tick; return ⟨fun i => a.getD i.toNat 0, l⟩
/-- a list that is stored in a state is traversed -/
def walk (m : Memo) : Steps ℕ := do tick; return m.l.length
/-- the cell with the number i of a list, called one read -/
def nth (m : Memo) (i : ℕ) : Steps ℕ := do tick; return m.l.getD i 0
def nth' (m : Memo) (i : ℕ) : Steps (Option ℕ) := do tick; return m.l[i]?
/-- a stored function that works at each call -/
def store (l : List ℤ) : Steps Memo := do tick; return ⟨fun i => i + l.sum, []⟩
/-- a kit whose plain field searches -/
def lazyKit (l : List Fixed) (z : Fixed) (K : TermKit) : TermKit := { K with stay := fun _ γ _ => l.getD γ z }
/-- a function is wrapped once more in every round -/
def pile (f : ℤ → ℤ) : ℕ → (ℤ → ℤ) → Steps ℤ
  | 0, g => do tick; return g 0
  | n + 1, g => do tick; pile f n fun x => f (g x)
/-- an old version of a log is read without its price -/
def old (L : Little.Log ℕ) (s : ℕ) : Steps (Option ℕ) := do tick; return L.peek s
/-- the steps of a tool are dropped -/
def tool (T : Tools) (s : T.log.St) (y : ℤ) : Steps (List Gen) := do tick; return (T.log.sees s y).val
/-- the steps of a child are dropped -/
def child (A : Maker) (q : Lent) (s : A.State) (D : ℕ) (v : RangeLIS.PaperText.Below.Ev) : Steps A.State := do tick; return (A.act q s D (.event v)).val
/-- a sum over a finite set -/
def total (f : ℕ → ℕ) (n : ℕ) : Steps ℕ := do tick; return ∑ i ∈ Finset.range n, f i
/-- a value that is chosen, not computed -/
noncomputable def chosen (h : ∃ n : ℕ, 5 < n) : Steps ℕ := do tick; return h.choose
def found (h : ∃ n : ℕ, 5 < n) : Steps ℕ := do tick; return Nat.find h
noncomputable def sup (n : ℕ) : Steps ℕ := do tick; return sSup {k | k * k ≤ n}
/-- the specification of a leg is read as a value -/
def spec (Z : List WaveLIS.Point) (mk : ℤ → WaveLIS.Point) : Steps ℤ := do tick; return legFirst Z 0 mk 1 0 0
/-- a recursion that does not tick -/
def quiet : List ℕ → ℕ → Steps ℕ
  | [], n => return n
  | x :: L, n => quiet L (n + x)
/-- a cost that is written by hand -/
def hand (l : List ℕ) : Steps ℕ := ⟨l.length, 1⟩
/-- the filled form with a tool that reads without a price -/
def badLog : LogTool := { Logs.logTool with sees := fun s _ => do tick; return s.gens.toList.map fun _ => ⟨0, ⟨0, 0, 0, 0⟩, 0, []⟩ }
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
/-- the same inside of a record of programs, as a real mistake would look -/
structure Prog where
  State : Type
  act : State → ℤ → Steps State
  read : State → ℤ → ℤ → Steps ℤ
def wrapS : Prog := ⟨WSt, fun s _ => do tick; return { read := fun i z => do let v ← s.read i z; return v + 1, k := s.k + 1 }, fun s => s.read⟩
/-- a test of a whole list in a condition -/
def allBelow (l : List ℤ) (z : ℤ) : Steps Bool := do tick; return decide (∀ x ∈ l, x ≤ z)
/-- a number with 2^n digits after n steps, and one with n digits -/
def blow : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | n + 1, x => do tick; blow n (x * x)
def double : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | n + 1, x => do tick; double n (2 * x)
end Mut
#accepted Mut.ok Mut.okStore
#rejected Mut.walk "List.length is not charged" Mut.nth "List.getD is not charged" Mut.nth' "List.instGetElem?NatLtLength is not charged" Mut.store "List.sum is not charged" Mut.lazyKit "List.getD is not charged"
  Mut.pile "the recursion carries a PLAIN function" Mut.old "drops the steps of a computation" Mut.tool "drops the steps of a computation" Mut.child "drops the steps of a computation" Mut.total "is not charged"
  Mut.chosen "is not charged" Mut.found "is not charged" Mut.sup "is not charged" Mut.spec "calls a specification" Mut.quiet "recurses without a tick" Mut.hand "steps made by hand" Mut.badLog "List.map is not charged"
  Mut.wrapAct "GROWS in" Mut.wrapPlain "GROWS in" Mut.wrapLet "GROWS in" Mut.wrapMatch "WRAPS in" Mut.wrapPair "PAIRS in" Mut.wrapS "GROWS in" Mut.allBelow "is not charged" Mut.blow "NUMBER SQUARE" Mut.double "NUMBER DOUBLE"
#lines Mut.walk Mut.nth Mut.nth' Mut.store Mut.lazyKit Mut.pile Mut.old Mut.tool Mut.child Mut.total Mut.chosen Mut.found Mut.sup Mut.spec Mut.quiet Mut.hand Mut.badLog Mut.wrapAct Mut.wrapPlain Mut.wrapLet Mut.wrapMatch Mut.wrapPair Mut.wrapS Mut.allBelow Mut.blow Mut.double
