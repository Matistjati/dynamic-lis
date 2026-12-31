import Tests.Short.BottomCostTest

/-!
# Mutants of the bottom unit that do polynomially more work

They give right answers.  Each must be refused by the bound of `BottomCostTest.lean` at two sizes (`pile`: for two lengths of the life), with an excess that grows; else this file does not compile.

| mutant | extra work |
|---|---|
| `each` | the legs are computed anew for each source: `p` structures of static scores |
| `table` | all entries of all legs are written down after an event: `p n` reads |
| `pile` | the rectangles of older saves are never thrown away |
| `resave` | the unit is built anew at each save |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom.CostTest

open Steps
open RangeLIS.Short.LegRects (legRectsT)

def more (w : BSt → Cmd → Steps Unit) (s : Option BSt) (c : Cmd) : Steps (Option BSt) := do
  let r ← actT s c
  let _ ← (match r with
    | some t => w t c
    | none => return ())
  return r

/-- The legs of each source alone. -/
def eachT (s : BSt) : List PaperText.Below.Pt → Steps Unit
  | [] => return ()
  | v :: l => do
    let _ ← legRectsT s.Z [v] s.G.I.a s.G.I.b s.G.I.d s.G.I.e 0
    eachT s l

/-- All entries of a leg from the height `z` on. -/
def tableT (s : BSt) (i : ℤ) : ℕ → Steps Unit
  | 0 => return ()
  | k + 1 => do
    let _ ← s.steepRead s.cur.1 i (s.G.I.e - k)
    tableT s i k

def each := more fun s c => match c with | .event _ => eachT s s.G.src | _ => return ()
def table := more fun s c => match c with | .event _ => (List.range s.p).forM fun i => tableT s (s.G.i₀ + i) (s.G.I.e - s.G.I.d).toNat | _ => return ()
/-- At a save the old rectangles stay in the list, with the value zero: right answers, but a list that only grows. -/
def pile (s : Option BSt) (c : Cmd) : Steps (Option BSt) := do
  let r ← actT s c
  return (match c, s with
    | .renew, some s => r.map fun t => { t with old := (t.old.1, t.old.2 ++ s.old.2.map fun x => (x.1, 0)) }
    | _, _ => r)
def resave := more fun s c => match c with | .renew => do { let _ ← birthT { s.G with Z := s.Z }; return () } | _ => return ()

def refuse (name : String) (act : Option BSt → Cmd → Steps (Option BSt)) (x y : ℕ × ℕ) (len len' : ℕ) : IO Unit := do
  let q := bill act x.1 x.2 len
  let q' := bill act y.1 y.2 len'
  IO.println s!"{name}: {q}, {q'}"
  if q.getD 1 0 = 0 ∨ q'.getD 1 0 = 0 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * q'.getD 2 0 < 3 * q.getD 2 0 then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

#eval refuse "each" each (32, 16) (64, 32) 4 4
#eval refuse "table" table (128, 64) (256, 128) 1 1
#eval refuse "pile" pile (16, 8) (16, 8) 40 80
#eval refuse "resave" resave (32, 8) (64, 16) 4 4

end RangeLIS.Short.Bottom.CostTest
