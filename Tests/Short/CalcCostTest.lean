import Tests.Short.CalcTest

/-!
# A cost check of the paths of thm:calc that can fail

Counted runs of the real `waysT` (all paths of an ordered list of pairs through `t` groups) with group programs that have the prices of their contracts: one step for each question and one for each run that it brings (`dear`).  The answers come from tables made by brute force.
**The bound** (`waysB`) is made from the lines of the program.  On the depth `l` there are at most `min (2^l) N` middle pairs.  The intervals of the pairs at a cut lie one after the other (eq:bracket), so a place where the change of a profile jumps is in at most one of them: the runs of `P` pairs are at most `P + J`, `J` the number of places where any name has a jump at this cut.  `J` is counted by brute force.
Every number before `P` is the number of passes over the list in the program text.

| mutant | extra work |
|---|---|
| `alone` | each pair is asked by itself: `N` times through all groups |
| `wide` | the pairs of one depth do not know their solved neighbours, so each one brings all runs of all profiles |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul.CostTest

open Steps Test
open RangeLIS.Curve (Screen Box Piece)
open Toy (leg ints exactTest)

def pay (n : ℕ) : Steps Unit := match n with
  | 0 => return ()
  | n + 1 => ⟨(), n + 1⟩

/-! ### An instance -/

/-- Tables of all profiles at the save and now. -/
structure Case where
  I : Inst
  k : ℕ
  /-- for each cut the places where the change of a name jumps -/
  J : Array ℕ
  /-- the same, only for the names that begin at this cut -/
  J' : Array ℕ
  p : ℕ

/-- `n` slots and heights, `t` equal groups, `p` sources, `k` points that are gone. -/
def caseN (n t p k : ℕ) : Case :=
  let Z : List PaperText.Below.Pt := (List.range n).map fun i : ℕ => (((i + 1 : ℕ) : ℤ), ((i * 5 % n + 1 : ℕ) : ℤ))
  let Z' := (Z.zipIdx.filter fun x => ¬ (x.2 % (n / k) = 1)).map Prod.fst
  let src := (List.range p).map fun i : ℕ => (((n - i * (n / p) : ℕ) : ℤ), ((i * (n / p) : ℕ) : ℤ))
  let cs := (List.range (t + 1)).map fun f : ℕ => ((f * (n / t) : ℕ) : ℤ)
  let fsts : List ℤ := (p : ℤ) :: cs.tail.map fun c => ((src.findIdx fun v => decide (v.1 ≤ c) : ℕ) : ℤ)
  let C : CalcData := ⟨t, cs.toArray, fsts.toArray, p - 1⟩
  let tab := fun (Z : List PaperText.Below.Pt) => ((List.range (t + 1)).map fun f => mkTab (C.fst f) C.i₁ 0 n fun i z => leg n Z (cs.getD f 0) (src.getD i.toNat (0, 0)) z).toArray
  let tabT := fun (Z : List PaperText.Below.Pt) => ((List.range (t + 1)).map fun f => mkTab 0 n 0 n (Toy.tr n Z (cs.getD (f - 1) 0) (cs.getD f 0))).toArray
  let (F0, F1, T1) := (tab Z, tab Z', tabT Z')
  let I : Inst := ⟨n, C, 0, n, fun b f => ((if b then F1 else F0).getD f ⟨0, -1, 0, -1, #[]⟩).at_, fun _ f => (T1.getD f ⟨0, -1, 0, -1, #[]⟩).at_⟩
  let jumps := fun (f : ℕ) (names : List ℤ) => ((List.range n).filter fun z : ℕ => names.any fun i => I.gap f i z ≠ I.gap f i (z + 1)).length
  let names := fun f : ℕ => ints (C.fst f) C.i₁
  ⟨I, Z.length - Z'.length, ((List.range (t + 1)).map fun f => jumps f (names f)).toArray,
    ((List.range (t + 1)).map fun f => jumps f ((names f).filter fun i => decide (f = 0 ∨ i < C.fst (f - 1)))).toArray, p⟩

/-- The group programs with prices, without a check of the questions. -/
def dear (I : Inst) : Trio Unit where
  points Y qs := do
    let _ ← pay (1 + qs.length + (qs.map fun q => q.runs.length).sum)
    return qs.map fun q => ⟨q.i, q.z₁, I.site Y.f q.i q.z₁, I.F true Y.f q.i q.z₁, none⟩
  boxes Y qs := do
    let _ ← pay (1 + qs.length)
    return qs.map fun q => exactTest (I.gap Y.f) q.B
  intervals Y qs := do
    let _ ← pay (1 + qs.length + (qs.map fun q => q.runs.length).sum)
    return qs.map fun q => runsB (I.gap Y.f q.i) q.z₁ q.z₂

/-- The changes at the first cut, one step for each question. -/
def enters (I : Inst) (f : ℕ) : Screen :=
  ⟨fun L => do let _ ← pay (L.length + 1); return L.map fun x => I.gap f x.1 x.2, fun L => do let _ ← pay (L.length + 1); return L.map (exactTest (I.gap f))⟩
def envC (c : Case) (dep : ℕ) : Env Unit := ⟨dear c.I, c.I.n, c.I.C, 0, c.I.e, noDesk, ⟨fun _ => idleG.view (), fun f => { idleSide with diff := enters c.I f }⟩, c.k, dep⟩

/-! ### The bound -/

def lg (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- `enterT`: the list is read and written 3 times.  Below the first depth a part is asked only if it has a jump in it, so there are at most `2 J` parts (`J`: only the names that begin here) on each of the `lg n` depths; a part costs two questions, two lists and one turn, and is joined. The parts of the first depth are paid in `roundB`: a name begins at one cut only. -/
def enterB (n dep P J : ℕ) : ℕ := 3 * P + 3 + lg n * (2 * J * 10) + 4 * dep + 1

/-- `roundT` for `P` pairs. -/
def roundB (c : Case) (dep P : ℕ) : ℕ :=
  let t := c.I.C.t
  let run := fun f => P + c.J.getD f 0
  ((List.range (t + 1)).map fun f => enterB c.I.n dep P (c.J'.getD f 0)).sum + 10 * P +                          -- the names that begin at a cut
  ((List.range t).map fun f => (1 + P + run f) + 4 * P + 4 + ((1 + P + run f) + 5 * P + 5)).sum + -- there and back
  1 + (P + 1) + (P * (t + 2) + 1) + 2 * (P + 1)

/-- `waysT` for `N` pairs: on the depth `l` at most `2^l` gaps with together `N - (2^l - 1)` pairs; each gap is cut, the lists go through five passes, and the answers are joined. -/
def waysB (c : Case) (dep N : ℕ) : ℕ := N + 2 + ((List.range (dep + 3)).map fun l =>
  let left := N - (2 ^ l - 1)
  if left = 0 then 12 else roundB c dep (min (2 ^ l) left) + 2 * left + 14 * min (2 ^ l) (2 * left) + 12).sum

/-! ### Runs -/

/-- `N` ordered pairs. -/
def pairsN (c : Case) (N : ℕ) : List (ℤ × ℤ) := (List.range N).map fun j => (((j * c.p / N : ℕ) : ℤ), ((j * c.I.n / N : ℕ) : ℤ))

abbrev Prog := Env Unit → List (ℤ × ℤ) → Steps Unit
def right : Prog := fun E ps => do
  let _ ← waysT E ps
  return ()

/-- Cost, bound, and the jumps at all cuts together. -/
def costs (w : Prog) (n t p k N : ℕ) : ℕ × ℕ × ℕ :=
  let c := caseN n t p k
  ((w (envC c (lg n + 1)) (pairsN c N)).cost, waysB c (lg n + 1) N, c.J.toList.sum)

def accept (l : List (ℕ × ℕ × ℕ)) : IO Unit := do
  for x in l do
    IO.println s!"right: cost {x.1}, bound {x.2.1}, jumps {x.2.2}"
    if x.2.1 < x.1 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
    if x.2.2 = 0 then throw (IO.userError "THE RUN IS VACUOUS")

def refuse (name : String) (x y : ℕ × ℕ × ℕ) : IO Unit := do
  IO.println s!"{name}: cost {x.1}, bound {x.2.1}; cost {y.1}, bound {y.2.1}"
  if x.1 ≤ x.2.1 ∨ y.1 ≤ y.2.1 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * (y.1 - y.2.1) < 3 * (x.1 - x.2.1) then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

def aloneT (E : Env Unit) : List (ℤ × ℤ) → Steps Unit
  | [] => return ()
  | p :: ps => do
    let _ ← waysT E [p]
    aloneT E ps
def alone : Prog := aloneT
/-- The depths of the real program, without the neighbours. -/
def wideT (E : Env Unit) : ℕ → List (ℤ × ℤ) → Steps Unit
  | 0, _ => return ()
  | l + 1, ps => do
    let _ ← roundT E (ps.map fun p => ⟨p.1, p.2, none, none⟩)
    wideT E l (ps.zipIdx.filterMap fun x => if x.2 % 2 = 0 then some x.1 else none)
def wide : Prog := fun E ps => wideT E E.dep ps

end RangeLIS.Short.Calcul.CostTest
