import Tests.Short.AdvanceTestHard

/-!
# A cost check of the real `advance` that can fail

The other checks give the kit of the leg units the prices of its contract.  Here the kit itself runs (`ASt.advance`, lem:advance, with its cells, dictionaries and stores); only lem:group-intervals is brute force with the price of its contract, and reading a view is free.

**The bound** walks over the names and groups as the text does and adds the prices of single library calls (one renewal of one term for one name, one dictionary access, one change of a profile), each measured in the state in which it is made; the lists of terms are those of the text:
* "For each marked layer we build the two structures of lem:one-column again": the marked terms of each group that a name passes, once;
* "something changes for name `i` only if the term is marked or if `ΔF^{f-1}_i` jumps inside of `Ξ`": for each name and group the marked terms, and for each jump the terms with this site;
* the signed rectangles of the last cut, once.

| mutant | extra work |
|---|---|
| `marks` | every name renews all terms of the group, not only the marked ones |
| `sites` | every jump is told to all terms of the group |

Both have as many more turns as there are terms that do not change; the number of points and events is the same at both sizes.
-/

set_option autoImplicit false

namespace RangeLIS.Short.AdvanceTest.CostTest

open RangeLIS.Curve
open RangeLIS.Steps
open RangeLIS.BelowHalf.Store (Vec)

def pay (n : ℕ) : Steps Unit := match n with
  | 0 => return ()
  | n + 1 => ⟨(), n + 1⟩

/-! ### The scene -/

/-- Pivots of a layer: heights grow and slots fall. -/
def chainOf (Z : List Pt) (t : Pass.Term) : List Pt :=
  (((Z.filter fun c => decide (t.X₀ < c.2 ∧ c.2 ≤ t.C₁)).mergeSort fun a b => decide (a.2 ≤ b.2)).foldl (fun (l : List Pt) c => match l with
    | [] => [c]
    | b :: _ => if c.1 < b.1 then c :: l else l) []).reverse

/-- A balanced tree of heights; a node with a point is a high term if `high`. -/
def treeOf (high : Bool) (Z : List Pt) : ℕ → ℤ → ℤ → List Shp
  | 0, lo, hi => [.ord true ⟨lo, hi, lo, hi⟩]
  | e + 1, lo, hi =>
    if hi - lo ≤ 1 then [.ord true ⟨lo, hi, lo, hi⟩] else
    let m := (lo + hi) / 2 + 1
    let t : Pass.Term := ⟨lo, m - 1, m, hi⟩
    let ps := chainOf Z t
    (if ps = [] ∨ ¬ high then Shp.ord false t else .high t [ps]) :: (treeOf high Z e lo (m - 1) ++ treeOf high Z e m hi)

structure Scn where
  C : CalcData
  I : Ind.Place
  st : ASt
  X : Parts
  gi : Intervals
  k : ℕ

/-- 12 points in 12 slots, 3 groups, `p` sources, heights `0 … n`; the points in the slots 2 and 6 go. -/
def scn (high : Bool) (n p : ℕ) : Scn :=
  let N := 12
  let Z : List Pt := (List.range N).map fun j : ℕ => (((j + 1 : ℕ) : ℤ), (((j * 5 % N + 1) * n / N : ℕ) : ℤ))
  let gone := fun c : Pt => c.1 = 2 ∨ c.1 = 6
  let Z' := Z.filter fun c => ¬ gone c
  let ev := Z.filter fun c => gone c
  let src : List Pt := (List.range p).map fun i : ℕ => (if 2 * i < p then 1 else 0, ((i * n / (2 * p) : ℕ) : ℤ))
  let i₀ : ℤ := 5
  let i₁ := i₀ + p - 1
  let cuts : List ℤ := [0, 4, 8, 12]
  let fsts := (i₁ + 1) :: cuts.tail.map fun c => i₀ + ((src.findIdx? fun v => decide (v.1 ≤ c)).getD src.length : ℕ)
  let C : CalcData := ⟨3, cuts.toArray, fsts.toArray, i₁⟩
  let I : Ind.Place := ⟨false, 0, N, 0, n, 0⟩
  let ss : Array (List Shp) := ((List.range 4).map fun f => if f = 0 then [] else treeOf high (inSlab (C.cut (f - 1)) (C.cut f) Z) 8 0 n).toArray
  let G := views C ss Z Z []
  let b := (aBirth 12 false C I Z src i₀).val
  let b : ASt := { b with d := 6, p := 64 }     -- digits for `n ≤ 60`
  let st := (List.range 3).foldl (fun st f => coldAll (f + 1) (G (f + 1)) (ss.getD (f + 1) []).length st) b
  let X := parts C I ss (fun i => src.getD (i - i₀).toNat (0, 0)) Z Z' ev
  let gi : Intervals := fun Y qs => do
    let _ ← pay (1 + qs.length + (qs.map fun q => q.runs.length).sum)
    brute (oneGroup C Z') Y qs
  ⟨C, I, st, X, gi, ev.length⟩

/-! ### The bound -/

variable (S : Scn)

/-- The turns of `eachT` for the terms `js`: for each one a tick, two dictionary accesses, and the work `m`; and one step at the end. -/
def eachB (f : ℕ) (m : TermView → TRec → Steps TRec) (js : List ℕ) (T : Dic TRec) : ℕ × Dic TRec :=
  js.foldl (fun (a : ℕ × Dic TRec) j => match ((S.X.group f).term j).val with
    | none => (a.1 + 1, a.2)
    | some τ =>
      let key := S.st.termKey f τ.box
      match (a.2.getT (3 * S.st.d) key).val with
      | none => (a.1 + 1 + (3 * S.st.d + 1), a.2)
      | some r =>
        let r' := m τ r
        let T' := a.2.putT r'.val (3 * S.st.d) key
        (a.1 + 1 + (3 * S.st.d + 1) + r'.cost + T'.cost, T'.val)) (1, T)

/-- The bound so far and the stores; and what a run has exercised: turns for marks, turns for jumps, terms passed in all, jumps. -/
structure Bill where
  cost : ℕ := 0
  T : Dic TRec
  V : Dic Vec
  marks : ℕ := 0
  sites : ℕ := 0
  terms : ℕ := 0
  jumps : ℕ := 0
  rs : List Rect := []

def edgesB (b : Bill) : Bill := (List.range S.C.t).foldl (fun b q =>
  let f := q + 1
  if S.C.i₁ < S.C.fst (f - 1) then { b with cost := b.cost + 1 } else
    let e := eachB S f ASt.edgeRecT (S.X.group f).marked.val b.T
    { b with cost := b.cost + 1 + e.1, T := e.2 }) { b with cost := b.cost + 1 }

def jumpsB (f : ℕ) (i : ℤ) : List Piece → Bill → Bill
  | r :: r' :: P, b =>
    let js := ((S.X.group f).sites r.2.1).val
    if r'.2.2 = r.2.2 then jumpsB f i (r' :: P) { b with cost := b.cost + 1 } else
      let e := eachB S f (ASt.jumpT i r.2.1 (r'.2.2 - r.2.2)) js b.T
      jumpsB f i (r' :: P) { b with cost := b.cost + 1 + e.1, T := e.2, sites := b.sites + js.length, jumps := b.jumps + 1 }
  | _, b => { b with cost := b.cost + 1 }

/-- One name, from the group `f` on. -/
def nameB (i : ℤ) : (m f : ℕ) → Option (List Piece) → Bill → Bill
  | 0, _, P, b =>
    let r := rectsOfT i (P.getD []) b.rs
    { b with cost := b.cost + 1 + r.cost, rs := r.val }
  | m + 1, f, none, b => if S.C.fst f ≤ i then
      let P := rowRunsT (S.X.enter f).flat i S.st.d S.I.d S.I.e []
      let v := S.st.gainT f i P.val b.V
      nameB i m (f + 1) (some P.val) { b with cost := b.cost + 1 + P.cost + v.cost, V := v.val }
    else nameB i m (f + 1) none { b with cost := b.cost + 1 }
  | m + 1, f, some P, b =>
    let R := S.gi (S.st.station 12 S.k S.X f) [⟨i, S.I.d, S.I.e, none, none, P⟩]
    let js := (S.X.group f).marked.val
    let e := eachB S f (recT false i []) js b.T
    let b := jumpsB S f i P { b with cost := b.cost + 1 + R.cost + e.1, T := e.2, marks := b.marks + js.length, terms := b.terms + (S.X.group f).all.val.length }
    let v := S.st.gainT f i (R.val.headD []) b.V
    nameB i m (f + 1) (some (R.val.headD [])) { b with cost := b.cost + v.cost, V := v.val }

/-- (D3), all names, and the helper of the last cut. -/
def bill : Bill :=
  let i₀ := S.C.fst S.C.t
  let b := (irange i₀ S.C.i₁).foldl (fun b i => nameB S i S.C.t 1 none { b with cost := b.cost + 1 }) (edgesB S { T := S.st.terms, V := S.st.gain })
  { b with cost := b.cost + 1 + (rectsT i₀ S.C.i₁ S.I.d S.I.e b.rs).cost }

/-! ### Mutants and verdicts -/

def allMarked (X : Parts) : Parts := onGroups X fun G => { G with marked := G.all }
def allSites (X : Parts) : Parts := onGroups X fun G => { G with sites := fun _ => G.all }

def runWith (high : Bool) (g : Parts → Parts) (n p : ℕ) : ℕ × Bill :=
  let S := scn high n p
  ((S.st.advance S.gi 12 (g S.X) S.k).cost, bill S)

def accept (high : Bool) (n p : ℕ) : IO Unit := do
  let (c, b) := runWith high id n p
  IO.println s!"right: high terms {high}, heights {n}, names {p}: cost {c}, bound {b.cost}; turns for marks {b.marks}, for jumps {b.sites} ({b.jumps} jumps), terms passed {b.terms}"
  if b.cost < c then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  if b.marks = 0 ∨ b.jumps = 0 ∨ b.sites = 0 ∨ b.terms ≤ b.marks then throw (IO.userError "THE RUN IS VACUOUS")

def refuse (high : Bool) (name : String) (g : Parts → Parts) (n p n' p' : ℕ) : IO Unit := do
  let (c, b) := runWith high g n p
  let (c', b') := runWith high g n' p'
  IO.println s!"{name}: cost {c}, bound {b.cost}; cost {c'}, bound {b'.cost}"
  if c ≤ b.cost ∨ c' ≤ b'.cost then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * (c' - b'.cost) < 3 * (c - b.cost) then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

end RangeLIS.Short.AdvanceTest.CostTest
