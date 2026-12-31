import Tests.Short.CalcTestRun

/-!
# Short proof, test: the three programs in thm:calc and alone, against brute force

The generator is that of `CalcTestRun`.  The groups have **ordinary terms** only (one crossing and two leaves, or one leaf), with exact helpers and brute-force live maxima; the high terms are tested in `VoteInstance` and `VoteReal`.
`realTrio`: `pointsG`, `groupB`, `intsG`; each answer is compared with brute force, and a wrong one becomes `bad`.
`plant`: 1: the runs of the family are lost; 2: the helper of one term is wrong by one; 3: a neighbour gives a site that is too large.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp.Test

open Steps
open RangeLIS.Curve (Screen Box Piece Solver)
open RangeLIS.Short.Toy (tr leg ints bad exactTest sideOf cutTerms)
open RangeLIS.Short.Calcul (calcWith Trio)
open RangeLIS.Short.Calcul.Test

/-- The group `f` of an instance. -/
def viewOf (I : Inst) (f : ℕ) : GView :=
  let T := cutTerms 0 I.d I.e (f % 2)
  let pick := fun (p : ℕ × Pass.Term × Bool → Bool) => (T.filter p).map Prod.fst
  ⟨return pick fun _ => true, fun j => return (T.find? fun t => t.1 = j).map fun t => ⟨t.2.1, t.2.2, .ord (sideOf (I.T false f) (I.T true f) false), [], 1, 0⟩,
   fun z => return pick fun t => decide (t.2.1.C₀ ≤ z ∧ z ≤ t.2.1.C₁), fun x => return pick fun t => decide (t.2.1.X₀ ≤ x ∧ x ≤ t.2.1.X₁), return pick fun _ => true, idleSide⟩

/-- Live maxima by brute force: the state is the input function. -/
def deskOf (I : Inst) : Desk (ℤ → ℤ) :=
  let o := fun f j => 
    let t := ((cutTerms 0 I.d I.e (f % 2)).find? fun t => t.1 = j).elim (⟨0, -1, 0, -1⟩ : Pass.Term) fun t => t.2.1
    let S : Solver (ℤ → ℤ) := ⟨fun w z => return (ints t.X₀ t.X₁).foldl (fun b p => let v := w p + I.T false f p z; if b.1 < v then (v, p, p) else if b.1 = v then (v, b.2.1, p) else b) (-10 ^ 9, 0, 0),
      fun w up v v' => return fun p => if v ≤ p ∧ p ≤ v' then w p + (if up then 1 else -1) else w p⟩
    (⟨fun _ => S, fun i => return I.F false (f - 1) i, fun i s => return I.F false (f - 1) i s, fun s z => return I.T false f s z⟩ : OldRow.Old (ℤ → ℤ))
  { noDeskOf with live := o }
where noDeskOf : Desk (ℤ → ℤ) :=
  let o : OldRow.Old (ℤ → ℤ) := ⟨fun _ => ⟨fun _ _ => return (0, 0, 0), fun w _ _ _ => return w⟩, fun _ => return fun _ => 0, fun _ _ => return 0, fun _ _ => return 0⟩
  ⟨fun _ _ _ => return 0, fun _ _ => o, fun _ _ _ => o, fun _ _ _ => o, fun _ _ _ _ _ _ _ => return (0, 0)⟩

def realTrio (I : Inst) (plant : ℕ) : Trio (ℤ → ℤ) where
  points Y qs := do
    let qs' := if plant = 1 then qs.map fun q => { q with runs := q.runs.map fun p => (p.1, p.2.1, 0) } else qs
    let R ← pointsG Y qs'
    let R := if plant = 3 then R.map fun r => { r with x := min I.e (r.x + 1) } else R
    return R.map fun r => if r.v = I.F true Y.f r.i r.z ∧ r.x = I.site Y.f r.i r.z then r else { r with v := bad, x := bad }
  boxes Y qs := groupB Y qs
  intervals Y qs := intsG Y qs

/-- A random calculation: `kind` 0 leg, 1 low, 2 transfer; points at the save and now, `kk` events, a new random number. -/
structure Gen where
  I : Inst
  (Z Z' : List RangeLIS.PaperText.Below.Pt)
  (kk s : ℕ)

def gen (seed kind : ℕ) : Gen := Id.run do
  let mut s := rnd (seed * 7919 + 13)
  let nx := fun (s : ℕ) => rnd s
  let X := 10
  let n := 9
  s := nx s; let d : ℤ := (draw s 3 : ℕ)
  s := nx s; let e : ℤ := (n - draw s 3 : ℕ)
  -- points
  let mut Z : List RangeLIS.PaperText.Below.Pt := []
  for x in List.range X do
    s := nx s
    let h : ℤ := (1 + draw s n : ℕ)
    if draw s 1000 % 4 ≠ 0 ∧ Z.all (fun c => decide (c.2 ≠ h)) then Z := Z ++ [((x : ℤ) + 1, h)]
  -- cuts
  s := nx s; let t := 1 + draw s 5
  let mut cs : List ℤ := []
  for _ in List.range (t - 1) do
    s := nx s; cs := cs ++ [((draw s (X + 1) : ℕ) : ℤ)]
  cs := 0 :: (cs.mergeSort (fun a b => decide (a ≤ b))) ++ [(X : ℤ)]
  -- events in the range
  s := nx s; let k := draw s 5
  let mut Z' := Z
  let mut hot : List ℤ := []
  let mut kk := 0
  for _ in List.range k do
    s := nx s; let x : ℤ := (1 + draw s X : ℕ)
    s := nx s; let h : ℤ := (1 + draw s n : ℕ)
    match Z'.find? (fun c => decide (c.1 = x)) with
    | some c => if d < c.2 ∧ c.2 ≤ e then Z' := Z'.filter (fun c => decide (c.1 ≠ x)); hot := x :: hot; kk := kk + 1
    | Option.none => if d < h ∧ h ≤ e ∧ Z'.all (fun c => decide (c.2 ≠ h)) then
        Z' := (Z'.filter fun c => decide (c.1 < x)) ++ (x, h) :: Z'.filter (fun c => decide (x < c.1)); hot := x :: hot; kk := kk + 1
  -- names
  let mut src : List RangeLIS.PaperText.Below.Pt := []
  let mut x₀ : ℤ := 6
  for h in ints d e do
    s := nx s
    if draw s 3 ≠ 0 ∧ 0 ≤ x₀ then src := src ++ [(x₀, h)]; s := nx s; x₀ := x₀ - (draw s 4 : ℕ)
  if src = [] then src := [(0, d)]
  let i₁ : ℤ := if kind = 0 then src.length - 1 else if kind = 1 then (d + e) / 2 + 1 else e
  let fsts : List ℤ := if kind = 0 then (i₁ + 1) :: cs.tail.map fun c => ((src.findIdx fun v => decide (v.1 ≤ c) : ℕ) : ℤ) else cs.map fun _ => d
  let C : CalcData := ⟨t, cs.toArray, fsts.toArray, i₁⟩
  let cut := fun f => cs.getD f 0
  let prof := fun (Z : List RangeLIS.PaperText.Below.Pt) (f : ℕ) (i z : ℤ) => if kind = 0 then leg n Z (cut f) (src.getD i.toNat (0, 0)) z else if kind = 2 then tr n Z 0 (cut f) i z else
    let w := fun x => min 0 (tr n Z 0 X (min i i₁) i₁ - tr n Z 0 X (min x i₁) i₁)
    if f = 0 then w z else (ints d e).foldl (fun m x => max m (w x + tr n Z 0 (cut f) x z)) (-100000)
  let i₀ := C.fst t
  let tab := fun (Z : List RangeLIS.PaperText.Below.Pt) => ((List.range (t + 1)).map fun f => mkTab (C.fst f) i₁ d e (prof Z f)).toArray
  let tabT := fun (Z : List RangeLIS.PaperText.Below.Pt) => ((List.range (t + 1)).map fun f => mkTab d e d e (tr n Z (cut (f - 1)) (cut f))).toArray
  let (F0, F1, T0, T1) := (tab Z, tab Z', tabT Z, tabT Z')
  let I : Inst := ⟨n, C, d, e, fun b f => ((if b then F1 else F0).getD f ⟨0, -1, 0, -1, #[]⟩).at_, fun b f => ((if b then T1 else T0).getD f ⟨0, -1, 0, -1, #[]⟩).at_⟩
  return ⟨I, Z, Z', kk, s⟩

/-- One run. -/
def run (seed kind : ℕ) (plant : ℕ) : Bool × List ℕ := Id.run do
  let g := gen seed kind
  let I := g.I
  let kk := g.kk
  let mut s := g.s
  let nx := fun (s : ℕ) => rnd s
  let C := I.C
  let n := I.n
  let d := I.d
  let e := I.e
  let t := C.t
  let i₁ := C.i₁
  let i₀ := C.fst t
  let T := realTrio I plant
  let X' : Parts := { toyParts I .none 0 with group := viewOf I }
  let scr := calcWith T n C d e (deskOf I) X' kk
  -- lists
  s := nx s; let len := draw s 9
  let mut rs : List ℤ := []
  let mut zs : List ℤ := []
  for _ in List.range (2 * len) do
    s := nx s; rs := rs ++ [i₀ + (draw s (i₁ - i₀ + 1).toNat : ℕ)]
    s := nx s; zs := zs ++ [d + (draw s (e - d + 1).toNat : ℕ)]
  let le := fun a b : ℤ => decide (a ≤ b)
  let ra := (rs.mergeSort le).toArray
  let za := (zs.mergeSort le).toArray
  let ps := (List.range (2 * len)).map fun j => (ra.getD j 0, za.getD j 0)
  let bs := (List.range len).map fun j => (⟨ra.getD (2 * j) 0, ra.getD (2 * j + 1) 0, za.getD (2 * j) 0, za.getD (2 * j + 1) 0⟩ : Box)
  let D := I.gap t
  let want := ps.map fun x => D x.1 x.2
  let v1 := (scr.points ps).val
  let t1 := (scr.test bs).val
  let right := fun (L : List (Option ℤ)) => decide (L.length = bs.length) && (bs.zip L).all fun x => match x.2 with
    | some c => (ints x.1.r₁ x.1.r₂).all fun i => (ints x.1.c₁ x.1.c₂).all fun z => D i z == c
    | Option.none => true
  -- the three lemmas alone: ordered intervals of one group, without neighbours
  let mut good := v1 == want && right t1
  let mut cnt := [0, 0, 0, 0, 0]
  for f in List.range t do
    let f := f + 1
    if C.fst (f - 1) ≤ i₁ then
      let Y : Station (ℤ → ℤ) := ⟨n, C, d, e, deskOf I, viewOf I f, f, kk⟩
      let G := I.gap (f - 1)
      let all := (ps.map fun x => (⟨max (C.fst (f - 1)) x.1, x.2, x.2, none, none, []⟩ : Quest)).map fun q => { q with runs := runsB (G q.i) d e }
      -- one question at a time has no neighbours; a list needs solved ones between: the points give them
      let R := all.map fun q => (T.points Y [q]).val.headD ⟨0, 0, bad, 0, none⟩
      let qs := (List.range len).map fun j => 
        let a := R.getD (2 * j) ⟨0, 0, bad, 0, none⟩
        let b := R.getD (2 * j + 1) ⟨0, 0, bad, 0, none⟩
        (⟨a.i, a.z, b.z, some a, if a.i = b.i ∧ j % 2 = 0 then some b else none, runsB (G a.i) a.x (if a.i = b.i ∧ j % 2 = 0 then b.x else e)⟩ : Quest)
      let qs := qs.map fun q => match (R.filter fun r => decide (q.i ≤ r.i ∧ q.z₂ ≤ r.z)).head? with
        | some r => { q with up := some r, runs := runsB (G q.i) (q.lo.elim d Rep.x) r.x }
        | none => q
      let ordered := allPairs beforeB qs && qs.all (I.questOk f)
      if ordered then
        let out := (intsG Y qs).val
        let ex := qs.map fun q => runsB (I.gap f q.i) q.z₁ q.z₂
        good := good && out == ex && decide ((out.map List.length).sum ≤ qs.length + 6 * kk)
        cnt := (cnt.zip [1, qs.length, qs.countP fun q => decide (q.z₁ + 1 < q.z₂), ex.countP fun P => decide (2 ≤ P.length), ex.countP fun P => decide (P.length = 1) && P.all fun p => p.2.2 != 0]).map fun x => x.1 + x.2
  return (good, (if kk = 0 then 0 else 1) :: t1.countP Option.isSome :: cnt)

/-- Wrong runs; runs with an event; constants of `calcWith`; lists for lem:group-intervals, their intervals, those with inner ends, those with two or more runs, those with one constant that is not `0`. -/
def total (N₀ N kind plant : ℕ) : ℕ × List ℕ := (List.range N).foldl (fun r i => let o := run (N₀ + i) kind plant; (r.1 + (if o.1 then 0 else 1), (r.2.zip o.2).map fun x => x.1 + x.2)) (0, List.replicate 7 0)

end RangeLIS.Short.Grp.Test
