import Tests.Short.AdvanceTest

/-!
# Short proof: the test runs

One run: birth, cold start of all terms, then three periods with `1 … 4` events, each followed by `advance`; sometimes a group gets new terms afterwards (cold start on top of an advanced state).  The columns of the result: wrong answers; profile entries compared; answers of live maxima; answers of (D3); profile entries that have changed; boxes tested by the finished helper; steps of all advances.
-/

set_option autoImplicit false

namespace RangeLIS.Short.AdvanceTest

open RangeLIS.Curve
open RangeLIS.BelowHalf (Dual.start)

def add (a b : Tally) : Tally := ⟨a.bad + b.bad, a.profs + b.profs, a.asks + b.asks, a.edges + b.edges, a.changed + b.changed, a.flats + b.flats, a.steps + b.steps⟩

/-- All answers of the desk against the points `Z`. -/
def check (C : CalcData) (I : Ind.Place) (K : Desk AVer) (Z : List Pt) (src : List Pt) (i₀ : ℤ) (ss : Array (List Shp)) (G : ℕ → GView) : R Tally := do
  let mut r : Tally := ⟨0, 0, 0, 0, 0, 0, 0⟩
  let v := fun i : ℤ => src.getD (i - i₀).toNat (0, 0)
  let F := fun f : ℕ => table (C.fst f) C.i₁ I.d I.e fun i z => leg Z (C.cut f) (v i) z
  for f in List.range (C.t + 1) do
    let Ff := F f
    for i in irange (C.fst f) C.i₁ do
      for z in irange I.d I.e do
        r := { r with profs := r.profs + 1, bad := r.bad + wrong (fun _ => s!"prof {f} {i} {z}") ((K.prof f i z).val != Ff i z) }
  for f in ((List.range C.t).map (· + 1)).filter fun f => decide (C.fst (f - 1) ≤ C.i₁) do -- as in `Desk.Good.terms`
    let a := C.cut (f - 1); let b := C.cut f
    let Zf := inSlab a b Z
    let Ff := F (f - 1)
    for (s, q) in (ss.getD f []).zipIdx do
      let j := 7 * q + 3
      let t := s.box
      if ((G f).term j).val.isNone then r := { r with bad := r.bad + 1 }
      for i in irange (C.fst (f - 1)) C.i₁ do
        match s with
        | .ord _ _ =>
          let M := table t.X₀ t.X₁ t.C₀ t.C₁ (tr Zf a b)
          let o ← askAll (dbgTrace s!"group {f} term {j} ord" fun _ => K.live f j) t.X₀ t.X₁ t.C₀ t.C₁ i (Ff i) (fun _ => 0) M
          r := { r with bad := r.bad + o.1, asks := r.asks + o.2 }
        | .high _ ls =>
          for (ps, l) in ls.zipIdx do
            if ps = [] then continue
            let W : ℤ := ps.length
            let mk := fun p : ℤ => ps.getD (p - 1).toNat (0, 0)
            let A := table t.X₀ t.X₁ 1 W fun x p => fleg Zf a (mk p) x
            let B := table 1 W t.C₀ t.C₁ fun p z => leg Zf b (mk p) z
            let w := fun p => (best t.X₀ t.X₁ fun x => Ff i x + A x p).1
            let o ← askAll (dbgTrace s!"group {f} term {j} layer {l} pivots {ps}" fun _ => K.site f j l) t.X₀ t.X₁ 1 W i (Ff i) (fun _ => 0) A
            let o' ← askAll (K.pivot f j l) 1 W t.C₀ t.C₁ i w (fun _ => 0) B
            r := { r with bad := r.bad + o.1 + o'.1, asks := r.asks + o.2 + o'.2 }
      match s with
      | .high _ ls =>
        for (ps, l) in ls.zipIdx do
          let W : ℤ := ps.length
          let mk := fun p : ℤ => ps.getD (p - 1).toNat (0, 0)
          for x in irange t.X₀ t.X₁ do
            for u in irange 1 W do
              for w in irange u W do
                for last in [false, true] do
                  let c := if last then t.C₁ else t.C₀
                  let m := best u w fun p => fleg Zf a (mk p) x + leg Zf b (mk p) c
                  r := { r with edges := r.edges + 1, bad := r.bad + wrong (fun _ => s!"edge {f} {j} {l}") ((K.edge f j l last x u w).val != (m.1, m.2.1)) }
      | _ => pure ()
  return r

/-- The points, the sources and the calculation of one run. -/
structure Scene where
  Z : List Pt
  src : List Pt
  C : CalcData

def points (N n : ℕ) : R (List Pt) := do
  let mut Z : List Pt := []
  for s in List.range N do
    let h : ℤ := 1 + (← rnd n)
    if (← rnd 5) ≠ 0 ∧ ¬ Z.any (fun c => c.2 == h) then Z := Z ++ [((s : ℤ) + 1, h)]
  return Z

def sources (N n : ℕ) : R (List Pt) := do
  let mut src : List Pt := []
  let mut s : ℤ := N
  for h in List.range (n + 1) do
    if (← rnd 3) = 0 then
      let w := if (← rnd 2) = 0 then 1 else 8
      s := max 0 (s - (← rnd w))
      src := src ++ [(s, (h : ℤ))]
  return if src = [] then [(0, 0)] else src

def scene (N n : ℕ) (i₀ : ℤ) : R Scene := do
  let Z ← points N n
  let src ← sources N n
  let t := 1 + (← rnd 3)
  let mut cs : List ℤ := []
  for _ in List.range (t - 1) do
    let c ← rnd (N + 1)
    cs := cs ++ [(c : ℤ)]
  let cuts := (0 :: cs.mergeSort (fun a b => decide (a ≤ b))) ++ [(N : ℤ)]
  let i₁ := i₀ + src.length - 1
  let fsts := (i₁ + 1) :: cuts.tail.map fun c => i₀ + ((src.findIdx? fun v => decide (v.1 ≤ c)).getD src.length : ℕ)
  return ⟨Z, src, ⟨t, cuts.toArray, fsts.toArray, i₁⟩⟩

/-- One event: height `h` loses its point, or slot `s` does, or the point `(s, h)` is born. -/
def event (Z : List Pt) (s h : ℤ) : List Pt × Pt :=
  match Z.find? fun c => c.2 = h with
  | some c => (Z.filter (· ≠ c), c)
  | none => match Z.find? fun c => c.1 = s with
    | some c => (Z.filter (· ≠ c), c)
    | none => ((Z.filter fun c => decide (c.1 < s)) ++ (s, h) :: Z.filter fun c => decide (s < c.1), (s, h))

def events (N n : ℕ) : ℕ → List Pt → R (List Pt × List Pt)
  | 0, Z => return (Z, [])
  | k + 1, Z => do
    let h ← rnd n
    let s ← rnd N
    let (Z₁, c) := event Z (1 + s) (1 + h)
    let (Z₂, ev) ← events N n k Z₁
    return (Z₂, c :: ev)

def slabShapes (C : CalcData) (I : Ind.Place) (Z : List Pt) (f : ℕ) : R (List Shp) :=
  shapes (inSlab (C.cut (f - 1)) (C.cut f) Z) (C.cut (f - 1)) (C.cut f) 3 I.d I.e

def allShapes (C : CalcData) (I : Ind.Place) (Z : List Pt) : R (Array (List Shp)) := do
  let mut ss : Array (List Shp) := #[[]]
  for f in List.range C.t do
    let l ← slabShapes C I Z (f + 1)
    ss := ss.push l
  return ss

def views (C : CalcData) (ss : Array (List Shp)) (Z Z' ev : List Pt) : ℕ → GView :=
  let g := fun f => gview Z Z' (C.cut (f - 1)) (C.cut f) ((inSlab (C.cut (f - 1)) (C.cut f) ev).map Prod.snd) (ss.getD f []) idleLast
  let A := ((List.range (C.t + 1)).map g).toArray
  fun f => A.getD f (g 0)

/-- Cold start of all terms of the group `f`. -/
def coldAll (f : ℕ) (G : GView) (m : ℕ) (st : ASt) : ASt :=
  (List.range m).foldl (fun st q => match (G.term (7 * q + 3)).val with
    | some τ => (aCold st f τ).val
    | none => st) st

/-- The last helper against the scores `A` before and `B` after the period. -/
def checkLast (l : Side) (I : Ind.Place) (i₀ i₁ : ℤ) (A B : ℤ → ℤ → ℤ) : R Tally := do
  let mut bad := 0; let mut changed := 0; let mut flats := 0
  for i in irange i₀ i₁ do
    for z in irange I.d I.e do
      if (l.old i z).val ≠ A i z ∨ (l.new i z).val ≠ B i z then bad := bad + 1
      if A i z ≠ B i z then changed := changed + 1
      let u ← rnd (i₁ - i + 1).toNat
      let v ← rnd (I.e - z + 1).toNat
      let b : Box := ⟨i, i + u, z, z + v⟩
      let w := (exact (fun i z => B i z - A i z) b).val
      flats := flats + 1
      if (l.flat b).val ≠ w then bad := bad + 1
      if (l.diff.points [(i, z)]).val ≠ [B i z - A i z] then bad := bad + 1
      match (l.diff.test [b]).val with
      | [some c] => if w ≠ some c then bad := bad + 1
      | [none] => if w.isSome then bad := bad + 1
      | _ => bad := bad + 1
  return ⟨bad, 0, 0, 0, changed, flats, 0⟩

/-- What the period from `Z` to `Z'` brings in from outside: the finished helpers of the new names. -/
def parts (C : CalcData) (I : Ind.Place) (ss : Array (List Shp)) (v : ℤ → Pt) (Z Z' ev : List Pt) : Parts :=
  let A := ((List.range (C.t + 1)).map fun f => side (C.fst f) (C.fst (f - 1) - 1) I.d I.e (fun i z => leg Z (C.cut f) (v i) z) (fun i z => leg Z' (C.cut f) (v i) z)).toArray
  let V := views C ss Z Z' ev
  ⟨V, fun f => if f = 0 then idleLast else A.getD f idleLast⟩

def oneGroup (C : CalcData) (Z : List Pt) (f : ℕ) (x z : ℤ) : ℤ := tr (inSlab (C.cut (f - 1)) (C.cut f) Z) (C.cut (f - 1)) (C.cut f) x z

/-- Mutants: `1`, no term is marked; `2`, no term has a site. -/
def Parts.mut (μ : ℕ) (X : Parts) : Parts :=
  { X with group := fun f => let G := X.group f; { G with marked := if μ = 1 then return [] else G.marked, sites := if μ = 2 then fun _ => return [] else G.sites } }

/-- `m` periods. -/
def periods (μ N n : ℕ) (I : Ind.Place) (C : CalcData) (src : List Pt) (i₀ : ℤ) : ℕ → List Pt → Array (List Shp) → ASt → R Tally
  | 0, _, _, _ => return ⟨0, 0, 0, 0, 0, 0, 0⟩
  | m + 1, Z, ss, st => do
    let v := fun i : ℤ => src.getD (i - i₀).toNat (0, 0)
    let k := 1 + (← rnd 5)
    let (Z', ev) ← events N n k Z
    let o := st.advance (brute (oneGroup C Z')) 12 (Parts.mut μ (parts C I ss v Z Z' ev)) k
    let st := dbgTrace s!"PERIOD Z {Z} events {ev} cuts {C.cuts} firsts {C.firsts}" fun _ => o.val
    let A := table i₀ C.i₁ I.d I.e fun i z => leg Z N (v i) z
    let B := table i₀ C.i₁ I.d I.e fun i z => leg Z' N (v i) z
    let r₁ ← checkLast st.last I i₀ C.i₁ A B
    let r₂ ← check C I (st.desk (views C ss Z' Z' [])) Z' src i₀ ss (views C ss Z' Z' [])
    -- sometimes new terms for one group
    let f := 1 + (← rnd C.t)
    let l ← slabShapes C I Z' f
    let new := (← rnd 2) = 0
    let ss' := if new then ss.setIfInBounds f l else ss
    let st' := if new then coldAll f (views C ss' Z' Z' [] f) l.length st else st
    let r₃ ← periods μ N n I C src i₀ m Z' ss' st'
    return add (add r₁ r₂) (add r₃ ⟨0, 0, 0, 0, 0, 0, o.cost⟩)

def one (μ N n : ℕ) : R Tally := do
  let i₀ : ℤ := 5
  let I : Ind.Place := ⟨false, 0, N, 0, n, 0⟩
  let S ← scene N n i₀
  let ss ← allShapes S.C I S.Z
  let G := views S.C ss S.Z S.Z []
  let st := (aBirth 12 false S.C I S.Z S.src i₀).val
  let st := (List.range S.C.t).foldl (fun st f => coldAll (f + 1) (G (f + 1)) (ss.getD (f + 1) []).length st) st
  let r₁ ← check S.C I (st.desk G) S.Z S.src i₀ ss G
  let r₂ ← periods μ N n I S.C S.src i₀ 3 S.Z ss st
  return add r₁ r₂

/-- The profiles at the birth: scene, then (name, cut, [desk], [brute force]). -/
def showBirth (N n g : ℕ) : String :=
  let S := ((scene N n 5).run g).1
  let I : Ind.Place := ⟨false, 0, N, 0, n, 0⟩
  let st := (aBirth 12 false S.C I S.Z S.src 5).val
  let v := fun i : ℤ => S.src.getD (i - 5).toNat (0, 0)
  reprStr (S.Z, S.src, S.C.cuts, S.C.firsts, S.C.i₁) ++ String.join ((List.range (S.C.t + 1)).map fun f => String.join ((irange (S.C.fst f) S.C.i₁).map fun i =>
    "\n" ++ reprStr (f, i, (irange 0 n).map fun z => (st.prof f i z).val, (irange 0 n).map fun z => leg S.Z (S.C.cut f) (v i) z)))

class Out (α : Type) where
  out : α → IO Unit
export Out (out)
instance : Out Tally := ⟨fun r => IO.println (reprStr r)⟩
instance : Out (IO Unit) := ⟨id⟩

/-- Steps of the stages of one run, for profiling. -/
def stages (N n g : ℕ) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let say := fun (s : String) => do IO.println s!"{(← IO.monoMsNow) - t₀} ms: {s}"; (← IO.getStdout).flush
  let ((S, ss), g) := (do let S ← scene N n 5; let ss ← allShapes S.C ⟨false, 0, N, 0, n, 0⟩ S.Z; return (S, ss) : R (Scene × Array (List Shp))).run g
  let I : Ind.Place := ⟨false, 0, N, 0, n, 0⟩
  let G := views S.C ss S.Z S.Z []
  let b := aBirth 12 false S.C I S.Z S.src 5
  say s!"birth {b.cost}, t {S.C.t}, names {S.src.length}, terms {ss.map List.length}"
  let mut st := b.val
  for f in List.range S.C.t do
    for q in List.range (ss.getD (f + 1) []).length do
      match ((G (f + 1)).term (7 * q + 3)).val with
      | some τ => let r := aCold st (f + 1) τ; say s!"cold {f + 1} {q}: {r.cost}"; st := r.val
      | none => pure ()
  let ((Z', ev), _) := (events N n 2 S.Z).run g
  let v := fun i : ℤ => S.src.getD (i - 5).toNat (0, 0)
  let X := parts S.C I ss v S.Z Z' ev
  let gi := brute (oneGroup S.C Z')
  for i in irange (S.C.fst S.C.t) S.C.i₁ do
    say s!"name {i}"
    let r := st.groupsT gi 12 2 X i S.C.t 1 none st.gain st.terms
    say s!"groups {r.cost} runs {reprStr r.val.1}"
  let e := st.edgesT X S.C.t 1 st.terms
  say s!"edges {e.cost}"
  let o := st.advance gi 12 X 2
  say s!"advance {o.cost}"
  let K := st.desk G
  for f in List.range S.C.t do
    for i in irange (S.C.fst f) S.C.i₁ do
      for (s, q) in (ss.getD (f + 1) []).zipIdx do
        match s with
        | .ord _ t => let r := ((K.live (f + 1) (7 * q + 3)).start i); let a := (((K.live (f + 1) (7 * q + 3)).live i).ask r.val t.C₀); say s!"ord start {r.cost} ask {a.cost}"
        | .high t _ =>
          let r := ((K.site (f + 1) (7 * q + 3) 0).start i); let a := (((K.site (f + 1) (7 * q + 3) 0).live i).ask r.val 1); say s!"site start {r.cost} ask {a.cost}"
          let r := ((K.pivot (f + 1) (7 * q + 3) 0).start i); let a := (((K.pivot (f + 1) (7 * q + 3) 0).live i).ask r.val t.C₀); say s!"pivot start {r.cost} ask {a.cost}"

/-- Steps of the parts of a layer: base of the two cells, one unit of weight, a renewal. -/
def cells (N n g : ℕ) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let say := fun (s : String) => do IO.println s!"{(← IO.monoMsNow) - t₀} ms: {s}"; (← IO.getStdout).flush
  let ((S, ss), g) := (do let S ← scene N n 5; let ss ← allShapes S.C ⟨false, 0, N, 0, n, 0⟩ S.Z; return (S, ss) : R (Scene × Array (List Shp))).run g
  let I : Ind.Place := ⟨false, 0, N, 0, n, 0⟩
  let ((Z', ev), _) := (events N n 2 S.Z).run g
  let G := views S.C ss S.Z Z' ev
  let st := (aBirth 12 false S.C I S.Z S.src 5).val
  for f in (List.range S.C.t).map (· + 1) do
    let i := S.C.i₁
    if S.C.fst (f - 1) ≤ i then
     for q in List.range (ss.getD f []).length do
      match ((G f).term (7 * q + 3)).val with
      | some τ => match (coldRecT st f τ).val, τ.body with
        | .ord K, .ord a =>
          say s!"{f} {q} box {τ.box.X₀} {τ.box.X₁} {τ.box.C₀} {τ.box.C₁} ord"
          say s!"  base b {((K.base i).b.at' τ.box.C₀).cost} G {((K.base i).G.at' τ.box.X₀).cost} u {((K.base i).u.at' τ.box.C₀).cost}"
          say s!"  start {(Dual.start (K.base i)).cost}"
          say s!"  scores {(K.renewT i (a.mode false).1 (a.mode false).2 []).cost}"
          say s!"  weight {(K.renewT i (a.mode true).1 (a.mode true).2 [(true, τ.box.X₀, τ.box.X₀)]).cost}"
        | .high (R :: _), .high (l :: _) =>
          if l.ps.size > 0 then
            say s!"{f} {q} box {τ.box.X₀} {τ.box.X₁} {τ.box.C₀} {τ.box.C₁} high {l.ps.size}"
            say s!"  base b {((R.one.base i).b.at' 1).cost} G {((R.one.base i).G.at' τ.box.X₀).cost} u {((R.one.base i).u.at' 1).cost}"
            say s!"  start {(Dual.start (R.one.base i)).cost}"
            say s!"  scores {(R.one.renewT i (l.fst.mode false).1 (l.fst.mode false).2 []).cost}"
            say s!"  weight {(R.one.renewT i (l.fst.mode true).1 (l.fst.mode true).2 [(true, τ.box.X₀, τ.box.X₀)]).cost}"
            say s!"  second: base b {((R.two.base i).b.at' τ.box.C₀).cost} G {((R.two.base i).G.at' 1).cost} u {((R.two.base i).u.at' τ.box.C₀).cost}"
            say s!"  start {(Dual.start (R.two.base i)).cost}"
            say s!"  scores {(R.two.renewT i (l.snd.mode false).1 (l.snd.mode false).2 []).cost}"
            say s!"  weight {(R.two.renewT i (l.snd.mode true).1 (l.snd.mode true).2 [(true, 1, 1)]).cost}"
        | _, _ => pure ()
      | none => pure ()

def many (μ N n g m : ℕ) : Tally :=
  ((List.range m).foldl (fun (s : Tally × _) _ => let (x, g') := (one μ N n).run s.2; (add s.1 x, g')) (⟨0, 0, 0, 0, 0, 0, 0⟩, g)).1

end RangeLIS.Short.AdvanceTest
