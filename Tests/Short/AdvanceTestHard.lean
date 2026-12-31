import Tests.Short.AdvanceTestRun

/-!
# Short proof: tests that can fail

Scenes in which the terms and (D3) decide: the terms of a group are used only by names whose first cut is west of it (`fst (f-1) ≤ i`), so nearly all sources stand west of the first inner cut, several of them in the same slot, and the slab behind it is wide.  Most terms are high, with as many pivots as there are.  Events: a first or last pivot of a layer disappears or comes back, a point at a cut, anything; sometimes many more events than points.  After each period some terms stay and others are replaced by terms with the same rectangle and other pivots.

`plant μ`: one planted error, in one step of `advance` (or of the cold start).  `advanceWith` is the body of `advance` with the inputs of its steps apart, so that an error can be planted in one step only; without an error it is `advance` (`advance_with`).

| μ | planted error |
|---|---|
| 1 | the scores of the marked terms are not renewed (`marksT`) |
| 2 | the jumps of the weights are lost (`jumpsT`) |
| 3 | (D3) is not built again (`edgesT`) |
| 4 | (D3) of the first end keeps the old legs |
| 5 | (D3) of the last end keeps the old legs |
| 6 | (D3) keeps the old first legs |
| 7 | the second maximum does not learn that its scores change (`moveLayerT`) |
| 8 | only one of the terms with the site of a jump is changed |
| 9 | the change at the first cut is lost (`rowRunsT`) |
| 10 | the second run of lem:group-intervals has the value of the first |
| 11 | one signed rectangle of the last helper is missing (`rectsT`) |
| 12 | a term that has been replaced gets no cold start |
| 13 | a term is not marked if the event is at its last height |
| 14 | the pieces of a jump have the wrong sign |
-/

set_option autoImplicit false

namespace RangeLIS.Short.AdvanceTest

open RangeLIS.Curve

/-! ### Planted errors -/

/-- `advance` with other parts for (D3), and a change of the signed rectangles. -/
def advanceWith (s : ASt) (gi : Intervals) (n : ℕ) (E X : Parts) (k : ℕ) (cut : List Rect → List Rect) : Steps ASt := do
  let i₀ := s.C.fst s.C.t
  let T ← s.edgesT E s.C.t 1 s.terms
  let r ← s.namesT gi n k X (s.C.i₁ + 1 - i₀).toNat i₀ s.gain T []
  let A ← rectsT i₀ s.C.i₁ s.I.d s.I.e (cut r.2.2)
  let s' : ASt := { s with gain := r.1, terms := r.2.1, last := idleLast }
  let s₀ : ASt := { s with last := idleLast }
  return { s' with last := ⟨s₀.prof s.C.t, s'.prof s.C.t, sumScreen [A.testT], A.testT⟩ }

theorem advance_with (s : ASt) (gi : Intervals) (n k : ℕ) (X : Parts) : advanceWith s gi n X X k id = s.advance gi n X k := rfl

def onGroups (X : Parts) (g : GView → GView) : Parts := { X with group := fun f => g (X.group f) }
def onLayers (g : Pass.Term → LayerView → LayerView) (G : GView) : GView := { G with term := fun j => do
  let o ← G.term j
  return o.map fun τ => match τ.body with | .high ls => { τ with body := .high (ls.map (g τ.box)) } | _ => τ }

/-- The parts for (D3). -/
def plantE (μ : ℕ) (X : Parts) : Parts :=
  let stale := fun (last : Bool) => onGroups X (onLayers fun t l => { l with snd := { l.snd with new := fun p z => if z = (if last then t.C₁ else t.C₀) then l.snd.old p z else l.snd.new p z } })
  match μ with
  | 3 => onGroups X fun G => { G with marked := return [] }
  | 4 => stale false
  | 5 => stale true
  | 6 => onGroups X (onLayers fun _ l => { l with fst := { l.fst with new := l.fst.old } })
  | _ => X

/-- The parts for the names; `ev f`: the heights of the events of the group `f`. -/
def plantX (μ : ℕ) (ev : ℕ → List ℤ) (X : Parts) : Parts := match μ with
  | 1 => onGroups X fun G => { G with marked := return [] }
  | 2 => onGroups X fun G => { G with sites := fun _ => return [] }
  | 7 => onGroups X (onLayers fun _ l => { l with snd := { l.snd with diff := calmScreen } })
  | 8 => onGroups X fun G => { G with sites := fun x => do let L ← G.sites x; return L.take 1 }
  | 9 => { X with enter := fun f => { X.enter f with flat := fun _ => return some 0 } }
  | 13 => { X with group := fun f => let G := X.group f; { G with marked := do
      let L ← G.marked
      return L.filter fun j => match (G.term j).val with | some τ => (ev f).any fun h => decide (τ.box.X₀ < h ∧ h < τ.box.C₁) | none => false } }
  | _ => X

def plantG (μ : ℕ) (gi : Intervals) : Intervals := fun Y qs => do
  let R ← gi Y qs
  return match μ with
    | 10 => R.map fun P => match P with | a :: b :: P => a :: (b.1, b.2.1, a.2.2) :: P | P => P
    | 14 => R.map fun P => P.map fun r => (r.1, r.2.1, -r.2.2)
    | _ => R

/-! ### Scenes -/

/-- As many pivots as there are, each left out with probability `1/4`. -/
def manyPivots (Z : List Pt) (t : Pass.Term) : R (List Pt) := do
  let mut l : List Pt := []
  let mut s : ℤ := 1000
  for y in List.range (t.C₁ - t.X₀).toNat do
    match Z.find? fun c => c.2 = t.X₀ + 1 + y with
    | some c => if c.1 < s ∧ (← rnd 4) ≠ 0 then l := l ++ [c]; s := c.1
    | none => pure ()
  return l

def highOf (Z : List Pt) (t : Pass.Term) : R Shp := do
  if (← rnd 5) = 0 then return .ord false t
  let l₁ ← manyPivots Z t
  if (← rnd 2) = 0 then return .high t [l₁]
  let l₂ ← manyPivots Z.reverse t
  return .high t [l₁, l₂]

def hardShapes (Z : List Pt) : ℕ → ℤ → ℤ → R (List Shp)
  | 0, lo, hi => return [.ord true ⟨lo, hi, lo, hi⟩]
  | e + 1, lo, hi => do
    if hi - lo ≤ 1 then return [.ord true ⟨lo, hi, lo, hi⟩]
    let any ← rnd (hi - lo).toNat
    let up ← rnd 2
    let m : ℤ := if (← rnd 3) = 0 then lo + 1 + any else max (lo + 1) (hi - up)
    let c ← highOf Z ⟨lo, m - 1, m, hi⟩
    return c :: ((← hardShapes Z e lo (m - 1)) ++ (← hardShapes Z e m hi))

/-- A point in nearly every slot, at the first free height from a random one on. -/
def fullPoints (N n : ℕ) : R (List Pt) := do
  let mut Z : List Pt := []
  for s in List.range N do
    let h ← rnd n
    if (← rnd 8) ≠ 0 then
      match (List.range n).find? fun y => Z.all fun c => c.2 ≠ 1 + ((h + y) % n : ℕ) with
      | some y => Z := Z ++ [((s : ℤ) + 1, ((1 + (h + y) % n : ℕ) : ℤ))]
      | none => pure ()
  return Z

/-- `N` slots, heights `1 … n`; the first inner cut is at `1 … 3`; names stand at `0 … cut + 1`, two by two, all of them low; the terms are high. -/
def hardScene (N n : ℕ) (i₀ : ℤ) : R Scene := do
  let Z ← fullPoints N n
  let c : ℤ := 1 + (← rnd 3)
  let c' : ℤ := N - 1 - (← rnd 2)
  let cuts : List ℤ := if (← rnd 3) = 0 then [0, c, c', N] else [0, c, N]
  let s := c + 1 - (← rnd 2)
  let s' := max 0 (s - 1 - (← rnd 2))
  let h := (← rnd 3) / 2
  let more := (← rnd 2) = 0
  let h : ℤ := h
  let src : List Pt := (if more then [(s, h)] else []) ++ [(s, h), (s', h + 1), (s', h + 2)].map fun p => (p.1, if more then p.2 + 1 else p.2)
  let src := src.filter fun v => decide (v.2 ≤ (n : ℤ))
  let i₁ := i₀ + src.length - 1
  let fsts := (i₁ + 1) :: cuts.tail.map fun c => i₀ + ((src.findIdx? fun v => decide (v.1 ≤ c)).getD src.length : ℕ)
  return ⟨Z, src, ⟨cuts.length - 1, cuts.toArray, fsts.toArray, i₁⟩⟩

/-- The first and the last pivots of all layers. -/
def endPivots (ss : Array (List Shp)) : List Pt :=
  ss.toList.flatten.flatMap fun s => match s with | .high _ ls => ls.flatMap fun ps => ps.head?.toList ++ ps.getLast?.toList | _ => []

/-- One event of the kind `r`: 0 an end pivot; 1 a point on the second leg of a pivot; 2 at a cut; 3 anywhere. -/
def hardEvent (N n : ℕ) (cuts : List ℤ) (E : List Pt) (r : ℕ) (Z : List Pt) : R (List Pt × Pt) := do
  let e := E.getD (← rnd E.length) (1, 1)
  let c := cuts.getD 1 1
  let s : ℤ := 1 + (← rnd N)
  let h : ℤ := 1 + (← rnd n)
  let d : ℤ := 1 + (← rnd 2)
  let d' : ℤ := 1 + (← rnd 2)
  return match r with
    | 0 => event Z e.1 e.2
    | 1 => event Z (min N (e.1 + d)) (min n (e.2 + d'))
    | 2 => match Z.find? fun p => p.1 = max 1 c with
      | some p => event Z p.1 p.2
      | none => event Z (max 1 c) (((irange h n).find? fun y => Z.all fun p => p.2 ≠ y).getD h)
    | _ => event Z s h

/-- `k` events, all of one kind (`mode < 4`) or mixed. -/
def hardEvents (N n : ℕ) (cuts : List ℤ) (E : List Pt) (mode : ℕ) : ℕ → List Pt → R (List Pt × List Pt)
  | 0, Z => return (Z, [])
  | k + 1, Z => do
    let r ← rnd 4
    let (Z₁, c) ← hardEvent N n cuts E (if mode < 4 then mode else r) Z
    let (Z₂, ev) ← hardEvents N n cuts E mode k Z₁
    return (Z₂, c :: ev)

/-! ### What a run has exercised -/

structure Seen where
  (firstMoved lastMoved endGone ties sameSlot atCut stay replaced manyEvents touch : ℕ)
deriving Repr

def Seen.add (a b : Seen) : Seen := ⟨a.firstMoved + b.firstMoved, a.lastMoved + b.lastMoved, a.endGone + b.endGone, a.ties + b.ties, a.sameSlot + b.sameSlot, a.atCut + b.atCut, a.stay + b.stay, a.replaced + b.replaced, a.manyEvents + b.manyEvents, a.touch + b.touch⟩

/-- Answers of (D3) for all pivots, for the first and the last end, that change with the second legs alone (the first legs are new); answers with two equal pivots. -/
def seenEdges (C : CalcData) (Z Z' : List Pt) (ss : Array (List Shp)) : Seen := Id.run do
  let mut r : Seen := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  for f in ((List.range C.t).map (· + 1)).filter fun f => decide (C.fst (f - 1) ≤ C.i₁) do
    let a := C.cut (f - 1); let b := C.cut f
    let Y := inSlab a b Z; let Y' := inSlab a b Z'
    for s in ss.getD f [] do
      match s with
      | .high t ls => for ps in ls do
          if ps = [] then continue
          let gone := fun p : Pt => Y.contains p && !Y'.contains p
          if gone (ps.getD 0 (0, 0)) || gone (ps.getLastD (0, 0)) then r := { r with endGone := r.endGone + 1 }
          let g := fun (Y : List Pt) x z => best 1 ps.length fun p => let m := ps.getD (p - 1).toNat (0, 0); fleg Y' a m x + leg Y b m z
          for x in irange t.X₀ t.X₁ do
            let u := g Y' x t.C₀; let v := g Y' x t.C₁
            if u ≠ g Y x t.C₀ then r := { r with firstMoved := r.firstMoved + 1 }
            if v ≠ g Y x t.C₁ then r := { r with lastMoved := r.lastMoved + 1 }
            if u.2.1 ≠ u.2.2 ∨ v.2.1 ≠ v.2.2 then r := { r with ties := r.ties + 1 }
      | _ => pure ()
  return r

/-- Heights at which the change of the profile of a name at the first cut of a group jumps, in two terms or more. -/
def seenTouch (C : CalcData) (Z Z' src : List Pt) (n : ℕ) (ss : Array (List Shp)) : ℕ := Id.run do
  let mut r := 0
  for f in ((List.range C.t).map (· + 1)).filter fun f => decide (C.fst (f - 1) ≤ C.i₁) do
    for v in src do
      let d := fun z => leg Z' (C.cut (f - 1)) v z - leg Z (C.cut (f - 1)) v z
      for x in irange 1 n do
        if v.1 ≤ C.cut (f - 1) && d x ≠ d (x - 1) && ((ss.getD f []).filter fun s => match s with | .high t _ => decide (t.X₀ ≤ x ∧ x ≤ t.X₁) | .ord _ t => decide (t.X₀ ≤ x ∧ x ≤ t.X₁)).length ≥ 2 then r := r + 1
  return r

/-! ### Runs -/

def renewOne (Z : List Pt) (s : Shp) : R (Shp × Bool) := do
  if (← rnd 3) ≠ 0 then return (s, false)
  match s with
  | .ord true _ => return (s, false)
  | _ => do
    let s' ← highOf Z s.box
    return (s', true)

/-- Some terms of the groups are replaced by others with the same rectangle; `true`: replaced. -/
def renewShapes (Z : List Pt) (C : CalcData) (ss : Array (List Shp)) : R (Array (List (Shp × Bool))) := do
  let mut r : Array (List (Shp × Bool)) := #[]
  for f in List.range ss.size do
    let l ← (ss.getD f []).mapM (renewOne (inSlab (C.cut (f - 1)) (C.cut f) Z))
    r := r.push l
  return r

def coldSome (G : ℕ → GView) (ss : Array (List (Shp × Bool))) (st : ASt) : ASt :=
  (List.range ss.size).foldl (fun st f => (ss.getD f []).zipIdx.foldl (fun st x => if x.1.2 then (match ((G f).term (7 * x.2 + 3)).val with
    | some τ => (aCold st f τ).val
    | none => st) else st) st) st

def hardPeriods (μ N n : ℕ) (I : Ind.Place) (C : CalcData) (src : List Pt) (i₀ : ℤ) : ℕ → List Pt → Array (List Shp) → ASt → R (ℕ × Tally × Seen)
  | 0, _, _, _ => return (0, ⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | m + 1, Z, ss, st => do
    let v := fun i : ℤ => src.getD (i - i₀).toNat (0, 0)
    let q ← rnd 4
    let q' ← rnd 3
    let k := if q = 0 then 2 * N else 1 + q'
    let mode ← rnd 8
    let mode := [0, 1, 1, 2, 2, 2, 4, 4].getD mode 4
    let (Z', ev) ← hardEvents N n C.cuts.toList (endPivots ss) mode k Z
    let X := parts C I ss v Z Z' ev
    let evs := fun f => (inSlab (C.cut (f - 1)) (C.cut f) ev).map Prod.snd
    let gi := brute (oneGroup C Z')
    let o := if μ = 0 then st.advance gi 12 X k else advanceWith st (plantG μ gi) 12 (plantE μ X) (plantX μ evs X) k (if μ = 11 then List.tail else id)
    let A := table i₀ C.i₁ I.d I.e fun i z => leg Z N (v i) z
    let B := table i₀ C.i₁ I.d I.e fun i z => leg Z' N (v i) z
    let r₁ ← checkLast o.val.last I i₀ C.i₁ A B
    let new ← renewShapes Z' C ss
    let ss' := new.map fun l => l.map Prod.fst
    let G := views C ss' Z' Z' []
    let st' := if μ = 12 then o.val else coldSome G new o.val
    let r₂ ← check C I (st'.desk G) Z' src i₀ ss' G
    let count := fun b => ((new.toList.drop 1).flatten.filter fun x => x.2 == b).length
    let e := seenEdges C Z Z' ss
    let w : Seen := { e with sameSlot := (src.filter fun p => src.countP (fun q => q.1 == p.1) ≥ 2).length, atCut := ev.countP fun c => C.cuts.contains c.1, stay := count false, replaced := count true, manyEvents := if k > Z.length then 1 else 0, touch := seenTouch C Z Z' src n ss }
    let (b, r₃, w') ← hardPeriods μ N n I C src i₀ m Z' ss' st'
    return (r₁.bad + b, add (add r₁ r₂) (add r₃ ⟨0, 0, 0, 0, 0, 0, o.cost⟩), w.add w')

/-- One run: wrong answers of the last helper, all counters, what was exercised. -/
def hard (μ N n m : ℕ) : R (ℕ × Tally × Seen) := do
  let i₀ : ℤ := 5
  let I : Ind.Place := ⟨false, 0, N, 0, n, 0⟩
  let S ← hardScene N n i₀
  let mut ss : Array (List Shp) := #[[]]
  for f in (List.range S.C.t).map (· + 1) do
    let l ← if S.C.fst (f - 1) ≤ S.C.i₁ then hardShapes (inSlab (S.C.cut (f - 1)) (S.C.cut f) S.Z) 2 0 n else pure [.ord true ⟨0, n, 0, n⟩]
    ss := ss.push l
  let G := views S.C ss S.Z S.Z []
  let st := (aBirth 12 false S.C I S.Z S.src i₀).val
  let st := coldSome G (ss.map fun l => l.map fun s => (s, true)) st
  let r₁ ← check S.C I (st.desk G) S.Z S.src i₀ ss G
  let (b, r₂, w) ← hardPeriods μ N n I S.C S.src i₀ m S.Z ss st
  return (b, add r₁ r₂, w)

end RangeLIS.Short.AdvanceTest
