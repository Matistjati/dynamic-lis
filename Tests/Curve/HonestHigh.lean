import Tests.Curve.HonestAns
import Tests.Curve.PCellTest

/-!
# One high cell with composed groups, called directly, against brute force (a test, not a part of the library)

**Paper:** `lem:setup`.

`highRun`: the cell of `Tall.highTool` with the groups `lower B` (composed steps with only small triangles), without a root.  The points are increasing blocks of `w` decreasing points, so that every rank has `w` pivots; the events hit all slabs; an adoption comes after every `H` events.
Compared after all events, at all dates: the legs (`now`, `grab`), the search with two dates (`near`; `some c` must be right), and in each group `desk.frozen` (value, least winner), `desk.points`, `desk.screen.test`, where the families are true profiles by brute force.
Planted errors: 2 the last group of a row does not hear of a new family; 6 the raw test of a group drops the first flag of a list; 7 the trials stop one round too early and take the provisional offers.
-/

set_option autoImplicit false

set_option linter.style.longLine false

/-! ### Rounds that end too early -/

namespace RangeLIS.Curve.High

open Steps

variable {ι σ : Type} (E : Reads ι σ) (bx : ι → LayerBox) (jt : ℤ → ℤ) (L : ℕ)

/-- `rounds`; with `early` the round before the last one is taken as the last. -/
def roundsE (count early : Bool) (j : ℤ) (o : Option ℤ) : ℕ → List (Trial ι σ) → Steps (ℤ × List (Offer ι σ))
  | 0, _ => return (0, [])
  | n + 1, ts => do
    let one (ts : List (Trial ι σ)) : Steps (List (Offer ι σ) × Option ℤ × List (Offer ι σ)) := do
      let os ← Steps.traverseL (offer E bx L j) ts
      let v ← topL Offer.val os o
      return (os, v, os.filter fun x => some x.val = v ∧ ¬x.pass)
    let r ← one ts
    let v := r.2.1
    let ok := r.1.filter fun x => decide (some x.val = v)
    let say {α : Type} (m : String) (a : Unit → α) : α := if count then dbgTrace m a else a ()
    if r.2.2.isEmpty then say (if ts.isEmpty then "#none" else "#one") fun _ => return (v.getD 0, ok) else say "#more" fun _ => do
      let ts := r.1.map fun x => if some x.val = v ∧ ¬x.pass then { x.T with lam := 2 * x.T.lam } else x.T
      let r' ← one ts
      if early && r'.2.2.isEmpty then return (v.getD 0, ok) else roundsE count early j o n ts

def levelE [DecidableEq ι] (count early : Bool) (dl dh : ℤ → ℤ) (fuel : ℕ) (Ns : List (Node ι σ)) : Steps (List (Ans ι) × List (Node ι σ)) := do
  let js ← Steps.traverseL (fun N => jobs E bx jt N.mid (N.s0 dl) (N.s1 dh) N.lay) Ns
  let rs ← ask (fun l => do let q ← Steps.mapL Job.ask l; E.runs q) js
  let os ← do let q ← Steps.mapL (fun N => (N.mid, N.s0 dl, N.s1 dh)) Ns; E.other q
  let ts ← Steps.traverseL (fun p => do let z ← zipL p.1 p.2; Steps.traverseL (fun q => trial E L q.1 q.2) z) (← zipL js rs)
  let vs ← Steps.traverseL (fun p => roundsE E bx L count early (jt p.1.mid) (p.2.1.map Prod.fst) fuel p.2.2) (← zipL Ns (← zipL os ts))
  let ps ← Steps.traverseL (fun v => Steps.mapL (fun o => { o.T.ask with lo := o.p, hi := o.p }) v.2) vs
  let xs ← ask E.sites ps
  let r ← Steps.traverseL (fun p => finish E bx jt L p.1 p.1.mid p.2.2.1.1 p.2.1 p.2.2.1.2 p.2.2.2) (← zipL Ns (← zipL os (← zipL vs xs)))
  return (r.map Prod.fst, (r.map Prod.snd).flatten)

def levelsE [DecidableEq ι] (count early : Bool) (dl dh : ℤ → ℤ) (fuel : ℕ) : ℕ → List (Node ι σ) → Steps (List (Ans ι))
  | 0, _ => return []
  | n + 1, Ns => if Ns.isEmpty then return [] else do
      let r ← levelE E bx jt L count early dl dh fuel Ns
      let a ← levelsE count early dl dh fuel n r.2
      return r.1 ++ a

end RangeLIS.Curve.High

namespace RangeLIS.Curve.Ind.Comp.Try

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev turnPt)
open RangeLIS.Curve.Ind.Tall.Test (Story ints stairs soundBox legs spans cellsOf)
open RangeLIS.Curve.Top (noMaker)

open RangeLIS.Curve.One RangeLIS.Curve.High in
/-- `onceT` with these rounds. -/
def onceE {σ τ : Type} [Inhabited σ] (count early : Bool) (N : Nums) (V : One.View σ τ) (L : List Pass.Probe) : Steps (List (Pass.Hit (Notes ℕ))) := do
  let c ← callT N V L
  let C := c.1
  let vis := (List.range C.A.size).filter fun c => decide ((C.box c).p0 ≤ (C.box c).p1)
  let R ← if C.J.size = 0 then return [] else
    levelsE C.reads C.box (fun i => (C.req i).j) N.L count early (fun i => (C.req i).x₀) (fun i => (C.req i).x₁) (c.2 * (N.L + 2) + 1) N.D [⟨0, C.J.size, V.d, V.e, vis.map fun c => ⟨c, none, none, none⟩⟩]
  let R ← sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) R
  traverseL (hitT C) R

/-- The groups with a planted error; 8: the copy of the rounds without the error; 9: the same, it prints `#none`, `#one`, `#more` for the rounds with no trial, without and with a provisional offer. -/
def planted (B bad : ℕ) : Maker :=
  let A := lower B
  match bad with
  | 2 => deaf B false
  | 6 => { A with test := fun s u t L => do
      let r ← A.test s u t L
      let k := r.findIdx fun b => !b
      return r.set k true }
  | 7 | 8 | 9 => { A with desk := fun q s π t =>
      let g : GroupSt (toys B 0) noMaker noMaker := s
      let V := g.terms.view q π t
      let N : One.Nums := ⟨g.fx.b + 2, g.fx.b + 2, (B + 3) * g.fx.b + 13⟩
      { A.desk q s π t with
        points := One.packT (fun p : Pass.Probe => (p.i, p.j)) (onceE (bad == 9) (bad == 7) N V)
        frozen := fun L => do
          let P ← traverseL (fun x : ℤ × ℤ => do
            let l ← q.low x.1
            return (⟨x.1, x.2, l, x.2, [(l, x.2, 0)]⟩ : Pass.Probe)) L
          One.packT (fun p : Pass.Probe => (p.i, p.j)) (onceE (bad == 9) (bad == 7) N V) P } }
  | _ => A

/-! ### The histories -/

/-- `n` slots in increasing blocks of `w` decreasing points; one point in eight is missing.  Half of the events delete, the others insert at the place in the pattern or at a free height near it. -/
def blocks (S n w evs H seed : ℕ) : Story := Id.run do
  let mut st := mkStdGen seed
  let at_ (k : ℕ) : Point := ((k + 1 : ℤ), ((k / w) * w + min w (n - (k / w) * w) - k % w : ℤ))
  let mut Z : List Point := []
  for k in [0 : n] do
    let (r, a) := randNat st 0 7; st := a
    if r ≠ 0 then Z := Z ++ [at_ k]
  let D₀ := 3
  let fx : Fix := ⟨numS S, ⟨n, n, (List.range (n / w + 2)).toArray⟩, 11, ⟨false, 0, n, 0, n, 0⟩⟩
  let q : Plot := ⟨fx, ⟨0, w, n - w, n⟩, H * S ^ 2, D₀, Z⟩
  let mut P : Array (List Point) := #[Z]
  let mut E : List (ℕ × Ev) := []
  for k in [0 : evs] do
    for _ in [0 : 200] do
      let (s, a) := randNat st 0 (n - 1); let (d, b) := randNat a 0 (2 * w); let (o, c) := randNat b 0 1; st := c
      let y := (at_ s).2 + (if o = 0 then 0 else (d : ℤ) - w)
      let v? : Option Ev := match Z.find? fun c => decide (c.1 = (s + 1 : ℤ)) with
        | some c => some ⟨c, false⟩
        | none => if 1 ≤ y ∧ y ≤ n ∧ Z.all (fun c => decide (c.2 ≠ y)) then some ⟨((s + 1 : ℤ), y), true⟩ else none
      match v? with
      | some v =>
        Z := Tall.Test.change v Z
        E := E ++ [(D₀ + k + 1, v)]
        break
      | none => pure ()
    P := P.push Z
  return ⟨n, q, P, E⟩

structure Score where
  all : ℕ := 0
  wrong : ℕ := 0
  first : String := ""

def Score.add (T : Score) (ok : Bool) (msg : Unit → String) : Score :=
  if ok then { T with all := T.all + 1 } else ⟨T.all + 1, T.wrong + 1, if T.first = "" then msg () else T.first⟩

def Score.show (T : Score) (s : String) : String := s!"  {s}: {T.all}, wrong {T.wrong}" ++ (if T.first = "" then "" else s!" FIRST: {T.first}")

/-- `part`: 1 the legs, 2 the desks, 3 both. -/
def highRun (S n w evs H bad part seed : ℕ) (k₀ : ℕ := 4) : IO Unit := do
  let A := planted 2 bad
  let s := blocks S n w evs H seed
  let c : Tall.Cell A := s.evs.foldl (fun c v => (Tall.eventT v.1 v.2 c).val) (Tall.birthT s.q).val
  let O := legs s c
  let X : ℤ := n
  let dates := (List.range s.pts.size).map (· + 3)
  let turned := s.pts.map fun Z => (Z.map (turnPt X n)).reverse
  let mut now : Score := {}
  let mut near : Score := {}
  let mut flags := 0
  let mut grab : Score := {}
  if part % 2 = 1 then
    for o in O do
      for t in dates do
        let P := (stairs 4 o.r).flatMap fun b => if b.r₁ = b.r₂ ∧ b.c₁ = b.c₂ then [(b.r₁, b.c₁)] else [(b.r₁, b.c₁), (b.r₂, b.c₂)]
        for (x, v) in P.zip (o.leg.now t P).val do
          now := now.add (decide (v = o.val t x.1 x.2)) fun _ => s!"seed {seed}, layer {o.γ}, two {o.two}, date {t}, {x}: {v}, true {o.val t x.1 x.2}"
      for (u, t) in spans s o do
        if u < t then for B in [stairs k₀ o.r] do
          for (b, a) in B.zip (o.leg.near u t B).val do
            if a.isNone then flags := flags + 1
            near := near.add (soundBox (fun p q => o.val t p q - o.val u p q) b a) fun _ => s!"seed {seed}, layer {o.γ}, two {o.two}, dates {u} {t}, box {(b.r₁, b.r₂, b.c₁, b.c₂)}: {a}"
    let t := dates.getLast!
    let G := ((Tall.kit A).grab c t).val
    for o in O do
      let R := (Tall.kit A).leg G o.γ
      for x in cellsOf o.r do
        let v := ((if o.two then R.2 else R.1) x.1 x.2).val
        grab := grab.add (decide (v = o.val t x.1 x.2)) fun _ => s!"seed {seed}, layer {o.γ}, two {o.two}, date {t}, {x}: {v}, true {o.val t x.1 x.2}"
  let mut froz : Score := {}
  let mut pnts : Score := {}
  let mut test : Score := {}
  let mut batch : Score := {}
  let mut thin : Score := {}
  let mut tflags := 0
  let mut last := 0
  let mut roles := 0
  let mut adopted := 0
  if part ≥ 2 then
    for l in c.lays do for (F, Zs) in [(l.one, turned), (l.two, s.pts)] do
      let ad := (List.range (F.log.size + 1)).filterMap fun i => (F.log.get i).val.map Prod.fst
      adopted := max adopted (ad.length - 1)
      let R := (Tall.rolesT F.net []).val.filter fun r => decide (r.p ≤ r.q)
      roles := roles + R.length
      for (π, k) in ad.zipIdx do
        let stop := (ad[k + 1]?).getD (dates.getLast! + 1)
        for t in dates.filter fun t => decide (π < t ∧ t < stop) do for r in R do
          let D := F.desk π t r
          let raw (t : ℕ) : Array (Array ℤ) := ((List.range (n + 1)).map fun x => Tall.Test.lens n Zs[t - 3]! r.x r.y x).toArray
          let M := raw t
          let G (c : ℤ) (t : ℕ) (i : ℤ) : Array ℤ := Tall.Test.lens n Zs[t - 3]! (F.at_ i).1 c (F.at_ i).2
          let ice (g : Array ℤ) (i : ℤ) (M' : Array (Array ℤ)) (j : ℤ) : ℤ × ℤ :=
            (ints (F.at_ i).2 j).foldl (fun a x => let v := g[x.toNat]! + (M'[x.toNat]!)[j.toNat]!; if a.1 < v then (v, x) else a) (-1, -1)
          let where_ (i j : ℤ) := s!"seed {seed}, slab {(r.x, r.y)}, period {π}, date {t}, name {i}, exit {j}"
          let least (i j : ℤ) (u : ℕ) : ℤ × ℤ := ice (G r.x u i) i M j
          -- batches: all exits for one name, all names for the last exit, a staircase
          let N := ints r.p r.q
          let row (i : ℤ) := (ints (F.at_ i).2 F.J.e).map fun j => (i, j)
          for L in (N.map row) ++ [N.map fun i => (i, F.J.e), N.map fun i => (i, max (F.at_ r.q).2 (F.at_ i).2)] do
            let hs := (D.frozen L).val
            for (x, h) in L.zip hs do
              let w := least x.1 x.2 π
              batch := batch.add (decide (h.val = w.1 ∧ h.site = w.2 ∧ hs.length = L.length)) fun _ => where_ x.1 x.2 ++ s!" in a list of {L.length}: {(h.val, h.site)}, true {w}"
          -- narrow sites: only the true least winner
          for i in N do
            let g := G r.x π i
            let g' := G r.x t i
            let L := row i
            let W := L.map fun x => least i x.2 t
            let hs := (D.points ((L.zip W).map fun x => ⟨i, x.1.2, x.2.2, x.2.2, [(x.2.2, x.2.2, g'.getD x.2.2.toNat 0 - g.getD x.2.2.toNat 0)]⟩)).val
            for ((x, w), h) in (L.zip W).zip hs do
              thin := thin.add (decide (h.val = w.1 ∧ h.site = w.2 ∧ hs.length = L.length)) fun _ => where_ i x.2 ++ s!" in a list of {L.length}: {(h.val, h.site)}, true {w}"
          for i in ints r.p r.q do
            let g := G r.x π i
            let g' := G r.x t i
            let out := G r.y π i
            let li := (F.at_ i).2
            let J := ints li F.J.e
            for j in J do
              let w := ice g i M j
              if r.y = X then last := last + 1
              match (D.frozen [(i, j)]).val with
              | [h] => froz := froz.add (decide (h.val = w.1 ∧ h.site = w.2)) fun _ => where_ i j ++ s!": {(h.val, h.site)}, true {w}"
              | _ => froz := froz.add false fun _ => where_ i j ++ ": none"
              let w' := ice g' i M j
              match (D.points [⟨i, j, li, j, runsOf (fun x => g'.getD x.toNat 0 - g.getD x.toNat 0) li j⟩]).val with
              | [h] => pnts := pnts.add (decide (h.val = w'.1 ∧ g'[h.site.toNat]! + (M[h.site.toNat]!)[j.toNat]! = w'.1)) fun _ => where_ i j ++ s!": {(h.val, h.site)}, true {w'}"
              | _ => pnts := pnts.add false fun _ => where_ i j ++ ": none"
            let d (j : ℤ) : ℤ := (ice g i M j).1 - out[j.toNat]!
            for a in [li, (li + F.J.e) / 2 + 1] do
              if a ≤ F.J.e then
                match (D.screen.test [⟨i, i, a, F.J.e⟩]).val with
                | [some v] => test := test.add ((ints a F.J.e).all fun j => decide (d j = v)) fun _ => where_ i a ++ s!" to the end: {v}, true {(ints a F.J.e).map d}"
                | [none] => tflags := tflags + 1; test := test.add true fun _ => ""
                | _ => test := test.add false fun _ => where_ i a ++ ": no test"
  IO.println s!"seed {seed}, S {S}, n {n}, blocks of {w}, events {s.evs.length}, period {c.H}, bad {bad}: layers {c.lays.length}, pivots {c.lays.map fun l => l.lay.ps.size}, groups {roles}, adoptions {adopted}"
  if part % 2 = 1 then
    IO.println (now.show "legs, all dates")
    IO.println (near.show s!"legs, two dates (flags {flags})")
    IO.println (grab.show "legs, captured")
  if part ≥ 2 then
    IO.println (froz.show s!"desk, frozen (in last groups {last})")
    IO.println (pnts.show "desk, true")
    IO.println (batch.show "desk, frozen, lists")
    IO.println (thin.show "desk, true, narrow sites")
    IO.println (test.show s!"desk, test (flags {tflags})")
  (← IO.getStdout).flush

end RangeLIS.Curve.Ind.Comp.Try
