import Tests.Short.WholeOracle
import RangeLIS.Short.UnitTree
import RangeLIS.Short.LeafDefs
import RangeLIS.Short.BottomDefs
import RangeLIS.Short.FixedDefs
import RangeLIS.Short.AdvanceMove
import RangeLIS.Short.SweepKitDefs
import RangeLIS.Short.QueryDefs

/-!
# The tower of `WholeDefs.lean` once more, with the data for the sharp verdict

New against `WholeDefs.lean`: `birthLine` prints each crossing of the highest level at its birth with its layers; `hand`: layers that are dense by brute force; planted errors 10 to 14 (lost pivots, one random number for all layers, no suspension, empty layers), which the verdict of `WholeRun.lean` excuses as misses.

`tower c h` is `Programs.tower` with the real pieces.  Only numbers are changed: `S, g, h`; `M` bins and the threshold `M V` for high terms; the lifetime `u x`.
`auditG`, `auditS` stand around every part on every level: they keep the points at the last save and now, compare all that the part offers with brute force after its commands, and print one line for each error (`E level kind command code`), for each command (`C level kind command points size steps`), and for each high term (`H`).
`bug` plants an error in one part.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Miss

open RangeLIS.Short.Whole

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Screen Box)
open Clock (Makers groupWith Rule paper)

structure Cfg where
  S : ℕ
  g : ℕ
  h : ℕ
  M : ℕ
  V : ℕ
  u : ℕ
  /-- compare with brute force on every level; the size of the window; a view after an event is looked at each `rate`-th time -/
  audit : Bool := true
  w : ℕ := 10
  rate : ℕ := 1
  meter : Bool := true
  bug : ℕ := 0
  /-- the table of `WholeToy` in the place of the real leaf unit; the number of layers -/
  toy : Bool := false
  layers : ℕ := 4
  /-- on the levels `< cut` the parents of a part get its true matrix (`WholeOracle.lean`); one of `flags` constant boxes is flagged -/
  cut : ℕ := 0
  /-- the same for the leg calculations -/
  cutLeg : ℕ := 0
  /-- legs and low rectangles are tables only, their programs do not run: for long histories of groups, crossings and questions -/
  ghost : Bool := false
  /-- the `S` in `ℓ_* = ⌈√(n/S)⌉` of the queries, `0`: the same `S` -/
  qS : ℕ := 0
  flags : ℕ := 0
  /-- not empty: layers made by hand, the decreasing classes of all points that ever exist -/
  hand : Bool := false
  /-- the events of the whole run -/
  evs : List Ev := []

/-- `A` comes before the value in the evaluation. -/
def say {α : Type} (l : List String) (x : α) : α := l.foldl (fun x s => dbgTrace s fun _ => x) x

def cmdName : Cmd → String
  | .event _ => "event"
  | .finish => "finish"
  | .renew => "renew"

/-- What an auditor keeps. -/
structure Aud (σ : Type) where
  s : σ
  G : Given
  old : List P2
  now : List P2
  vs : List ℤ
  tick : ℕ
  fin : Bool
  true? : Option Truth2

variable (c : Cfg) (lv : ℕ) (kind : String)

def Aud.play {σ : Type} (s : Aud σ) (t : σ) : Cmd → Aud σ
  | .event v => { s with s := t, now := Toy.put s.now v, vs := v.c.2 :: s.vs, tick := s.tick + 1, fin := false }
  | .finish => { s with s := t, fin := true }
  | .renew => { s with s := t, old := s.now, vs := [], fin := false }

def inPlace (I : Curve.Ind.Place) : Cmd → Bool
  | .event v => decide (I.a < v.c.1 ∧ v.c.1 ≤ I.b ∧ I.d < v.c.2 ∧ v.c.2 ≤ I.e)
  | _ => true

def costLine (o : String) (Z x cost : ℕ) : List String := if c.meter then [s!"C {lv} {kind} {o} {Z} {x} {cost}"] else []
def errLines (o : String) (l : List String) : List String := l.map fun e => s!"E {lv} {kind} {o} {e}"

def seedOf {σ : Type} (s : Aud σ) (D : ℕ) : ℕ := next (D * 7919 + s.old.length * 31 + s.now.length + 101 * lv + s.G.Z.length)

def showPts (l : List P2) : String := String.intercalate ";" (l.map fun p => s!"{p.1},{p.2}")

/-- A crossing of the highest level at its birth: date, heights, divider, size; boxes with their layers. -/
def birthLine (G : Given) (V : GView) : List String := if kind == "cross" && lv == c.h then
  [s!"B {G.I.D₀} {G.I.d} {G.mid} {G.I.e} {G.x}" ++ String.join (V.all.val.filterMap fun j => (V.term j).val.map fun τ => s!" | {τ.box.X₀} {τ.box.X₁} {τ.box.C₀} {τ.box.C₁} " ++ match τ.body with
    | .ord _ => "ord"
    | .high ls => "high " ++ String.intercalate "/" (ls.map fun l => showPts l.ps.toList))] else []

/-- An auditor around a part with terms. -/
def auditG (A : GMaker) : GMaker where
  State := Aud A.State
  birth G :=
    let r := A.birth G
    let s : Aud A.State := ⟨r.val, G, G.Z, G.Z, [], 0, false, none⟩
    let q := if c.audit then checkView c.w (kind == "cross") G G.Z G.Z [] (A.view r.val) false (seedOf lv s 1) else ([], [])
    say (birthLine c lv kind G (A.view r.val) ++ costLine c lv kind "birth" G.Z.length G.x r.cost ++ errLines lv kind "birth" q.1 ++ q.2.map fun e => s!"H {lv} {e}") ⟨s, r.cost⟩
  act s D k :=
    let r := A.act s.s D k
    let s' := s.play r.val.1 k
    let look := match k with | .event _ => seedOf lv s' (D + 5) / 64 % c.rate == 0 | _ => true
    let e := if c.audit && look then
        let q := checkView c.w (kind == "cross") s.G s'.old s'.now s'.vs (A.view s'.s) (match k with | .finish => true | _ => false) (seedOf lv s' D)
        errLines lv kind (cmdName k) (q.1 ++ checkNames (A.view s.s) (A.view s'.s) r.val.2 s'.old ++ if inPlace s.G.I k then [] else ["outside"]) ++ q.2.map fun e => s!"H {lv} {e}"
      else []
    say (costLine c lv kind (cmdName k) s.G.Z.length s.G.x r.cost ++ e) ⟨(s', r.val.2), r.cost⟩
  view s := A.view s.s

/-- An auditor around a part with one matrix: `leg`, `low` or `trans`. -/
def auditS (A : SMaker) : SMaker where
  State := Aud A.State
  birth G :=
    let r := A.birth G
    let s := sees ⟨r.val, G, G.Z, G.Z, [], 0, false, none⟩
    say (costLine c lv kind "birth" G.Z.length G.x r.cost ++ if c.audit then errLines lv kind "birth" (look s 1 false) else []) ⟨s, r.cost⟩
  act s D k :=
    let r := A.act s.s D k
    let s' := sees (s.play r.val k)
    let ask := match k with | .event _ => seedOf lv s' (D + 5) / 64 % c.rate == 0 | _ => true
    let e := if c.audit && ask then errLines lv kind (cmdName k) (look s' D (match k with | .finish => true | _ => false) ++ if inPlace s.G.I k then [] else ["outside"]) else []
    say (costLine c lv kind (cmdName k) s.G.Z.length s.G.x r.cost ++ e) ⟨s', r.cost⟩
  side s := match s.true? with
    | some T => T.side s.fin c.flags
    | none => A.side s.s
where
  sees (s : Aud A.State) : Aud A.State := if lv < (if kind == "leg" then c.cutLeg else c.cut) ∧ kind ≠ "IDLE" then { s with true? := some (truthOf (kind == "leg" || kind == "bottom" || kind == "fixLeg" || kind == "inLeg") s.G s.old s.now) } else s
  look (s : Aud A.State) (D : ℕ) (fin : Bool) : List String :=
    let G := s.G
    let I := G.I
    let Ω := Om G.sd.n
    let q := seedOf lv s D
    let sd := A.side s.s
    if kind == "low" || kind == "fixTrans" || kind == "inTrans" then
      let low := kind == "low"
      let (r₀, R) := window c.w I.d (if low then G.mid - 1 else I.e) q
      let (c₀, C) := window c.w (if low then G.mid else I.d) I.e (next q)
      (checkSide sd r₀ c₀ (transTab Ω s.old I.a I.b r₀ R c₀ C) (transTab Ω s.now I.a I.b r₀ R c₀ C) fin q).1
    else if G.src.isEmpty then [] else
      let (r₀, R) := window c.w G.i₀ (G.i₀ + G.src.length - 1) q
      let (c₀, C) := window c.w I.d I.e (next q)
      (checkSide sd r₀ c₀ (srcTab Ω s.old I.b G.src.toArray G.i₀ r₀ R c₀ C) (srcTab Ω s.now I.b G.src.toArray G.i₀ r₀ R c₀ C) fin q).1

/-! ### Planted errors -/

/-- A screen that sees no change in the row `r`. -/
def blind (Q : Screen) : Screen := ⟨fun l => do let r ← Q.points l; return (l.zip r).map fun x => if x.1.1 % 3 = 1 then 0 else x.2, Q.test⟩
/-- A part that does not hear each third event. -/
def deafS (A : SMaker) : SMaker := { A with act := fun s D k => match k with | .event _ => if D % 3 = 0 then return s else A.act s D k | _ => A.act s D k }
def deafG (A : GMaker) : GMaker := { A with act := fun s D k => match k with | .event _ => if D % 3 = 0 then return (s, []) else A.act s D k | _ => A.act s D k }

/-- thm:calc and lem:inputs, both proved.  Everything is delayed until a list is asked, so that no native time can go into a helper that nobody asks (a precaution, not measured).  Values and counted steps are the same. -/
def realSolvers : Solvers where
  screen n C d e K X k :=
    let Q := fun (_ : Unit) => if c.bug = 1 then blind (Calcul.calcFull n C d e K X k) else Calcul.calcFull n C d e K X k
    ⟨fun l => (Q ()).points l, fun l => (Q ()).test l⟩
  input n d e μ Q k :=
    let R := fun (_ : Unit) => inputScreenT n d e μ (if c.bug = 2 then Curve.calmScreen else Q) k
    return ⟨fun l => do let q ← R (); q.points l, fun l => do let q ← R (); q.test l⟩

def legKitReal : LegKit :=
  let K := legKitOf fun st qs => Grp.intsG st qs
  if c.bug = 3 then { K with advance := fun _ st _ _ _ _ => return st } else K

def lowKitReal : LowKit := if c.bug = 4 then { lowKit with cold := fun _ st _ _ _ _ _ => return st } else lowKit

def siteS (G : Given) : Curve.Little.Site := { Leaf.siteOf G with S := c.S, M := c.M, η := 100 }
def leafS : GMaker := let A := if c.toy then toyLeaf else Leaf.leafOf PaperText.Below.innerT (siteS c); if c.bug = 5 then deafG A else A
/-- Decreasing classes: the points of rank `1, 2, …`, each by increasing heights. -/
def classes (Z : List P2) : List (List P2) :=
  let Z := Z.eraseDups.mergeSort fun p q => decide (p.1 < q.1 ∨ p.1 = q.1 ∧ q.2 ≤ p.2)
  let put := fun (T : Array (List P2)) (p : P2) =>
    let i := (T.toList.findIdx? fun l => l.all fun q => decide (p.2 < q.2)).getD T.size
    if i < T.size then T.set! i (p :: T.getD i []) else T.push [p]
  (Z.foldl put #[]).toList

/-- Does the layer `ps` hit every pair of the rectangle, for the points `Z`? -/
def hitsAll (a b : ℤ) (t : Pass.Term) (Z : List P2) (ps : List P2) : Bool :=
  let R := (t.X₁ - t.X₀ + 1).toNat
  let C := (t.C₁ - t.C₀ + 1).toNat
  let A := (ps.map fun p => (p, firstCol 100000 Z a p t.X₀ R, legRow 100000 Z b p t.C₀ C)).toArray
  (List.range R).all fun i =>
    let T := legRow 100000 Z b (a, t.X₀ + i) t.C₀ C
    (List.range C).all fun j =>
      A.any fun p => decide (t.X₀ + i ≤ p.1.2 ∧ p.1.2 ≤ t.C₀ + j) && p.2.1.getD i 0 + p.2.2.getD j 0 == T.getD j 0

/-- The dates of the life of a crossing: the points at its birth and after each event that concerns it, at most `u x` of them. -/
def datesOf (G : Given) : List (List P2) :=
  let es := (c.evs.drop G.I.D₀).map fun v => if G.I.g then (⟨PaperText.Below.turnPt G.sd.X G.sd.n v.c, v.ins⟩ : Ev) else v
  let es := (es.filter fun v => inPlace G.I (.event v)).take (c.u * G.x)
  (es.foldl (fun l v => Toy.put (l.headD []) v :: l) [G.Z]).reverse

/-- **Layers by brute force**: copies of one class that hits every pair of the rectangle at all dates of the life (dense in the sense of def:dense, with no layer that misses); if there is none, all classes of all points of all dates, so that each pair with a chain is hit by one layer.  The Boolean: the first case. -/
def byHand (G : Given) (t : Pass.Term) : Bool × List (List P2) :=
  let Zs := datesOf c G
  let cut := fun (Z : List P2) => Z.filter fun p => decide (t.X₀ < p.2 ∧ p.2 ≤ t.C₁)
  let all := classes (cut (Zs.flatten.eraseDups))
  match (classes (cut G.Z) ++ all).find? fun ps => Zs.all fun Z => hitsAll G.I.a G.I.b t Z ps with
  | some ps => (true, List.replicate c.layers ps)
  | none => (false, all)

/-- Bug 10: each layer loses its last pivot.  Bug 11: all layers are drawn with the first number. -/
def cellsS (G : Given) : Steps (List Cell) := do
  let G := if c.bug = 11 then { G with sd := { G.sd with χ := G.sd.χ.map fun _ => G.sd.χ.getD 0 0 } } else G
  let l ← cellsWith c.M (c.V * G.x) G
  return l.map fun q => if c.bug = 10 then { q with layers := q.layers.map (List.map List.dropLast) }
    else if c.bug = 14 then { q with layers := q.layers.map (List.map fun _ => []) }
    else if ¬ c.hand then q else match q.layers with
      | none => q
      | some _ => let r := byHand c G q.box; say [if r.1 then "J dense" else "J covered"] { q with layers := some r.2 }

/-- Bug 12: no unit is ever suspended, so layers grow old. -/
def ruleS (_ : Given) : Rule := paper (if c.bug = 12 then 1000 * c.u else c.u)

/-- An error in the group: a crossing that is suspended and replaced loses the first point. -/
def forget (A : GMaker) : GMaker := { A with birth := fun G => A.birth (if 0 < G.I.D₀ then { G with Z := G.Z.drop 1 } else G) }

/-- `Fixed.fixS` with an auditor around each structure inside. -/
def fixC : ℕ → Bool → SMaker
  | 0, leg => Fixed.choose (Fixed.noSourceT leg) idleS (Fixed.dated leg (Fixed.few leg))
  | h + 1, leg => Fixed.choose (Fixed.noSourceT leg) idleS (Fixed.choose Fixed.fewT (Fixed.dated leg (Fixed.few leg))
      (Fixed.dated leg (Fixed.many (realSolvers c) leg (auditS c h "inTrans" (fixC h false)) (auditS c h "inLeg" (fixC h true)))))

/-- `Fixed.fixed` in the same way. -/
def fixedC (leg : Bool) : SMaker := { fixC c c.h leg with State := (fixC c c.h leg).State }

/-- The groups of the capacity `h`. -/
def tower : ℕ → GMaker
  | 0 => auditG c 0 "group" (groupWith (ruleS c) ⟨auditG c 0 "leaf" (leafS c), auditG c 0 "IDLE" idleG, auditS c 0 "IDLE" idleS, auditS c 0 "bottom" Bottom.bottom, auditS c 0 "fixLeg" (fixedC c true), auditS c 0 "fixTrans" (fixedC c false)⟩)
  | h + 1 =>
    let A := tower h
    let G := auditS { c with audit := c.audit && !c.ghost } (h + 1) "leg" (if c.ghost then idleS else legWith (realSolvers c) (legKitReal c) A)
    let W := auditS { c with audit := c.audit && !c.ghost } (h + 1) "low" (if c.ghost then idleS else lowWith (realSolvers c) (lowKitReal c) A G)
    -- bug 13: below the highest level all layers are empty, so every pair is missed there
    let X := crossOf (cellsS (if c.bug = 13 ∧ h + 1 < c.h then { c with bug := 14 } else c)) G W
    let fL := fixedC c true
    let fT := fixedC c false
    auditG c (h + 1) "group" (groupWith (ruleS c) ⟨auditG c (h + 1) "leaf" (leafS c), auditG c (h + 1) "cross" (if c.bug = 6 then forget X else X), G, auditS c (h + 1) "bottom" Bottom.bottom,
      (if c.bug = 7 then deafS else id) (auditS c (h + 1) "fixLeg" fL), auditS c (h + 1) "fixTrans" (if c.bug = 8 then deafS fT else fT)⟩)

/-- The queries. -/
def asker (A : GMaker) : Asker A :=
  let Q := Query.theAsker A
  let Q := if c.qS = 0 then Q else { Q with birth := fun G s => Q.birth { G with N := { G.N with S := c.qS } } s }
  if c.bug = 9 then { Q with act := fun q s s' D k => match k with | .finish => return q | _ => Q.act q s s' D k } else Q

def whole : Outer := rootOf (tower c c.h) (asker c (tower c c.h)) ⟨c.S, c.g, c.h⟩

end RangeLIS.Short.Miss
