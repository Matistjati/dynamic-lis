import RangeLIS.Curve.CMake
import RangeLIS.BelowHalf.RouteShelf

/-!
# T4 and D2: the partition of a group, its generations and their logs (programs only)

**Paper:** `lem:regions`, `def:group`.

Source: T4, D2.  `logTool : LogTool`.

| text | here |
|---|---|
| D2, "take the current distinct heights as **records** … Retain all records … The set and its counts can be kept by sparse binary searches in height" | `Count`, `Count.addT` (nothing changes if the height is there), `heldT`: the number `p` of records in `(l, h]` |
| T4, "Partition the triangle by a dyadic tree"; "persist the event path with its then current generation identifiers" | `Dyad`: the tree with the numbers of the generations; `LogSt.trees`: one tree for each reading of the clock |
| D2, "If `p ≤ S²`, start a small triangle … If `p > S²`, start the crossing only … Also create its dyadic children if newly split" | `plansT` |
| D2, "local quota `Q = ⌊S y⌋`", "for `Q_s` local events" | `GenLog.quota`; `Q_s = ⌊S / M⌋` |
| T4, "At each event only the path containing that point in its span sees the event" | `Dyad.pathT`, `seeT` |
| D2, "At this quota retire it and apply the same rule with its new count. If the count now exceeds the threshold, split it"; "In a later renewal of the crossing replace its data … only" | `turnT` |
| T4, "At retirement build … R1 on the difference of the two T1 static descriptions"; "For the initial state save T1 at birth" | `GenLog.base`, `endT` |
| T4, "Assume lists of incident terms for a specified terminal and of touched terms per event" | `GenLog.exits`, `GenLog.hits` (`Stab`) |

**Names.**  Generation `i` is entry `i` of `gens`.  The event gives numbers to the new generations; they get their terms by `putT`, in the order of `wait`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open RangeLIS.Curve.Ind.Comp (pushT)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Route (Shelf)
open WaveLIS (Point)

/-! ### Records -/

/-- A counter of labels: a binary tree over `lo … lo + 2^k - 1` with the number of records in each part. -/
inductive Count where
  | nil : Count
  | node (n : ℕ) (l r : Count) : Count

namespace Count

def num : Count → ℕ
  | nil => 0
  | node n _ _ => n

def left : Count → Count
  | nil => nil
  | node _ l _ => l

def right : Count → Count
  | nil => nil
  | node _ _ r => r

/-- The record `y`; nothing changes if it is there. -/
def addT : ℕ → ℤ → Count → ℤ → Steps Count
  | 0, _, _, _ => do tick; return .node 1 .nil .nil
  | k + 1, lo, T, y => do
    tick
    if y < lo + 2 ^ k then
      let l ← addT k lo T.left y
      return .node (l.num + T.right.num) l T.right
    else
      let r ← addT k (lo + 2 ^ k) T.right y
      return .node (T.left.num + r.num) T.left r

/-- The number of records up to `y`. -/
def uptoT : ℕ → ℤ → Count → ℤ → Steps ℕ
  | 0, lo, T, y => do
    tick
    return if lo ≤ y then T.num else 0
  | k + 1, lo, T, y => do
    tick
    if y < lo + 2 ^ k then uptoT k lo T.left y
    else
      let r ← uptoT k (lo + 2 ^ k) T.right y
      return T.left.num + r

/-- All heights of a list. -/
def fillT (k : ℕ) : List Point → Count → Steps Count
  | [], T => do tick; return T
  | c :: Z, T => do
    tick
    let T' ← addT k 0 T c.2
    fillT k Z T'

end Count

/-- **The count `p` of records in `(l, h]`.** -/
def heldT (k : ℕ) (R : Count) (l h : ℤ) : Steps ℕ := do
  let u ← R.uptoT k 0 h
  let v ← R.uptoT k 0 l
  return u - v

/-! ### The tree of the regions -/

/-- The dyadic tree of a group: at every node the number of the generation of its crossing, at every leaf that of its triangle. -/
inductive Dyad where
  | leaf (i : ℕ) : Dyad
  | node (i : ℕ) (l r : Dyad) : Dyad

namespace Dyad

/-- All numbers, a node before its children, before the list `L`. -/
def listT : Dyad → List ℕ → Steps (List ℕ)
  | leaf i, L => do tick; return i :: L
  | node i A B, L => do
    tick
    let R ← listT B L
    let R' ← listT A R
    return i :: R'

/-- The numbers of the generations that see the height `y`; the tree has the labels `l … h`. -/
def pathT (y : ℤ) : Dyad → ℤ → ℤ → Steps (List ℕ)
  | leaf i, l, h => do
    tick
    return if l < y ∧ y ≤ h then [i] else []
  | node i A B, l, h => do
    tick
    if l < y ∧ y ≤ h then
      let R ← (if y ≤ half l h then pathT y A l (half l h) else pathT y B (half l h + 1) h : Steps (List ℕ))
      return i :: R
    else return []

/-- The numbers of the generations that have the exit `j`. -/
def exitT (j : ℤ) : Dyad → ℤ → ℤ → Steps (List ℕ)
  | leaf i, l, h => do
    tick
    return if l ≤ j ∧ j ≤ h then [i] else []
  | node i A B, l, h => do
    tick
    if j ≤ half l h then exitT j A l (half l h)
    else
      let R ← exitT j B (half l h + 1) h
      return i :: R

end Dyad

/-- **The rule of D2 on the labels `l … h`**, for the points `Z` with heights in `(l, h]`: the regions in the order of `Parts`, the tree with their numbers from `i` on, and the next number.  The first argument is fuel. -/
def plansT (S k : ℕ) (R : Count) : ℕ → ℤ → ℤ → List Point → ℕ → Steps (List Plan × Dyad × ℕ)
  | 0, l, h, Z, i => do tick; return ([⟨tri l h, 0, Z⟩], .leaf i, i + 1)
  | f + 1, l, h, Z, i => do
    tick
    let p ← heldT k R l h
    if p ≤ S ^ 2 then return ([⟨tri l h, p, Z⟩], .leaf i, i + 1)
    else
      let below ← filterL (fun z : Point => decide (z.2 ≤ half l h)) Z
      let above ← filterL (fun z : Point => decide (half l h + 1 < z.2)) Z
      let a ← plansT S k R f l (half l h) below (i + 1)
      let b ← plansT S k R f (half l h + 1) h above a.2.2
      let L ← appendL a.1 b.1
      return (⟨cross l h, p, Z⟩ :: L, .node i a.2.1 b.2.1, b.2.2)

/-! ### The state -/

/-- **One generation.**  `quota`, `seen`: its quota and the events so far; `shelf`: the present points of its span; `base`: T1 at the birth; `hits`, `exits`: the numbers of the terms that see a height, or have an exit; `stop`, `index`: the closing date and the index of the whole life. -/
structure GenLog where
  g : Gen
  quota : ℕ
  seen : ℕ
  shelf : Shelf
  base : List Rect
  terms : Array Term
  hits : Stab
  exits : Stab
  stop : Option ℕ
  index : Option RectIndex

/-- **The logs of a group.**  `ys`: the bottom label, then the heights of the events; `dates`: their dates; `trees`: the partition after each event; `wait`: the regions that have a number and no terms yet. -/
structure LogSt where
  fx : Fix
  Qs : ℕ
  ys : Array ℤ
  dates : Array ℤ
  trees : Array Dyad
  recs : Count
  gens : Array GenLog
  wait : List Plan

def noGen : Gen := ⟨0, ⟨0, 0, 0, 0⟩, 0, []⟩
def noTerm : Term := ⟨0, ⟨0, 0, 0, 0⟩⟩

/-- The generation number `i`. -/
def genOf (G : Array GenLog) (i : ℕ) : Gen := match G[i]? with
  | some r => r.g
  | none => noGen

/-- The partition after `s` events. -/
def LogSt.tree (S : LogSt) (s : ℕ) : Dyad := S.trees.getD s (.leaf 0)

/-! ### Birth and new generations -/

/-- **D2 at the birth of the group.** -/
def startT (fx : Fix) (Z : List Point) : Steps (LogSt × List Plan) := do
  tick
  let R ← Count.fillT fx.b Z .nil
  let p ← plansT fx.N.S fx.b R ((fx.I.e - fx.I.d).toNat + 1) fx.I.d fx.I.e Z 0
  return (⟨fx, fx.N.S / (256 * fx.b ^ 6), #[fx.I.d], #[], #[p.2.1], R, #[], p.1⟩, p.1)

/-- The heights that a term sees, and its exits. -/
def hitsOf (C : Term) : ℤ × ℤ := (C.dom.r₁ + 1, C.dom.c₂)
def exitsOf (C : Term) : ℤ × ℤ := (C.dom.c₁, C.dom.c₂)

/-- **A new generation with its terms.** -/
def enterT (fx : Fix) (Qs : ℕ) (P : Plan) (g : Gen) : Steps GenLog := do
  tick
  let H ← Shelf.fill fx.I.a fx.I.b P.pts
  let B ← triangleT P.pts fx.I.b g.dom.r₁ g.dom.c₂
  let A ← toArrayL g.terms
  let U ← Stab.fillT fx.b hitsOf g.terms 0 .nil
  let V ← Stab.fillT fx.b exitsOf g.terms 0 .nil
  return ⟨g, if g.dom.Small then Qs else P.p / fx.N.S, 0, H, B.2, A, U, V, none, none⟩

def entersT (fx : Fix) (Qs : ℕ) : List Plan → List Gen → Array GenLog → Steps (Array GenLog)
  | P :: L, g :: E, G => do
    tick
    let r ← enterT fx Qs P g
    let G' ← pushT G r
    entersT fx Qs L E G'
  | _, _, G => do tick; return G

/-- `LogTool.put`. -/
def putT (E : List Gen) (S : LogSt) : Steps LogSt := do
  let G ← entersT S.fx S.Qs S.wait E S.gens
  return { S with gens := G, wait := [] }

/-! ### One event -/

/-- The event at the generations of the path. -/
def seeT (z : Point) (up : Bool) : List ℕ → Array GenLog → Steps (Array GenLog)
  | [], G => do tick; return G
  | i :: L, G => do
    tick
    match G[i]? with
    | none => seeT z up L G
    | some r => do
      let H ← r.shelf.put z up
      let G' ← writeA G i { r with seen := r.seen + 1, shelf := H }
      seeT z up L G'

/-- A generation that closes: its number, its last points, and the regions that replace it. -/
structure Shut where
  i : ℕ
  g : Gen
  pts : List Point
  plans : List Plan

/-- A crossing at an event that it has seen: "A crossing renews just itself." -/
def crossTurnT (k : ℕ) (R : Count) (G : Array GenLog) (i : ℕ) (l h : ℤ) (m : ℕ) : Steps (ℕ × List Shut × ℕ) := do
  tick
  match G[i]? with
  | none => return (i, [], m)
  | some r =>
    if r.seen < r.quota then return (i, [], m)
    else
      let Z ← r.shelf.list
      let p ← heldT k R l h
      return (m, [⟨i, r.g, Z, [⟨cross l h, p, Z⟩]⟩], m + 1)

/-- A triangle at an event that it has seen: "A triangle renews or splits into a crossing and descendant regions." -/
def triTurnT (S k : ℕ) (R : Count) (G : Array GenLog) (i : ℕ) (l h : ℤ) (m : ℕ) : Steps (Dyad × List Shut × ℕ) := do
  tick
  match G[i]? with
  | none => return (.leaf i, [], m)
  | some r =>
    if r.seen < r.quota then return (.leaf i, [], m)
    else
      let Z ← r.shelf.list
      let p ← plansT S k R ((h - l).toNat + 1) l h Z m
      return (p.2.1, [⟨i, r.g, Z, p.1⟩], p.2.2)

/-- **The quotas after an event of height `y`**: the next tree, the generations that close, from the root down, and the next number. -/
def turnT (S k : ℕ) (R : Count) (G : Array GenLog) (y : ℤ) : Dyad → ℤ → ℤ → ℕ → Steps (Dyad × List Shut × ℕ)
  | .leaf i, l, h, m => do
    tick
    if l < y ∧ y ≤ h then triTurnT S k R G i l h m else return (.leaf i, [], m)
  | .node i A B, l, h, m => do
    tick
    if l < y ∧ y ≤ h then
      let c ← crossTurnT k R G i l h m
      if y ≤ half l h then
        let a ← turnT S k R G y A l (half l h) c.2.2
        let L ← appendL c.2.1 a.2.1
        return (.node c.1 a.1 B, L, a.2.2)
      else
        let b ← turnT S k R G y B (half l h + 1) h c.2.2
        let L ← appendL c.2.1 b.2.1
        return (.node c.1 A b.1, L, b.2.2)
    else return (.node i A B, [], m)

/-- **The retirements** at the reading `n` of the clock: the index of the whole life, last state minus first state. -/
def endT (b : ℤ) (n : ℕ) : List Shut → Array GenLog → Steps (Array GenLog)
  | [], G => do tick; return G
  | x :: L, G => do
    tick
    match G[x.i]? with
    | none => endT b n L G
    | some r => do
      let B ← triangleT x.pts b r.g.dom.r₁ r.g.dom.c₂
      let X ← changeT r.g.dom.r₁ r.g.dom.c₂ B.2 r.base
      let G' ← writeA G x.i { r with stop := some n, index := some X }
      endT b n L G'

/-- `LogTool.event`. -/
def eventT (fx : Fix) (D : ℕ) (v : Ev) (S : LogSt) : Steps (LogSt × List Gen × List (Gen × List Plan)) := do
  let n := S.dates.size
  let T := S.tree n
  let ys ← pushT S.ys v.c.2
  let ds ← pushT S.dates (D : ℤ)
  let R ← S.recs.addT fx.b 0 v.c.2
  let P ← T.pathT v.c.2 fx.I.d fx.I.e
  let old ← mapL (genOf S.gens) P
  let G₁ ← seeT v.c v.ins P S.gens
  let t ← turnT fx.N.S fx.b R G₁ v.c.2 T fx.I.d fx.I.e S.gens.size
  let G₂ ← endT fx.I.b (n + 1) t.2.1 G₁
  let Ts ← pushT S.trees t.1
  let cl ← mapL (fun x : Shut => (x.g, x.plans)) t.2.1
  let w ← bindT (fun x : Shut => return x.plans) t.2.1
  return ({ S with ys := ys, dates := ds, trees := Ts, recs := R, gens := G₂, wait := w }, old, cl)

/-- `LogTool.sees`: the generations in use that see the height `y`. -/
def seesT (S : LogSt) (y : ℤ) : Steps (List Gen) := do
  let P ← (S.tree S.dates.size).pathT y S.fx.I.d S.fx.I.e
  mapL (genOf S.gens) P

/-! ### Reading -/

/-- The reading of the clock at the date `t`. -/
def clockT (S : LogSt) (t : ℕ) : Steps ℕ := do
  let c ← rankT S.dates t
  return c.toNat

/-- The terms of the generation `i` with the numbers that a search tree has at the label `y`, in their order. -/
def pickT (k : ℕ) (A : Array Term) (U : Stab) (y : ℤ) : Steps (List Term) := do
  let L ← Stab.askT k 0 U y
  let L' ← sortT (fun a b : ℕ => decide (a ≤ b)) L
  mapL (fun m => A.getD m noTerm) L'

/-- `LogKit.near`, one generation. -/
def nearT (S : LogSt) (j : ℤ) (i : ℕ) : Steps (List (Gen × Term)) := do
  tick
  match S.gens[i]? with
  | none => return []
  | some r => do
    let L ← pickT S.fx.b r.terms r.exits j
    mapL (fun C => (r.g, C)) L

/-- **T4: the logs as the services read them.** -/
def kitOf (S : LogSt) : LogKit where
  clock := clockT S
  date s := do
    tick
    match s with
    | 0 => return S.fx.I.D₀
    | s + 1 => return (S.dates.getD s 0).toNat
  all t := do
    let c ← clockT S t
    let L ← (S.tree c).listT []
    mapL (genOf S.gens) L
  near t j := do
    let c ← clockT S t
    let L ← (S.tree c).exitT j S.fx.I.d S.fx.I.e
    bindT (nearT S j) L
  path s := do
    tick
    match s with
    | 0 => return []
    | s + 1 =>
      if s < S.dates.size then
        let L ← (S.tree s).pathT (S.ys.getD (s + 1) S.fx.I.d) S.fx.I.d S.fx.I.e
        mapL (genOf S.gens) L
      else return []
  stop g t := do
    tick
    return ((S.gens[g.name]?).bind GenLog.stop).bind fun v => if v ≤ t then some v else none
  hit g y := do
    tick
    match S.gens[g.name]? with
    | none => return []
    | some r => pickT S.fx.b r.terms r.hits y
  index g b := do
    tick
    match (S.gens[g.name]?).bind GenLog.index with
    | none => return none
    | some X => X.testT b
  ys := S.ys
  now := S.dates.size

/-- **The programs of D2 and T4.** -/
def logTool : LogTool := ⟨LogSt, startT, eventT, putT, seesT, kitOf⟩

end RangeLIS.Curve.Ind.Logs
