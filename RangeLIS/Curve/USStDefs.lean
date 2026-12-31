import RangeLIS.Curve.USViewDefs
import RangeLIS.Curve.USCell

/-!
# The searches of one generation: the state and its programs (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

Source: R2, R5; B5: "A new exterior family … costs `≲ 1 + N₀ + u₀` over all its terms"; P1; O4: "There is no loop over names" at a birth under artificial names.

| when | here | what is done |
|---|---|---|
| a birth, or the first family | `startT` | `itemT` for every term; under artificial names only the restricted oracles |
| an event in the span | `moveT` | the terms that see it (`LogKit.hit`): a completed adoption, or a later stored reference |
| a new real family | `setT` | only the terms with an end of a change inside their rows (`dealT`); "no pass over all cells" |
| a question | `bankOf`, `viewOf` | look-ups by the key of the date |

`names`: all four together, the field `name` of `Tools`.  `B`: the exponent in `W.es.length ≤ n ^ B`; so a log has room for one version at each key.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.BelowHalf.Store (Vec Table)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Lent TermKit Desk₀ NameTool Took slotT seatT)

/-- **One term.**  `high`: a high cell under real names; `kin`: under artificial names, with the date of its birth; `flat`: any other term. -/
inductive Item where
  | high (cs : Array Cell)
  | kin (Ks : Array Birth) (v : ℕ)
  | flat (c : Flat)

/-- **The searches of one generation.**  `π`: the date of the family for which they were set up or changed last; `o`: the name of its first term. -/
structure St where
  real : Bool
  π : ℕ
  o : ℕ
  a : Array Item

/-! ### Small programs -/

/-- `n ^ B`. -/
def powerT (n : ℕ) : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | B + 1 => do
    tick
    let r ← powerT n B
    return r * n

/-- `f` on the members of a list with their numbers, from `γ` on. -/
def numberT {α β : Type} (f : ℕ → α → Steps β) : ℕ → List α → Steps (List β)
  | _, [] => do tick; return []
  | γ, x :: L => do
    tick
    let y ← f γ x
    let r ← numberT f (γ + 1) L
    return y :: r

/-- `f` on the cells `γ, γ + 1, …` of an array, with a list next to them. -/
def alongT {α β : Type} (f : ℕ → β → α → Steps α) : ℕ → List β → Array α → Steps (Array α)
  | _, [], a => do tick; return a
  | γ, x :: L, a => do
    tick
    match a[γ]? with
    | none => alongT f (γ + 1) L a
    | some c => do
      let c' ← f γ x c
      let a' ← writeA a γ c'
      alongT f (γ + 1) L a'

/-- Two lists side by side. -/
def pairsT {α β : Type} : List α → List β → Steps (List (α × β))
  | x :: L, y :: M => do
    tick
    let r ← pairsT L M
    return (x, y) :: r
  | _, _ => do tick; return []

/-- The name of the first term. -/
def headOf (g : Gen) : ℕ := (g.terms.head?.map Term.name).getD 0

/-! ### A birth -/

variable (x : Desk₀)

/-- The weights of a term for the family of the period `π`, zero at its first site. -/
def weightsT (π : ℕ) (C : Term) : Entry := rootedT C.dom.r₁ (inFam x.q x.kit.steep π)

/-- The clips inside a term. -/
def clipsT (C : Term) : ℤ → Steps ℤ := termClipT x.q.low C.dom.r₁ C.dom.r₂

/-- The slab of a layer, and of a flat term, whose exits are in the place of pivots; `d`: the depth of its tree of switches. -/
def layerSlab (C : Term) (l : StandLayer) : Slab := ⟨x.q.n₀, x.q.n₁, C.dom.r₁, C.dom.r₂, l.p₀, l.p₁, l.d⟩
def flatSlab (C : Term) (d : ℕ) : Slab := ⟨x.q.n₀, x.q.n₁, C.dom.r₁, C.dom.r₂, C.dom.c₁, C.dom.c₂, d⟩

/-- The number of binary digits of `w`; the first number is fuel. -/
def sizeT : ℕ → ℕ → Steps ℕ
  | 0, _ => do tick; return 0
  | k + 1, w => do
    tick
    if w = 0 then return 0
    else do
      let r ← sizeT k (w / 2)
      return r + 1

/-- The heights of the pivots of the layer number `γ`: a reader of the cell of `C`, which is looked up here; it stays in the searches. -/
def heightT (C : Term) (γ : ℕ) : ℤ → Steps ℤ := let m := x.kit.mark C γ; fun p => do
  let c ← m p
  return c.2

/-- **The restricted oracles of the layer number `γ`** at the birth `D`; `Z`: the points in the span. -/
def layerBirthT (π D : ℕ) (C : Term) (Z : List Point) (γ : ℕ) (l : StandLayer) : Steps Birth :=
  clipBirthT (layerSlab x C l) C.dom.c₁ C.dom.c₂ (weightsT x π C) (clipsT x C) (l.rA D) (l.rC D) (heightT x C γ) x.kit.ext Z

/-- **One term at the birth `D`** of its generation, for the family of the period `π`; `N`: the room of its logs. -/
def itemT (real : Bool) (π D N : ℕ) (C : Term) : Steps Item := do
  tick
  if x.kit.high C then do
    let Z ← x.kit.pts C D
    if real then do
      let cs ← numberT (fun γ l => cellBirthT N (keyOf π D) D (layerBirthT x π D C Z γ l)) 0 (x.kit.stand C)
      let a ← toArrayL cs
      return .high a
    else do
      let Ks ← numberT (layerBirthT x π D C Z) 0 (x.kit.stand C)
      let a ← toArrayL Ks
      return .kin a D
  else do
    let v ← x.kit.last C D
    let d ← sizeT x.kit.b (C.dom.r₂ - C.dom.r₁).toNat
    let c ← flatBirthT N (keyOf π D) v (flatSlab x C d) (weightsT x π C) (clipsT x C) (x.kit.kept C v) (x.kit.pts C v) x.kit.ext
    return .flat c

/-- **A new generation**, or the first family. -/
def startT (B : ℕ) (real : Bool) (π : ℕ) (g : Gen) (D : ℕ) : Steps St := do
  let m ← powerT x.fx.sd.n B
  let L ← traverseL (itemT x real π D (2 * m + 2)) g.terms
  let a ← toArrayL L
  return ⟨real, π, headOf g, a⟩

/-! ### An event -/

/-- **An adoption of one layer** at the date `D`: R5, on the old incoming inputs. -/
def refitCellT (π D : ℕ) (C : Term) (_γ : ℕ) (l : StandLayer × List Shift × List Shift) (c : Cell) : Steps Cell := do
  let y ← c.L.top
  match y with
  | none => return c
  | some y => do
    let r ← c.refitT (2 * D) D (weightsT x π C) (l.1.rA y.1) (l.1.rA D) (l.1.rC y.1) l.2.1 l.2.2
    return r.1

/-- One term that sees the last event. -/
def moveItemT (π D : ℕ) (C : Term) : Item → Steps Item
  | .high cs => match x.kit.turned C with
    | none => return .high cs
    | some L => do
      let E ← pairsT (x.kit.stand C) L
      let cs' ← alongT (refitCellT x π D C) 0 E cs
      return .high cs'
  | .kin Ks v => return .kin Ks v
  | .flat c => do
    let c' ← c.moveT (2 * D) (x.kit.last C D) (weightsT x π C) (clipsT x C) (x.kit.kept C) (x.kit.pts C) x.kit.ext
    return .flat c'

/-- `f` on the items of a list of terms; `o`: the name of the first term of the generation. -/
def itemsT (f : Term → Item → Steps Item) (o : ℕ) : List Term → Array Item → Steps (Array Item)
  | [], a => do tick; return a
  | C :: L, a => do
    tick
    match a[C.name - o]? with
    | none => itemsT f o L a
    | some i => do
      let j ← f C i
      let a' ← writeA a (C.name - o) j
      itemsT f o L a'

/-- **After the event `v`** at the date `D`.  Under artificial names the birth stays the reference: nothing to do. -/
def moveT (g : Gen) (D : ℕ) (v : Ev) (s : St) : Steps St := do
  tick
  if s.real then do
    let L ← x.log.hit g v.c.2
    let a ← itemsT (moveItemT x s.π D) s.o L s.a
    return { s with a := a }
  else return s

/-! ### A new real family -/

/-- The height `y` is a boundary between two sites of the term. -/
def cutsRow (y : ℤ) (C : Term) : Bool := decide (C.dom.r₁ < y ∧ y ≤ C.dom.r₂)

/-- The change `u` to the terms of a list; `r`: what each has got, and the terms that have got something. -/
def giveT (o : ℕ) (u : Shift) : List Term → Table (List Shift) × List Term → Steps (Table (List Shift) × List Term)
  | [], r => do tick; return r
  | C :: L, r => do
    tick
    let w ← r.1.get ((C.name - o : ℕ) : ℤ)
    let T ← r.1.put ((C.name - o : ℕ) : ℤ) (u :: w.getD [])
    giveT o u L (T, match w with | none => C :: r.2 | some _ => r.2)

/-- **Every change to the terms with one of its ends between two sites**; `m`: the number of the terms of `g`. -/
def dealT (g : Gen) (o m : ℕ) : List Shift → Steps (Table (List Shift) × List Term)
  | [] => do
    let T ← Table.start 0 (m : ℤ)
    return (T, [])
  | u :: L => do
    tick
    let r ← dealT g o m L
    let a ← x.log.hit g u.2.1
    let a' ← filterL (cutsRow u.2.1) a
    let b ← x.log.hit g (u.2.2.1 + 1)
    let b' ← filterL (fun C => cutsRow (u.2.2.1 + 1) C && !cutsRow u.2.1 C) b
    let r' ← giveT o u a' r
    giveT o u b' r'

/-- **One term that a change cuts**: `π` the old family, `D` the new one, `V` the changes of its weights. -/
def feedItemT (π D : ℕ) (C : Term) (V : List Shift) : Item → Steps Item
  | .high cs => do
    let cs' ← alongT (fun _ (l : StandLayer) (c : Cell) => do
      let y ← c.L.top
      match y with
      | none => return c
      | some y => c.feedT (2 * D + 1) (weightsT x π C) (weightsT x D C) (l.rA y.1) (l.rC y.1) V) 0 (x.kit.stand C) cs
    return .high cs'
  | .kin Ks v => return .kin Ks v
  | .flat c => do
    let c' ← c.feedT (2 * D + 1) (weightsT x D C) V
    return .flat c'

/-- The same from the changes that the term has got; the normalized weights may stay. -/
def setItemT (π D o : ℕ) (T : Table (List Shift)) (C : Term) (i : Item) : Steps Item := do
  let l ← T.get ((C.name - o : ℕ) : ℤ)
  let V ← localT x.q.low C.dom.r₁ C.dom.r₂ x.q.n₀ x.q.n₁ (l.getD [])
  match V with
  | [] => return i
  | _ => feedItemT x π D C V i

/-- **The next family**, by the changes `L`. -/
def setT (g : Gen) (D : ℕ) (L : List Shift) (s : St) : Steps St := do
  let r ← dealT x g s.o s.a.size L
  let a ← itemsT (setItemT x s.π D s.o r.1) s.o r.2 s.a
  return { s with π := D, a := a }

/-! ### Questions -/

/-- **The searches that the state of a group keeps.** -/
def bankOf (find : ℕ → Option St) (opened : ℕ → Steps (Option (Took × Low.Versions Low.Ver))) : Bank where
  loan π := do
    let r ← opened π
    return r.map fun c => ⟨slotT c.1, seatT c.1, c.2⟩
  layer g C γ k := do
    tick
    match (find g.name).bind fun s => s.a[C.name - s.o]? with
    | some (.high cs) => match cs[γ]? with
      | some c => do
        let y ← c.L.at_ k
        return y.map fun y => ⟨c.K, y.1, some y.2⟩
      | none => return none
    | some (.kin Ks v) => return Ks[γ]?.map fun K => ⟨K, v, none⟩
    | _ => return none
  flat g C k := do
    tick
    match (find g.name).bind fun s => s.a[C.name - s.o]? with
    | some (.flat c) => c.L.at_ k
    | _ => return none

instance : Inhabited TwoVer := ⟨.inl (0, 0, noRoots)⟩

/-- **R2, R5, B5, O4: the searches for the incoming family.** -/
def names (B : ℕ) : NameTool where
  σ := TwoVer
  τ := Vec × Sw
  St := St
  start x real π g D := startT x B real π g D
  move x g D v s := moveT x g D v s
  set x g D L s := setT x g D L s
  view x find opened π t := viewT x.kit (bankOf find opened) x.q x.kit.steep π t x.log x.fx.I.d x.fx.I.e

end RangeLIS.Curve.Quest
