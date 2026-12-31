import RangeLIS.Curve.IStep
import RangeLIS.Curve.WCStab

/-!
# The capture of one group for O3 (definitions only)

**Paper:** `lem:opening`.

Source: O3 ("assume direct entries in every ordinary term and on both legs of every high layer in these groups"), D2 (24), D1, table, "Save or private direct work".  The parent's program `openT` gets a `Low.Block` from here.

| text | here |
|---|---|
| "A current list of terms, nodes, and layers can be enumerated in its size up to logarithms" | `LogKit.all`; `captureT` goes through the generations in use, their terms, and the layers of a high term |
| "direct entries in every ordinary term and on both legs of every high layer" | `TermKit.grab`, once for each term; its readers `TermKit.mat`, `TermKit.leg` |
| "For an ordinary term use R2 on its sites with the fixed raw scores" | `flatOf`: a `Low.Plain`, zero below the diagonal continued with the slope `4 n + 4` |
| "For **each nonempty** high layer … a second switch tree on all its pivots" | `layerOf`: a `Low.Layered`; `itemsT` leaves out the empty layers |
| "Only terms spanning an internal boundary need a visit, found by height-path search"; "terms incident to its terminal" | the two trees `exits`, `cuts` (`WCStab.lean`) over the numbers of the captured terms |
| which old term a version belongs to | `slotT`, `seatT`: a term and a layer are found among the few with the same first exit |

A `Took` is closed data: the direct readers of the terms in a list, and two search trees.  The only reader of the state in it is `heightT`: it reads the pivots of a layer, which are fixed at the birth of the layer and never overwritten, so it stays valid.  So "discarding the other results and changing no clock" is free.
`Captures`: what the step program must do with these programs; for the composed `Φ` all fields but `size_play` are true by definition.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Mat)

/-- One term of the sweep: the term of the group, the number of its layer (`0` for a flat term), and its searches. -/
abbrev Item := Term × ℕ × Slot

/-- **What a capture keeps.**  `2 ^ h` is more than every label. -/
structure Took where
  list : Array Item
  h : ℕ
  exits : Stab
  cuts : Stab

/-! ### The searches of one term -/

/-- A raw score, continued behind the diagonal with the slope `Λ`. -/
def steepT (Λ : ℤ) (e : Entry) : Entry := fun x j => do
  tick
  if x ≤ j then e x j else return -Λ * (x - j)

/-- An ordinary term, or the low crossing. -/
def flatOf (n h : ℕ) (C : Term) (e : Entry) : Low.Plain := ⟨C.dom.r₁, C.dom.r₂, C.dom.c₁, C.dom.c₂, h, steepT (4 * n + 4) e⟩

/-- The height of a pivot: a reader of the cell of `C`, which is looked up here; it stays in the capture. -/
def heightT (T : TermKit) (C : Term) (γ : ℕ) : ℤ → Steps ℤ := let m := T.mark C γ; fun q => do
  let c ← m q
  return c.2

/-- The layer number `γ`. -/
def layerOf (T : TermKit) (C : Term) (γ : ℕ) (l : StandLayer) (e : Entry × Entry) : Low.Layered := ⟨C.dom.r₁, C.dom.r₂, C.dom.c₁, C.dom.c₂, l.p₀, l.p₁, l.d, e.1, e.2, heightT T C γ⟩

/-- The nonempty layers of a high term, numbered from `γ`; `G` are its direct data. -/
def itemsT (T : TermKit) (C : Term) (G : T.Grab) : ℕ → List StandLayer → Steps (List Item)
  | _, [] => do tick; return []
  | γ, l :: E => do
    tick
    let R ← itemsT T C G (γ + 1) E
    if l.p₀ ≤ l.p₁ then return (C, γ, .inr (layerOf T C γ l (T.leg G γ))) :: R else return R

/-- One term of the group: its private direct data, and the searches on them. -/
def takeT (n h : ℕ) (T : TermKit) (t : ℕ) (C : Term) : Steps (List Item) := do
  tick
  let G ← T.grab C t
  if T.high C then itemsT T C G 0 (T.stand C) else return [(C, 0, .inl (flatOf n h C (T.mat G)))]

/-! ### The whole capture -/

/-- The first `h` with `n < 2 ^ h`; `p = 2 ^ h` so far, `m` bounds the number of rounds and costs nothing. -/
def growT (n : ℕ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, h, _ => do tick; return h
  | m + 1, h, p => do
    tick
    if n < p then return h else growT n m (h + 1) (2 * p)

/-- The exits of an item, and the sites with a boundary before them inside its rows. -/
def exitsOf (x : Item) : ℤ × ℤ := (x.1.dom.c₁, x.1.dom.c₂)
def cutsOf (x : Item) : ℤ × ℤ := (x.1.dom.r₁ + 1, x.1.dom.r₂)

/-- **The private direct data of all terms in use at the date `t`.**  `n`: the number of labels of the file. -/
def captureT (n : ℕ) (L : LogKit) (T : TermKit) (t : ℕ) : Steps Took := do
  let h ← growT n (n + 1) 0 1
  let V ← L.all t
  let X ← bindT (fun g => bindT (takeT n h T t) g.terms) V
  let A ← toArrayL X
  let E ← Stab.fillT h exitsOf X 0 .nil
  let R ← Stab.fillT h cutsOf X 0 .nil
  return ⟨A, h, E, R⟩

/-! ### Its use -/

def noTerm : Item := (⟨0, ⟨0, 0, 0, 0⟩⟩, 0, .inl ⟨0, 0, 0, 0, 0, fun _ _ => return 0⟩)

/-- One read of the array. -/
def slotT (c : Took) (m : ℕ) : Item := c.list.getD m noTerm

def opsOf : Slot → Low.TermOps Low.Ver
  | .inl Q => Q.ops
  | .inr Q => Q.ops

/-- **The searches of O3 for the group.** -/
def blockT (c : Took) : Low.Block Low.Ver where
  N := c.list.size
  term m := opsOf (slotT c m).2.2
  ends j := Stab.askT c.h 0 c.exits j
  across x := Stab.askT c.h 0 c.cuts x

/-- The first of the listed numbers that belongs to the layer `γ` of the term with the name `i`. -/
def pickT (c : Took) (i γ : ℕ) : List ℕ → Steps ℕ
  | [] => do tick; return 0
  | m :: L => do
    tick
    if (slotT c m).1.name = i ∧ (slotT c m).2.1 = γ then return m else pickT c i γ L

/-- **The number of a term and a layer in the block**, among the items with its first exit. -/
def seatT (c : Took) (C : Term) (γ : ℕ) : Steps ℕ := do
  let L ← Stab.askT c.h 0 c.exits C.dom.c₁
  pickT c C.name γ L

/-! ### Meaning -/

/-- The matrix that a reader gives. -/
def valsOf (e : Entry) : Mat := fun i j => (e i j).val

/-- The version `s` of an item has the weights `w`, for the matrices of its readers. -/
def isOf : Slot → Low.Ver → (ℤ → ℤ) → Prop
  | .inl Q, s, w => Low.OneIs Q.a Q.slab (valsOf Q.a) s.one w
  | .inr Q, s, w => Q.Is (valsOf Q.a) (valsOf Q.c) s w

def meansT (c : Took) (m : ℕ) : Low.Ver → (ℤ → ℤ) → Prop := isOf (slotT c m).2.2

/-- **The step uses these programs.**  `took`: how a `Cap` of the step is a `Took`; `size`: the number `n` of the file, which the state has kept since the birth. -/
structure Captures (Φ : Step) (Ψ : Sense Φ) where
  took : ∀ {N : Num} {A A' : Maker}, (Φ.make N A A').Cap → Took
  size : ∀ {N : Num} {A A' : Maker}, (Φ.make N A A').State → ℕ
  size_play : ∀ {N : Num} {A A' : Maker} (r : Script (Φ.make N A A')) (sd : Seed) (k : ℕ), size (r.play sd k) = sd.n
  capture : ∀ {N : Num} {A A' : Maker} (s : (Φ.make N A A').State) (t : ℕ), let R := captureT (size s) (Φ.log s) (Φ.terms s) t
    took ((Φ.make N A A').capture s t).val = R.val ∧ ((Φ.make N A A').capture s t).cost = R.cost
  block : ∀ {N : Num} {A A' : Maker} (c : (Φ.make N A A').Cap), (Φ.make N A A').block c = blockT (took c)
  slot : ∀ {N : Num} {A A' : Maker} (c : (Φ.make N A A').Cap), Φ.slot c = slotT (took c)
  seat : ∀ {N : Num} {A A' : Maker} (c : (Φ.make N A A').Cap), Φ.seat c = seatT (took c)
  means : ∀ (N : Num) {A A' : Maker} (Z : Spec A) (Z' : Spec A') (c : (Φ.make N A A').Cap), (Ψ.of N Z Z').means c = meansT (took c)

end RangeLIS.Curve.Ind
