import RangeLIS.Curve.HClip
import RangeLIS.Curve.PDefs
import RangeLIS.Curve.SRawDefs

/-!
# One group: what its terms offer (definitions only)

**Paper:** `lem:group-points`.

Source: P1, H and H3, T2–T4.  One group between an old family of inputs and a date `s`.

| words of the text | here |
|---|---|
| "a restricted solver for `f_i^u + M_v` where `v` is its own direct matrix reference" | `Side`: `ask` (R2), `line` (one name with private changes: R2 and R3) |
| "Its raw screen and point operations … between any dates within the term" | `Side.change`: the change from the reference `v` to `s` |
| a layer of a high cell: "two high legs", the live maximum of `W_i + C⁰` for each name (R5) | `LayerS` |
| "ordinary term", with `x ≤ j` only | `LowS` |
| "polylogarithmically many terms at a node of a logarithmic depth tree", "the current generation identifiers" | `View`: the terms of one date that have a given exit; behind it `Stand`, all terms of this date (for statements only) |
| `P_C + c_C`, the allowance of a term and its age | `Stand.w`, `Stand.w'`: one number for the events, the flags and the price of one call |
| "`P_G` for an upper bound on the sum of `P_C` for the **large** terms at any one date"; "Every old-to-new age cost is either in `P_G`, zero or charged to `c`" | `View.Good.load`: what is above `κ` adds up to at most `B` |

**The inputs** are the full extended ones: below the clip `l_i` they fall with the slope `Λ` (`Family.old`).
**References** may differ from term to term; nobody asks for the date of a reference, only for `w`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First Legs low)
open RangeLIS.Curve.Pass (Probe Hit)

/-! ### One matrix with a family of names -/

/-- Scores `f_i(x) + A⁰(x, q)`, and the change of `A⁰`.  `ask i q s t`: the maximum over the sites `s … t` with its least and greatest site.  `line i s t q q'`: the name `i` alone on the sites `s … t` and the columns `q … q'`, for private changes of its weights; `start`: its first version. -/
structure Side (τ : Type) where
  ask : (i q s t : ℤ) → Steps (ℤ × ℤ × ℤ)
  line : (i s t q q' : ℤ) → Solver τ
  start : (i s t q q' : ℤ) → Steps τ
  change : Screen

/-- **The operations are right**, for names with `Name`, on the domain `S` of sites and columns; `A₀` is the reference, `A` the matrix at the date in question.  `w` bounds the masks between the two, the flags of one list and the price of one list; `m` is a second bound of the masks alone, one that a program can know. -/
structure Side.Good {τ : Type} (U : Side τ) (S : Shape) (Name : ℤ → Prop) (f A₀ A : Mat) (κ w m : ℕ) : Prop where
  ask : ∀ i q s t, Name i → (⟨s, t, q, q⟩ : Box).In S → let r := U.ask i q s t
    r.val.1 = mx s t (fun x => f i x + A₀ x q) ∧ First s t (fun x => f i x + A₀ x q) r.val.2.1 ∧ r.cost ≤ κ
  line : ∀ i s t q q', Name i → (⟨s, t, q, q'⟩ : Box).In S →
    ∃ I, (U.line i s t q q').Good (full s t q q') A₀ κ I ∧ I (U.start i s t q q').val (f i) ∧ (U.start i s t q q').cost ≤ κ
  change : U.change.Good S (fun x q => A x q - A₀ x q) κ w w
  path : ∃ c ≤ w, c ≤ m ∧ Path S c A₀ A

/-! ### Terms -/

/-- One layer: its pivots `p₀ … p₁`, the first leg with the family, for every name the live maximum of `W_i(p) + C⁰(p, j)` (`old` for all names, `live i` the version of the name `i`), and the change of the second leg. -/
structure LayerS (σ τ : Type) where
  name : ℕ
  p₀ : ℤ
  p₁ : ℤ
  first : Side τ
  old : Solver σ
  live : ℤ → Steps σ
  last : Screen

/-- A high cell `X × Z` with its layers, "keep duplicates and count empty layers". -/
structure CellS (σ τ : Type) where
  box : Box
  layers : List (LayerS σ τ)

/-- An ordinary term: the pairs `x ≤ j` of a box. -/
structure LowS (τ : Type) where
  name : ℕ
  box : Box
  side : Side τ

/-- The pairs `x ≤ j` of a box. -/
def half (z : Box) : Shape := ⟨z.r₁, z.r₂ + 1, z.c₂ + 1, fun x => max z.c₁ x⟩

/-- `p` is a contact of the pair `(x, j)` in a layer with the pivots `p₀ … p₁` and the legs `K`, for the raw score `M`. -/
def Meets (K : Legs) (p₀ p₁ : ℤ) (M : Mat) (x j p : ℤ) : Prop := (p₀ ≤ p ∧ p ≤ p₁) ∧ K.A x p + K.C p j = M x j

structure LayerS.Good {σ τ : Type} (Y : LayerS σ τ) (z : Box) (Name : ℤ → Prop) (f : Mat) (K : Legs) (κ w m : ℕ) : Prop where
  first : Y.first.Good (full z.r₁ z.r₂ Y.p₀ Y.p₁) Name f K.A0 K.A κ w m
  old : ∃ I : σ → (ℤ → ℤ) → Prop, Y.old.Good (full Y.p₀ Y.p₁ z.c₁ z.c₂) K.C0 κ I ∧
    ∀ i, Name i → I (Y.live i).val (fun p => mx z.r₁ z.r₂ fun x => f i x + K.A0 x p) ∧ (Y.live i).cost ≤ κ
  last : Y.last.Good (full Y.p₀ Y.p₁ z.c₁ z.c₂) (fun p j => K.C p j - K.C0 p j) κ w w
  path : ∃ c ≤ w, c ≤ m ∧ Path (full Y.p₀ Y.p₁ z.c₁ z.c₂) c K.C0 K.C

/-! ### All terms of one date -/

/-- What a program sees: the first and the last label of the group, and the terms that have an exit `j`. -/
structure View (σ τ : Type) where
  d : ℤ
  e : ℤ
  high : ℤ → Steps (List (CellS σ τ))
  low : ℤ → Steps (List (LowS τ))

/-- **All terms of one date, only for statements.**  `leg`: the legs of a layer; `ref`: the reference of an ordinary term; `node`: the height interval of a cell in the dyadic tree; `w`, `w'`: age and allowance; `age`: no reference is older than so many events. -/
structure Stand (σ τ : Type) where
  cells : List (CellS σ τ)
  lows : List (LowS τ)
  leg : ℕ → Legs
  ref : ℕ → Mat
  node : High.Tree (CellS σ τ)
  w : ℕ → ℕ
  w' : ℕ → ℕ
  age : ℕ

/-- The exit `j` belongs to the box. -/
def exit (j : ℤ) (z : Box) : Bool := decide (z.c₁ ≤ j ∧ j ≤ z.c₂)

open Classical in
/-- **The terms of one date are right**, for the raw scores `M` of this date and the old family `f`.
`r`: a bound for all counts that are powers of logarithms; `q`: more than so many layers in each cell, at most `miss` of them have no contact for a pair ("a fraction at least `1-η`"); `κ`: one reading; `B`: `P_G` and the ages of the large terms. -/
structure View.Good {σ τ : Type} (V : View σ τ) (G : Stand σ τ) (Name : ℤ → Prop) (f M : Mat) (Λ : ℤ) (n r q miss κ B : ℕ) : Prop where
  high : ∀ j, V.d ≤ j → j ≤ V.e → (V.high j).val = G.cells.filter (fun C => exit j C.box) ∧ (V.high j).cost ≤ κ
  low : ∀ j, V.d ≤ j → j ≤ V.e → (V.low j).val = G.lows.filter (fun Z => exit j Z.box) ∧ (V.low j).cost ≤ κ
  /-- "polylogarithmically many terms at a node" -/
  few : ∀ j, V.d ≤ j → j ≤ V.e → (G.cells.filter fun C => exit j C.box).length ≤ r ∧ (G.lows.filter fun Z => exit j Z.box).length ≤ r
  /-- "Every feasible pair is in exactly one" term: here at least one is needed -/
  cover : ∀ x j, V.d ≤ x → x ≤ j → j ≤ V.e → (∃ C ∈ G.cells, C.box.Has x j) ∨ ∃ Z ∈ G.lows, Z.box.Has x j
  cells : ∀ C ∈ G.cells, (V.d ≤ C.box.r₁ ∧ C.box.r₁ ≤ C.box.r₂) ∧ C.box.r₂ ≤ C.box.c₁ ∧ C.box.c₁ ≤ C.box.c₂ ∧ C.box.c₂ ≤ V.e
  lows : ∀ Z ∈ G.lows, V.d ≤ Z.box.r₁ ∧ Z.box.c₂ ≤ V.e
  names : ((G.cells.flatMap CellS.layers).map LayerS.name).Nodup
  layers : ∀ C ∈ G.cells, q < C.layers.length ∧ C.layers.length ≤ r
  pivots : ∀ C ∈ G.cells, ∀ Y ∈ C.layers, Y.p₁ - Y.p₀ ≤ n
  good : ∀ C ∈ G.cells, ∀ Y ∈ C.layers, Y.Good C.box Name f (G.leg Y.name) κ (G.w Y.name) G.age
  /-- "any feasible concatenation of the legs is a physical candidate", "and an ineligible one loses by the extension" -/
  below : ∀ C ∈ G.cells, ∀ Y ∈ C.layers, ∀ x j p, C.box.Has x j → Y.p₀ ≤ p → p ≤ Y.p₁ → (G.leg Y.name).A x p + (G.leg Y.name).C p j ≤ M x j
  /-- "each actual pair has a contact in at least `1-η` of the layers" -/
  hit : ∀ C ∈ G.cells, ∀ x j, C.box.Has x j → (C.layers.countP fun Y => decide ¬∃ p, Meets (G.leg Y.name) Y.p₀ Y.p₁ M x j p) ≤ miss
  /-- the slope of the continued inputs is large enough for the first legs -/
  slope : ∀ C ∈ G.cells, ∀ Y ∈ C.layers, ∀ x p, C.box.r₁ ≤ x → x < C.box.r₂ → Y.p₀ ≤ p → p ≤ Y.p₁ → (G.leg Y.name).A0 x p - Λ ≤ (G.leg Y.name).A0 (x + 1) p
  /-- "a logarithmic depth tree of height intervals, with disjoint intervals at a depth and `X, Z` contained in the node's interval" -/
  deep : ∀ C ∈ G.cells, G.node.dep C < r
  inside : ∀ C ∈ G.cells, (G.node.lo C ≤ C.box.r₁ ∧ C.box.r₂ ≤ G.node.hi C) ∧ G.node.lo C ≤ C.box.c₁ ∧ C.box.c₂ ≤ G.node.hi C
  apart : ∀ C ∈ G.cells, ∀ C' ∈ G.cells, G.node.dep C = G.node.dep C' → (G.node.lo C = G.node.lo C' ∧ G.node.hi C = G.node.hi C') ∨ G.node.hi C < G.node.lo C' ∨ G.node.hi C' < G.node.lo C
  sharing : ∀ C ∈ G.cells, (G.cells.filter fun C' => decide (G.node.dep C' = G.node.dep C ∧ G.node.lo C' = G.node.lo C ∧ G.node.hi C' = G.node.hi C)).length ≤ r
  ordinary : ∀ Z ∈ G.lows, Z.side.Good (half Z.box) Name f (G.ref Z.name) M κ (G.w' Z.name) G.age
  load : ((G.cells.flatMap CellS.layers).map fun Y => G.w Y.name - κ).sum + (G.lows.map fun Z => G.w' Z.name - κ).sum ≤ B

/-! ### The two families of inputs -/

/-- The names `a … n₁`; `f₀`: the old inputs `f_i^u`; `f₁`: the inputs at the date in question; both on `l_i ≤ x ≤ e`. -/
structure Family where
  a : ℤ
  n₁ : ℤ
  d : ℤ
  e : ℤ
  l : ℤ → ℤ
  f₀ : Mat
  f₁ : Mat
  Λ : ℤ

namespace Family

variable (Φ : Family)

def Name (i : ℤ) : Prop := Φ.a ≤ i ∧ i ≤ Φ.n₁

/-- "On its fixed domain `x ≥ l_i`". -/
def dom : Shape := ⟨Φ.a, Φ.n₁ + 1, Φ.e + 1, Φ.l⟩

/-- The old inputs with their steep continuation. -/
def old : Mat := low Φ.l Φ.Λ Φ.f₀

/-- The correction of the name `i`. -/
def turn (i x : ℤ) : ℤ := Φ.f₁ i x - Φ.f₀ i x

/-- **What is assumed of the inputs**: "At both dates the family satisfies the order assumption of H, and `l_i` is nondecreasing.  Between the two families allow `k` masks in H", through families with increasing differences. -/
structure Good (n k : ℕ) : Prop where
  small : Φ.n₁ - Φ.a ≤ n ∧ Φ.d ≤ Φ.e ∧ Φ.e - Φ.d ≤ n
  /-- a raw score loses at most one for each label, so the continuation below the clip loses strictly -/
  steep : 2 ≤ Φ.Λ
  clip : ∀ i i', Φ.a ≤ i → i ≤ i' → i' ≤ Φ.n₁ → Φ.d ≤ Φ.l i ∧ Φ.l i ≤ Φ.l i' ∧ Φ.l i' ≤ Φ.e
  way : High.Way Φ.dom k Φ.f₀ Φ.f₁
  steps : ∀ i x, Φ.Name i → Φ.l i ≤ x → x < Φ.e → Φ.f₀ i (x + 1) - Φ.f₀ i x ≤ Φ.Λ ∧ Φ.f₁ i (x + 1) - Φ.f₁ i x ≤ Φ.Λ

/-- The score that the name `i` maximizes at the exit `j`. -/
def goal (M : Mat) (i j x : ℤ) : ℤ := Φ.f₁ i x + M x j

/-- **A right request**: the pair, a site interval that contains the least optimizer, and the runs of the correction there. -/
structure Asked (M : Mat) (p : Probe) : Prop where
  name : Φ.Name p.i
  pair : Φ.l p.i ≤ p.j ∧ p.j ≤ Φ.e
  sites : Φ.l p.i ≤ p.x₀ ∧ p.x₀ ≤ p.x₁ ∧ p.x₁ ≤ Φ.e
  holds : ∀ x, First (Φ.l p.i) p.j (Φ.goal M p.i p.j) x → p.x₀ ≤ x ∧ x ≤ p.x₁
  runs : Splits (Φ.turn p.i) p.x₁ p.x₀ p.runs

/-- Listing and internal variation of one request. -/
def weight (p : Probe) : ℕ := p.runs.length + vary (Φ.turn p.i) p.x₀ p.x₁

end Family

/-- The pairs `d ≤ x ≤ j ≤ e`. -/
def pairs (d e : ℤ) : Shape := ⟨d, e + 1, e + 1, fun x => x⟩

/-! ### Contacts -/

open Classical in
/-- **A right note** for the edge `(x, j)`: a list of (layer, first contact); every entry is a layer of a high cell with this pair, no layer is there twice, and in a cell with the pair at most `miss` layers have no entry. -/
structure Noted {σ τ : Type} (G : Stand σ τ) (M : Mat) (miss : ℕ) (x j : ℤ) (con : Notes ℕ) : Prop where
  once : (con.map Prod.fst).Nodup
  here : ∀ c ∈ con.map Prod.fst, ∃ C ∈ G.cells, C.box.Has x j ∧ c ∈ C.layers.map LayerS.name
  first : ∀ C ∈ G.cells, C.box.Has x j → ∀ Y ∈ C.layers, ∀ s, List.lookup Y.name con = some s → IsLeast {p | Meets (G.leg Y.name) Y.p₀ Y.p₁ M x j p} s
  most : ∀ C ∈ G.cells, C.box.Has x j → (C.layers.countP fun Y => decide (List.lookup Y.name con = none)) ≤ miss

/-- What is answered to a request: the value, the least site, the contacts. -/
def Told {σ τ : Type} (Φ : Family) (G : Stand σ τ) (M : Mat) (miss : ℕ) (i j : ℤ) (a : Hit (Notes ℕ)) : Prop :=
  a.val = mx (Φ.l i) j (Φ.goal M i j) ∧ First (Φ.l i) j (Φ.goal M i j) a.site ∧ Noted G M miss a.site j a.note

/-! ### Numbers -/

/-- Numbers that a program knows: `2 ^ d` is more than every axis, `2 ^ D` more than the number of different requests, `2 ^ L` more than every number of pivots and every budget.  All three are logarithms of powers of `n`; bounds like `r` and `κ` are not known to a program. -/
structure Nums where
  d : ℕ
  D : ℕ
  L : ℕ

structure Nums.Good {σ τ : Type} (N : Nums) (G : Stand σ τ) (n k r q miss : ℕ) : Prop where
  axis : 2 * n + 2 ≤ 2 ^ N.d ∧ N.d ≤ DynLIS.CubeOuter.lg n + 1
  requests : 2 * n + 2 < 2 ^ N.D
  /-- only the masks of the inputs and the events back to a reference: both have a bound by a power of `n` that the program knows -/
  limit : n + 2 ≤ 2 ^ N.L ∧ 100 * (N.D + 1) * (2 * k + 4 * G.age + 1) ≤ 2 ^ N.L
  /-- "`(2 + ⌈log₂(1+b₀)⌉) η < 1`" -/
  dense : (N.D + 1) * miss ≤ q
  small : N.D ≤ r ∧ N.L ≤ r

end RangeLIS.Curve.One
