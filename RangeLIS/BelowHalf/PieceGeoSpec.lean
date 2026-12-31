module

public import RangeLIS.BelowHalf.PieceTermDefs

/-!
# Part 7: between the geometry and the names, the statements

The proof of `PieceGood` has three parts that do not wait for each other.

1. **`TermGood`** (`PieceTermDefs.lean`): one name in one term, from the cells of part 5.
2. **`GeoGood`** (here): `build`, `raw`, `edit` of `PieceDefs.lean`, from the imported indices (`LegsGoodS`, `ShortGoodS`), the selectors of the grid (`ShortSel`, `LegSel`), the partition of
   part 6 and the masks of part 3. No name occurs.
3. **`NamesGood`** (here): `name`, `ask`, `shift`, `apply` of `PieceNameDefs.lean`, from `TermGood`, the partition and `Meet.seek_none`, `Meet.union_iff`.

What 2 gives to 3 are three predicates: `Laidout` (the installation), `Shows` (a version of the geometry), `Brings` (a ticket). Their `κ` is a price; the readers of the inputs cost `A.κ`,
those of an index and of a selector are in `κ`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Price lg)

variable {σs σl : Type}

/-- The layers of a term. -/
def Setup.layers (A : Setup) (e : Entry) : List (List Point) := (layersS A.q.B A.q.ws e.pts).val.2

/-- **The installation** has the partition, and for each term right selectors. -/
structure Laidout (K : Inner σs σl) (A : Setup) (κ : ℕ) (s : Inst σs σl) : Prop where
  part : s.p = A.q.part A.Z₀
  range : ∀ e ∈ s.p.entries, s.birth.lo ≤ e.id ∧ (e.id : ℤ) ≤ s.birth.hi
  size : s.birth.lo ≤ s.birth.hi ∧ s.birth.hi - s.birth.lo ≤ (((perNode A.q.B A.q.n + 1) * (lg A.q.n * A.q.n) + 1 : ℕ) : ℤ)
  births : ∀ e ∈ s.p.entries, (s.birth.get e.id).cost ≤ κ ∧ ∃ B, (s.birth.get e.id).val = some B ∧ (e.term.kind = .high ↔ ∃ Ls, B.1 = .high Ls) ∧
    Fixed K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) B

/-- **A version of the geometry** reads the scores of the points `Z`, in every term. -/
def Shows (K : Inner σs σl) (A : Setup) (κ : ℕ) (s : Inst σs σl) (g : Geo σs σl) (Z : List Point) : Prop :=
  ∀ e ∈ s.p.entries, (geoAt s g e.id).cost ≤ κ ∧ ∃ G, (geoAt s g e.id).val = some G ∧ ∀ B, (s.birth.get e.id).val = some B → Eyes K A.q e.term κ Z B.1 G

/-- No score of the term changes, also not to or from the marks of its layers `Ms`. (For marks above the span this would be false.) -/
def Still (q : Spot) (t : Term) (Ms : List (List Point)) (Z Z' : List Point) : Prop := Rests (q.matS Z t) (q.matS Z' t) ∧
  ∀ ps : Array Point, ps.toList ∈ Ms → Rests (q.matA Z t ps) (q.matA Z' t ps) ∧ Rests (q.matB Z t ps) (q.matB Z' t ps)

/-- **A ticket**: both versions, and the masks of the terms in its list; the scores of the other terms do not change. -/
structure Brings (K : Inner σs σl) (A : Setup) (κ : ℕ) (s : Inst σs σl) (t : Ticket σs σl) (up : Bool) (Z Z' : List Point) : Prop where
  dir : t.up = up
  turns : ∃ z, Turns up z Z Z'
  holds : A.q.Holds Z ∧ A.q.Holds Z'
  old : Shows K A κ s t.g Z
  new : Shows K A κ s t.g' Z'
  few : t.ts.length ≤ perNode A.q.B A.q.n * lg A.q.n + 1
  ids : (t.ts.map fun x => x.1.id).Nodup
  hit : ∀ x ∈ t.ts, x.1 ∈ s.p.entries ∧ ∀ B, (s.birth.get x.1.id).val = some B → TermTick A.q x.1.term κ up Z Z' B.1 x.2
  rest : ∀ e ∈ s.p.entries, (∀ x ∈ t.ts, x.1.id ≠ e.id) → Still A.q e.term (A.layers e) Z Z'

/-- **Chunk 2, the geometry.** `Inv` is chosen by the proof: for every term the states of its indices belong to the points of its span. -/
def GeoGood (K : Inner σs σl) (Inv : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop) (P : Price) : Prop :=
  ∀ A : Setup, A.Good → let q := A.q; let κ := P.unit q.n A.κ; let u := q.unit P A.κ
    (let r := build K q A.I A.Z₀; (Laidout K A κ r.val.1 ∧ Inv A r.val.1 r.val.2 A.Z₀ 0) ∧ r.cost ≤ u * (A.Z₀.length + q.T)) ∧
    ∀ (s : Inst σs σl) (g : Geo σs σl) (Z : List Point) (age : ℕ), Laidout K A κ s → Inv A s g Z age →
      (q.Holds Z ∧ Shows K A κ s g Z) ∧
      (Covered q A.Z₀ Z → ∀ i j, q.a ≤ i → i ≤ j → j ≤ q.b → let r := raw K q s g i j; r.val = strip Z q.x₀ q.x₁ i j ∧ r.cost ≤ u * (A.Z₀.length / q.T + 1)) ∧
      ∀ z up Z', age < q.T → Turns up z Z Z' → q.Holds Z' → let r := edit K q s g z up
        (Inv A s r.val.1 Z' (age + 1) ∧ Brings K A κ s r.val.2 up Z Z') ∧ r.cost ≤ u * (q.T + A.Z₀.length / q.T)

/-- **Chunk 3, the names.** `V` is chosen by the proof: the version `v` of the name `i` is right for the vector `β` and the points `Z`. -/
def NamesGood (K : Inner σs σl) (V : Setup → ℕ → Inst σs σl → ℤ → (ℤ → ℤ) → List Point → Name → Prop) (P : Price) : Prop :=
  ∀ (A : Setup) (κ : ℕ) (s : Inst σs σl), A.Good → A.κ ≤ κ → Laidout K A κ s → let q := A.q; let I := A.I; let W := A.W; let u := q.unit P κ
    ∀ i, q.n0 ≤ i → i ≤ q.n1 →
      (let r := name q I s i; V A κ s i (W.F i) A.Z₀ r.val ∧ r.cost ≤ u) ∧
      ∀ (Z : List Point) (g : Geo σs σl) (β : ℤ → ℤ) (v : Name), q.Holds Z → Shows K A κ s g Z → V A κ s i β Z v → Covered q A.Z₀ Z →
        (∀ j, W.lo i ≤ j → j ≤ q.b → let r := ask K q I s g v j
          (q.Out Z (W.lo i) β j r.val.1 ∧ IsLeast {t | q.Wins Z (W.lo i) β j t} r.val.2.1 ∧ IsGreatest {t | q.Wins Z (W.lo i) β j t} r.val.2.2) ∧ r.cost ≤ u) ∧
        (∀ up c d, let r := shift K q I s g v up c d
          (V A κ s i (shifted up c d β) Z r.val.1 ∧ q.Moves (W.lo i) up Z Z β (shifted up c d β) r.val.2) ∧ r.cost ≤ u) ∧
        ∀ (t : Ticket σs σl) (up : Bool) (Z' : List Point), Brings K A κ s t up Z Z' → Covered q A.Z₀ Z' → let r := apply K q I s t v
          (V A κ s i β Z' r.val.1 ∧ q.Moves (W.lo i) up Z Z' β β r.val.2) ∧ r.cost ≤ u

end RangeLIS.BelowHalf.Piece
