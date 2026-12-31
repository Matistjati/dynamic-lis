import RangeLIS.Curve.TList
import RangeLIS.Curve.SPack
import RangeLIS.Curve.SRawGood

/-!
# The raw test of one group between two dates, from T5 — the program and the statement

**Paper:** `lem:row-screen`, `cor:row-long`, `lem:dates`.

"apply T5 separately to the whole groups"; "Apply T5 once per such list up to logarithms.  A role … uses the raw two-date difference of its own slab, so receives its **own** event count for flags."

| text | here |
|---|---|
| T5, the retired regions of the partition at `u`: one screen for all of them together | `quietT`: `lostT` (T5) **once** for each of the two date lists |
| T5, "For a generation alive throughout, list only its touched terms" | `changedT`; `serve C`: the services of a touched term, an ordinary one or a high cell |
| S4, the tests for these terms | `rawT` |
| "(12) adds at most the price of (15)" | `GroupTestGood`: the allowance is `(u, t]`-events and `Σ P_C` over the touched terms at `u` and at `t` (`History.used`), once |

**Why both lists are tested by `lostT`, and the terms by `rawT`.**  `T_t - T_u` is the sum of the part in retired regions (`History.lost`) and the part in touched terms of generations that live through.  No high cell of the second kind meets a retired region.  So `rawT` may ignore the retired regions, if the factor is taken without them (`Factor.less`), and the two results add up (`TestAt.add`).
**A box that is one point** has passed in any case; so a repeated box of an ordered list does not count twice.
**Hypotheses.**  `Services.Good` (T1–T3), and `TermOk` for the touched terms: the screens of T2 for two dates inside one generation, the runs on the four lines, the layers of the cell.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)
open Steps

variable {ι : Type}

/-- The services of one touched term. -/
inductive TermS (ι : Type)
  | usual (z : UsualS)
  | high (h : HighS ι)

/-- The two kinds apart. -/
def sortOutT : List (TermS ι) → Steps (RawS ι)
  | [] => do tick; return ⟨[], []⟩
  | .usual z :: L => do
    tick
    let R ← sortOutT L
    return ⟨z :: R.usual, R.high⟩
  | .high h :: L => do
    tick
    let R ← sortOutT L
    return ⟨R.usual, h :: R.high⟩

/-- Every copy of a packed box gets its answer. -/
def spreadBoxT : List (Box × ℕ) → List Bool → Steps (List Bool)
  | x :: G, b :: B => do
    tick
    let c ← replicateL x.2 b
    let r ← spreadBoxT G B
    appendL c r
  | _, _ => do tick; return []

variable {ν : Type}

/-- **The retired regions**, at one of the two date lists: has the box a constant for `lost u t`? -/
def quietT (Q : Services) (y : ℕ → ℤ) (u t : ℕ) (d : Bool) (L : List (Case ν)) : Steps (List Bool) := do
  let B ← mapL (fun x : Case ν => x.box d) L
  let G ← packT B
  let K ← mapL Prod.fst G
  let V ← lostT Q y u t K
  let A ← zipT (fun (b : Box) (o : Option ℤ) => o.isSome || b.isPoint) K V
  spreadBoxT G A

/-- The services of the touched terms of the generations that live through. -/
def listedT (Q : Services) (serve : Term → Steps (TermS ι)) (y : ℕ → ℤ) (u t : ℕ) : Steps (RawS ι) := do
  let r ← changedT Q y u t
  let S ← traverseL (fun q : Touched => serve q.C) r.1
  sortOutT S

/-- **The raw test of a group between the dates `u ≤ t`.** -/
def gapT [DecidableEq ι] (Q : Services) (serve : Term → Steps (TermS ι)) (y : ℕ → ℤ) (u t : ℕ) (L : List (Case (Notes ι))) : Steps (List Bool) := do
  let R ← listedT Q serve y u t
  let a ← quietT Q y u t false L
  let b ← quietT Q y u t true L
  let c ← rawT R L
  let ab ← zipT (fun a b => a && b) a b
  zipT (fun a b => a && b) ab c

/-! ### What is assumed -/

/-- The factor `f` is the group between `u` (`false`) and `t` (`true`). -/
structure Between (f : Factor) (G : History) (u t : ℕ) : Prop where
  dom : ∀ x j, f.F x j ↔ G.d ≤ x ∧ x ≤ j ∧ j ≤ G.e
  first : ∀ x j, f.F x j → f.M false x j = G.T u x j
  last : ∀ x j, f.F x j → f.M true x j = G.T t x j

/-- A touched term of a generation that lives through `(u, t]`. -/
def Lasting (G : History) (u t : ℕ) (C : Term) : Prop := ∃ g ∈ G.V u, g ∈ G.V t ∧ C ∈ g.terms ∧ 0 < G.count C.dom u t

/-- The allowance of a term with `c` events, `κ (P_C + c + 1)`, as in `Tests`. -/
def dues (κ p c : ℕ) : ℕ := κ * (p + c + 1)

/-- **The services of the touched term `C` are right**, for `c` events on it between the two dates: at most `φ c` flags of a screen, and `κ (m + 1) + κ (P_C + c + 1)` steps on `m` boxes. -/
def TermOk (f : Factor) (lay : ι → Layer) (κ φ q : ℕ) (C : Term) (p c : ℕ) : TermS ι → Prop
  | .usual z => z.box = C.dom ∧ z.screen.Good (boxS C.dom) (onF f.F f.gain) κ (φ * c) (dues κ p c)
  | .high h => h.box = C.dom ∧ ((h.cell lay).Good f ∧ h.layers.length ≤ q) ∧
      (∀ l ∈ h.layers, (∀ x p', (lay l.name).FA x p' → l.p₀ ≤ p' ∧ p' ≤ l.p₁) ∧ l.first.Good (full h.box.r₁ h.box.r₂ l.p₀ l.p₁) (onF (lay l.name).FA (lay l.name).first.gain) κ (φ * c) (dues κ p c) ∧
        l.last.Good (full l.p₀ l.p₁ h.box.c₁ h.box.c₂) (onF (lay l.name).FC (lay l.name).last.gain) κ (φ * c) (dues κ p c)) ∧
      ∀ s : Bool, (Runs (fun x => f.gain x (if s then h.box.c₂ else h.box.c₁)) h.box.r₁ h.box.r₂ (h.edge false s).val ∧ Runs (fun j => f.gain (if s then h.box.r₂ else h.box.r₁) j) h.box.c₁ h.box.c₂ (h.edge true s).val) ∧
        ∀ a, (h.edge a s).cost ≤ dues κ p c ∧ (h.edge a s).val.length ≤ dues κ p c

/-- The contacts of a listed cell, as S2 needs them. -/
def GroupNote [DecidableEq ι] (Q : Services) (serve : Term → Steps (TermS ι)) (y : ℕ → ℤ) (u t : ℕ) (f : Factor) (lay : ι → Layer) (q : ℕ) : Bool → ℤ → ℤ → Notes ι → Prop :=
  NoteOk (listedT Q serve y u t).val f lay q

/-- All events of `(u, t]`, with the number of regions and terms that see one. -/
def seen (G : History) (w u t : ℕ) : ℕ := (t - u) * G.levels * (w + 1)

/-- **The raw test of one group.**  `n` bounds the labels and the events with their terms.
The failures are bounded by the events **of this group** between the two dates; the allowance has them and `Σ P_C` over the touched terms in use at the two dates, each once. -/
def GroupTestGood (P : Price) : Prop := ∀ (ι : Type) [DecidableEq ι] (f : ℕ → Factor) (k : ℕ) (G : History) (w κ φ q n u t : ℕ) (PC : Term → ℕ) (Q : Services) (serve : Term → Steps (TermS ι)) (lay : ι → Layer),
  G.Good w → Q.Good G n κ φ PC → u ≤ t → Between (f k) G u t → (∀ C, Lasting G u t C → (serve C).cost ≤ κ ∧ TermOk (f k) lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val) →
  4 * (G.e - G.d) + 1 ≤ n → seen G w u t ≤ n →
  TestGood f (fun _ => GroupNote Q serve G.y u t (f k) lay q) k (gapT Q serve G.y u t) (40 * (q + 1) * (φ + 1) * seen G w u t) (P.unit n κ * (q + 1) ^ 2)
    (P.unit n κ * (q + 1) ^ 2 * (seen G w u t + G.used PC u t u + G.used PC u t t + 1))

end RangeLIS.Curve
