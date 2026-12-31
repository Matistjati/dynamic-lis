import RangeLIS.Curve.PCellGood

/-!
# D4, one high cell of a large crossing: the list of the statements

**Paper:** `lem:high-step`.

The end is `Comp.HighOk B highTool` (`CContracts.lean`).  Every line is one theorem; `Env` has the hypotheses of `HighOk`, nothing else is assumed.

| statement | text |
|---|---|
| `PicksOk` | B3, (23): the layers, `r V ≲ S`, `r S ≲ S + p` |
| `BirthOk` | D3, P5, D4 "at birth", (34) |
| `HitOk`, `RestOk` | D6, "update physical children before their parent"; a date without an event of the span |
| `AdoptOk` | D4, "one adoption", and its price (30) |
| `CloseOk` | T3 at the retirement, (11) |
| `NearOk` | (17) between two dates of a period, with the price (31) |
| `LegsOk`, `StandOk` | T2: `Adopted.Good` for both legs, `Standing` |
| `GrabOk` | (30), a private capture |
| `ShiftsOk` | "the per-pivot changes" of an adoption, `turned`, `quiet` |
| `GeoOk`, `SameOk` | pivots, points, legs; what stays the same in later states |
| `BillOk` | (26)–(28), (33): the sum over all groups through the life |
| `HighOk` | all together |

**Constants.**  `L ^ e` with `L = 2 (log n + 1)` is for reading (`κ₀` of the groups is `≥ L ^ b`, `b` later than `e`); `K'` is for all that depends on the groups.  **A price `x` is always bounded as `x S ≤ K' p` or `x ≤ K' (S + p)`**, with `p = S² y`: so (30) is `≲ S y`, and a period of `H = ⌈y⌉` events pays an adoption.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.BelowHalf.Meet (Mat)
open Comp
open RangeLIS.BelowHalf.Sel (Marks)

/-- `L ^ e`. -/
abbrev small (W : Truth) (e : ℕ) : ℕ := (2 * bits W.n) ^ e

/-- **The form of all statements**: for every exponent `e ≥ e₀` of the readers there is a `b` such that `P` is true in every step whose numbers have the slack `L ^ b`. -/
def Always (B : ℕ) (P : ∀ (_p : Par) (_st : Stage) (_k : ℕ × ℕ) (_κ₀ _κ _K' : ℕ) (A : Maker) (_Z : Spec A) (_W : Truth) (_I : Place) (_q : Plot) (_v : ℕ), Prop) : Prop :=
  ∃ e₀, ∀ e ≥ e₀, ∃ b, ∀ (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Place) (q : Plot) (v : ℕ),
    Env B b p st k κ₀ K K₁ K' A Z W I q v → P p st k κ₀ (small W e) K' A Z W I q v

variable (B : ℕ)

/-! ### Birth -/

/-- **B3 at the birth**: one layer for each draw, none empty; decreasing slots, increasing heights, all in the span; (23). -/
def PicksOk : Prop := Always B fun _ st _ _ _ K' _ _ W I q _ =>
  (picks q).length = W.Q ∧ ∀ P ∈ picks q, (P ≠ [] ∧ P.length ≤ W.n ∧ P.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2) ∧ (∀ c ∈ P, c ∈ (home I q).pop W q.D) ∧
    P.length * st.N.V ≤ K' * st.N.S ∧ P.length * st.N.S ≤ K' * (st.N.S + q.p)

/-- **The birth of the cell**: D3 for both flanks of each layer, the starting trees, the static scores, the groups with their first families. -/
def BirthOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q _ => let r := birthT (A := A) q
  r.val.Good Z W p k κ₀ B κ I q q.D ∧ r.val.turned = none ∧ ∃ X, r.val.Bill Z W p k κ₀ I q q.D X ∧ r.cost ≤ K' * (st.N.S + q.p) + X

/-! ### Events -/

/-- The dates `T` belong to the logs at the date `D`: no version is missing. -/
def Due (T : ℕ → ℕ) (D m : ℕ) : Prop := ∀ i, T i ≤ D ↔ i ≤ m

/-- **The event `v` at the date `D` in the span, before an adoption**: the groups over its slot, in both orientations, and the logs. -/
def HitOk : Prop := Always B fun p _ k κ₀ κ _ A Z W I q now => ∀ (L : Layer A) (T : ℕ → ℕ) (D : ℕ) (v : Ev), q.D < D → D ≤ now → (home I q).own W (D - 1) D = [v] →
  L.Good Z W p k κ₀ B κ I q T (D - 1) → Due T D L.two.log.size → let r := L.hitT q.fx D v
  r.val.Good Z W p k κ₀ B κ I q T D ∧ (r.val.lay = L.lay ∧ r.val.two.log.size = L.two.log.size) ∧ ∀ X, L.Bill Z W p k κ₀ T (D - 1) X → ∃ X', r.val.Bill Z W p k κ₀ T D X' ∧ X + r.cost ≤ X' + κ

/-- **A date without an event in the span** changes nothing. -/
def RestOk : Prop := Always B fun p _ k κ₀ κ _ A Z W I q now => ∀ (c : Cell A) (D X : ℕ), q.D < D → D ≤ now → (home I q).own W (D - 1) D = [] →
  c.Good Z W p k κ₀ B κ I q (D - 1) → c.Bill Z W p k κ₀ I q (D - 1) X → c.Good Z W p k κ₀ B κ I q D ∧ c.Bill Z W p k κ₀ I q D X

/-- **D4, one adoption of a layer** at the date `D`, `H` events after the last one: all profiles move, every group gets its new family, the changes at the last cut with their index, the edge trees.  Its price, **the new families of all groups included**, is `≲ S y`, (30). -/
def AdoptOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (L : Layer A) (T T' : ℕ → ℕ) (D : ℕ), q.D < D → D ≤ now → L.Good Z W p k κ₀ B κ I q T D →
  let m := L.two.log.size
  StrictMono T' → (∀ i ≤ m, T' i = T i) → T' (m + 1) = D → T m < D → ((home I q).own W (T m) D).length = q.per → m + 1 ≤ W.n → let r := L.adoptT q.fx q.dom D
  r.val.Good Z W p k κ₀ B κ I q T' D ∧ (r.val.lay = L.lay ∧ r.val.two.log.size = m + 1) ∧ ∀ X, L.Bill Z W p k κ₀ T D X → ∃ X', r.val.Bill Z W p k κ₀ T' D X' ∧ (X + r.cost) * st.N.S ≤ X' * st.N.S + K' * q.p

/-- **One event of the cell**, with an adoption if it is due: from `HitOk`, `AdoptOk`.  "Costs per real event are prefix bounds": every event since the last adoption has put `K' S` aside, and the next adoption takes it, `S y ≤ S H`. -/
def EventOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (c : Cell A) (D : ℕ) (v : Ev), q.D < D → D ≤ now → (home I q).own W (D - 1) D = [v] →
  c.Good Z W p k κ₀ B κ I q (D - 1) → let r := eventT D v c
  r.val.Good Z W p k κ₀ B κ I q D ∧ ∀ X, c.Bill Z W p k κ₀ I q (D - 1) X → ∃ X', r.val.Bill Z W p k κ₀ I q D X' ∧ X + r.cost + K' * st.N.S * r.val.age ≤ X' + K' * st.N.S * (c.age + 2)

/-- **The retirement.** -/
def CloseOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ c : Cell A, c.Good Z W p k κ₀ B κ I q now → let r := closeT now c
  r.val = { c with fin := r.val.fin } ∧ r.val.Shut W I q κ now ∧ r.cost ≤ K' * (st.N.S + q.p)

/-! ### What the cell offers -/

/-- **The screens of one leg inside a period**: `Adopted.Good.near`, and with it `now_`; the price of a call is `P_C ≍ hi y`, (31). -/
def NearOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (L : Layer A), L.Good Z W p k κ₀ B κ I q (tms W I q) now → ∀ (two : Bool) (i u t : ℕ), let T := tms W I q
  T i ≤ u → u ≤ t → t ≤ T (i + 1) → t ≤ now → (L.legScreen q.fx two (T i) u t).Good (L.shape q.dom two) (fun a b => L.true_ W I q two t a b - L.true_ W I q two u a b) K' (K' * ((home I q).own W u t).length) (K' * (highPC st.N q.p + 1))

/-- **One leg for T2.** -/
def LegsOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (L : Layer A), L.Good Z W p k κ₀ B κ I q (tms W I q) now → ∀ two : Bool,
  (L.leg q.fx two).Good (L.shape q.dom two) (L.true_ W I q two) (I.seen W q.dom) (tms W I q) now K' K' (highPC st.N q.p + 1) q.per

/-- The meaning of the cell `c`, as `depthOf` reads it off the programs. -/
noncomputable abbrev deep {A : Maker} (W : Truth) (I : Place) (c : Cell A) : Depth := depthOf ((kit A).one c W.n (bits W.n)) I W.es.length

/-- **What `depthOf` reads off the programs is the truth**: the legs of the layer `γ` for the points of the span, its adoption dates. -/
def DeepOk : Prop := Always B fun p _ k κ₀ κ _ A Z W I q now => ∀ (c : Cell A), c.Good Z W p k κ₀ B κ I q now → ∀ (C : Term) (γ : ℕ) (L : Layer A), c.lays[γ]? = some L →
  let l := L.stand q.fx γ; let Y := deep W I c
  (∀ t, q.D ≤ t → t ≤ now → Y.A C l t = L.true_ W I q false t ∧ Y.C C l t = L.true_ W I q true t) ∧ (∀ x, Y.ht C l x = L.lay.ht x) ∧ ∀ i, (Y.at_ C l i ≤ now ↔ tms W I q i ≤ now) ∧ (tms W I q i ≤ now → Y.at_ C l i = tms W I q i)

/-- **`HighTerm.stand`.** -/
def StandOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (c : Cell A), c.Good Z W p k κ₀ B κ I q now → ∀ C : Term, C.dom = q.dom → let Y := deep W I c
  ∃ H, Standing q.dom ((kit A).stand c) (I.score W) (Y.A C) (Y.C C) (Y.ht C) (I.seen W q.dom) (Y.at_ C) q.D now W.n K' K' (highPC st.N q.p + 1) H (bits W.n ^ 3) Y.steep

/-- **(30), a private capture** at any date: both legs of all layers, `A_C ≍ S y`. -/
def GrabOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (L : Layer A), L.Good Z W p k κ₀ B κ I q (tms W I q) now → ∀ t, q.D ≤ t → t ≤ now → let r := L.grabT q.fx t
  r.cost * st.N.S ≤ K' * q.p ∧ r.val.1.Reads (L.shape q.dom false) (L.true_ W I q false t) K' ∧ r.val.2.Reads (L.shape q.dom true) (L.true_ W I q true t) K'

/-- **`HighTerm.turned`, `quiet`**: if `now` is the date of an adoption, the changes of all layers since the one before; if the last event has completed no adoption, `none`. -/
def ShiftsOk : Prop := Always B fun p _ k κ₀ κ K' A Z W I q now => ∀ (c : Cell A), c.Good Z W p k κ₀ B κ I q now →
  (∀ i, tms W I q i < now → now = tms W I q (i + 1) → ∀ (γ : ℕ) (L : Layer A), c.lays[γ]? = some L → 1 ≤ ((home I q).own W (now - 1) now).length ∧ ∃ (V : List (List Shift × List Shift)) (VA VC : List Shift), c.turned = some V ∧ V[γ]? = some (VA, VC) ∧
    ((∀ v ∈ VA, (0 ≤ v.1 ∧ v.1 ≤ L.lay.last) ∧ v.2.1 ≤ v.2.2.1) ∧ ∀ v ∈ VC, (0 ≤ v.1 ∧ v.1 ≤ L.lay.last) ∧ v.2.1 ≤ v.2.2.1) ∧
    (∀ x a, (L.shape q.dom false).Feas x a → L.true_ W I q false now x a = L.true_ W I q false (tms W I q i) x a + nameLine VA a x) ∧
    (∀ a j, (L.shape q.dom true).Feas a j → L.true_ W I q true now a j = L.true_ W I q true (tms W I q i) a j + nameLine VC a j) ∧
    VA.length + VC.length ≤ K' * (L.lay.ps.size * ((home I q).own W (tms W I q i) now).length)) ∧
  (q.D < now → 1 ≤ ((home I q).own W (now - 1) now).length → c.turned = none ∨ ∃ i, tms W I q i < now ∧ now = tms W I q (i + 1))

/-- **`HighTerm.geo`**, the pivots, and the points. -/
def GeoOk : Prop := Always B fun p _ k κ₀ κ K' A Z W I q now => ∀ (c : Cell A), c.Good Z W p k κ₀ B κ I q now →
  (∀ t, q.D ≤ t → t ≤ now → (∀ x, x ∈ (ptsT c t).val ↔ x ∈ (home I q).pop W t) ∧ (ptsT c t).val.Pairwise (fun x x' => x.1 < x'.1) ∧ (ptsT c t).cost ≤ K' * ((ptsT c t).val.length + 1)) ∧
  ∀ (γ : ℕ) (L : Layer A), c.lays[γ]? = some L → Marks I.a I.b 0 L.lay.last (fun x => ((kit A).mark c γ x).val) ∧ ∀ x, 0 ≤ x → x ≤ L.lay.last → ((kit A).mark c γ x).cost ≤ K' ∧ q.dom.Sees ((kit A).mark c γ x).val.2 ∧ (x < L.lay.last → ((kit A).mark c γ x).val.2 < ((kit A).mark c γ (x + 1)).val.2)

/-- **For `Frame.same`**: in two states of the cell, at the dates `u ≤ v`, the layers have the same numbers, ranges and pivots, and the same adoption dates until `u`. -/
def SameOk : Prop := Always B fun p _ k κ₀ κ _ A Z W I q now => ∀ (c c' : Cell A) (u : ℕ) (C : Term), u ≤ now → c.Good Z W p k κ₀ B κ I q u → c'.Good Z W p k κ₀ B κ I q now →
  SameHigh ((kit A).one c W.n (bits W.n)) ((kit A).one c' W.n (bits W.n)) C W.es.length u

/-! ### The sum over all groups -/

/-- **(26)–(28) with (33)**: through the whole life, the births, first families and events of all groups of the cell cost `≲ S + p` and `≲ S` for each event of the span (`Claims.total`, `Claims.expose`).  The later families are in `AdoptOk`. -/
def BillOk : Prop := Always B fun p st k κ₀ κ K' A Z W I q now => ∀ (c : Cell A) (X : ℕ), c.Good Z W p k κ₀ B κ I q now → c.Bill Z W p k κ₀ I q now X → X ≤ K' * (st.N.S + q.p) + K' * st.N.S * (home I q).loc W now

end RangeLIS.Curve.Ind.Tall
