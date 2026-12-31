import RangeLIS.Short.InputsText

/-!
# Short proof, contract 10: making and advancing a desk

**Paper:** `lem:cold-desk`, `lem:advance`, `lem:inputs`, `lem:sweep`, `lem:static-scores` (for the first desk).

| words of the text | here |
|---|---|
| the desk of a leg calculation (also of lem:fixed), through all periods: stores with versions | `LegKit`: `St` is data; `desk s G` are the programs that read it, with the direct reads of the present views `G` |
| "A calculation with `p` sources has its profiles at all cuts readable … after `≲ 1 + m + p` time" | `LegKit.Ok.birth` |
| "prepare the new terms in the desks (lem:cold-desk)", for ordinary terms `≲ 1 + m_*`, for a layer `≲ 1 + m_* + W` | `LegKit.Ok.cold`: at most `size + points` of the term |
| "Line 4 of *Save* takes `≲ (1 + p) g k`", "After it the calculation is finished, too, and its desk for the new date is ready, except for the terms of suspended units" | `LegKit.Ok.advance`, `LegKit.last` |
| the desk of a low calculation: made anew at each save | `LowKit`; `sweep`, eq:sweep |
| "the change of the inputs `ω_i` since the save has a helper" | `inputScreen`, `lem_inputs` |

`Inv C W u G T s` (chosen by the kit): the state `s` belongs to the date `u`, all profiles are right, and the terms with `T f j` are prepared.  `Desk.Good` follows as soon as `T` contains all terms.
**Order**: `advance` runs with the old views, before the parts have been replaced (line 4 before line 5).  So its conclusion speaks of *all* later views `G'` in which the terms that stay are the same.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Screen Entry Path full Rect rectSum Masks)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- The programs for the desk of a leg calculation or of a transfer calculation (`trans`: lem:fixed). -/
structure LegKit where
  St : Type
  τ : Type
  desk : St → (ℕ → GView) → Desk τ
  /-- the profiles at all cuts, for the points `Z` of the date of birth; no term is prepared -/
  birth : (n : ℕ) → (trans : Bool) → CalcData → (I : Place) → (Z src : List PaperText.Below.Pt) → (i₀ : ℤ) → Steps St
  /-- line 6: the term `j` of the group `f` -/
  cold : (n : ℕ) → St → CalcData → (I : Place) → (f j : ℕ) → TermView → Steps St
  /-- line 4: with the old views, the finished helpers and the number `k` of events; the new state -/
  advance : (n : ℕ) → St → CalcData → (I : Place) → Parts → (k : ℕ) → Steps St
  /-- after `advance`: the finished helper of the last profiles -/
  last : St → Side

/-- `G'` are later views of the same groups, right at the date `D`; `T f j`: the term `j` has stayed. -/
def Follows (C : Calc) (G G' : ℕ → GView) (T : ℕ → ℕ → Prop) : Prop := ∀ f, 1 ≤ f → f ≤ C.t → ∀ j, T f j →
  ∀ τ', ((G' f).term j).val = some τ' → ∃ τ, ((G f).term j).val = some τ ∧ Stays τ τ'

/-- The direct reads of the views `G`: they are right at the date `u`. -/
def ReadsAt (C : Calc) (W : Truth) (G : ℕ → GView) (u n ω : ℕ) : Prop := ∀ f, 1 ≤ f → f ≤ C.t → ∃ D κ cφ cρ fin src, (G f).Good W (C.slab C.I f) u D ω κ cφ cρ fin (Pairs C.I) src (C.fst f) ∧ W.n = n

/-- The sizes of all marked layers together, for the structures of lem:one-column. -/
def layerSum (C : Calc) (G : ℕ → GView) : ℕ := ∑ f ∈ Finset.Icc 1 C.t, ((G f).marked.val.map fun j => ((((G f).term j).val.map TermView.count).getD 0)).sum

/-- The calculation is of one of the two kinds of this kit: `trans`, or legs of the sources `src`. -/
def OfKind (C : Calc) (W : Truth) (trans : Bool) (src : List PaperText.Below.Pt) (i₀ : ℤ) : Prop :=
  if trans then src = [] ∧ C = transCalc W C.I C.toCalcData ∧ C.AllFirst C.I.d C.I.e
  else Sources C.I src ∧ C = legCalc W C.I C.toCalcData (source' src i₀) ∧ C.i₁ = i₀ + src.length - 1 ∧ C.Sorts (source' src i₀) i₀

/-- **What the kit must do**: `a` is the exponent of the direct reads of the views, `a'` that of the desk; the times have the factor `L^a'`.
`a'` may depend on `a` for the times of `cold` and `advance`; **the exponent `a₀` of the last profiles does not** (contract 5: the prices of direct reads do not grow with the level). -/
def LegKit.Ok (A : LegKit) : Prop := ∀ b, ∃ a₀, ∀ a, ∃ a', a₀ ≤ a' ∧ ∃ Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → A.St → Prop,
  -- the desk, and the last profiles
  (∀ C W u G T s, Inv C W u G T s → ReadsAt C W G u W.n (L W.n ^ a) → (∀ f j, 1 ≤ f → f ≤ C.t → ((G f).term j).val ≠ none → T f j) → (A.desk s G).Good C W u (L W.n ^ a') G) ∧
  (∀ C W u G T s, Inv C W u G T s → ((A.desk s G).prof C.t).Reads (C.shape C.I C.t) (C.F u C.t) (L W.n ^ a₀)) ∧
  -- units have been suspended or replaced: other views, the terms with `T'` stay
  (∀ C W u G G' T T' s, Inv C W u G T s → Follows C G G' T' → (∀ f j, T' f j → T f j) → Inv C W u G' T' s) ∧
  -- the first desk
  (∀ C W now trans src i₀ G, W.Ok b → 2 ^ 64 ≤ W.n → C.Ok W now → C.toCalcData.CutsOk C.I → OfKind C W trans src i₀ → src.length ≤ W.n → C.t ≤ W.n →
    let r := A.birth W.n trans C.toCalcData C.I (ptsOf W C.I C.I.D₀) src i₀
    Inv C W C.I.D₀ G (fun _ _ => False) r.val ∧ r.cost ≤ L W.n ^ a' * (1 + C.t + (C.I.pop W C.I.D₀).card + src.length)) ∧
  -- lem:cold-desk
  (∀ C W u G T s f j τ, Inv C W u G T s → W.Ok b → 2 ^ 64 ≤ W.n → ReadsAt C W G u W.n (L W.n ^ a) → 1 ≤ f → f ≤ C.t → ((G f).term j).val = some τ → Fresh W (C.slab C.I f) u τ →
    let r := A.cold W.n s C.toCalcData C.I f j τ
    Inv C W u G (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ r.cost ≤ L W.n ^ a' * (1 + τ.size + τ.points)) ∧
  -- lem:advance
  (∀ C W u D X s src trans v i₀, let k := (C.I.own W u D).length; let ω := L W.n ^ a
    Inv C W u X.group (fun f j => ((X.group f).term j).val ≠ none) s → W.Ok b → 2 ^ 64 ≤ W.n → C.Ok W D → C.I.D₀ ≤ u → u ≤ D → 1 ≤ k → OfKind C W trans v i₀ → trans = false → v.length ≤ W.n →
      X.Good C W u D ω ω ω ω True src → C.t ≤ W.n → Path (C.shape C.I C.t) k (C.F u C.t) (C.F D C.t) →
      let r := A.advance W.n s C.toCalcData C.I X k
      (∀ G' T, Follows C X.group G' T → (∀ f j, T f j → ((X.group f).term j).val ≠ none) → Inv C W D G' T r.val) ∧
      (A.last r.val).Good (C.shape C.I C.t) (C.F u C.t) (C.F D C.t) k (L W.n ^ a₀) (L W.n ^ a₀) (L W.n ^ a₀ * k) (L W.n ^ a₀ * k) True ∧
      r.cost ≤ L W.n ^ a' * ((1 + v.length) * (C.t * k) + layerSum C X.group))

/-! ### Low calculations -/

/-- **The desk of a low calculation**: `sweep` at each save; `cold`, because a unit that is suspended in the middle of a period leaves one new ordinary term, "also in a low calculation". -/
structure LowKit where
  St : Type
  τ : Type
  /-- `dv`: the divider profile, read directly; the views of the groups, all with new terms -/
  sweep : (n : ℕ) → CalcData → (I : Place) → (μ : ℤ) → (dv : ℤ → Steps ℤ) → (ℕ → GView) → Steps St
  cold : (n : ℕ) → St → CalcData → (I : Place) → (f j : ℕ) → TermView → Steps St
  desk : St → (ℕ → GView) → Desk τ
  /-- the scores `T(x,z)` of the low rectangle at this date, read directly, and their signed rectangles -/
  read : St → Entry
  rects : St → List Rect

/-- `ψ`: the number of terms and pivots in all groups. -/
def viewSum (C : Calc) (G : ℕ → GView) : ℕ := ∑ f ∈ Finset.Icc 1 C.t, ((G f).all.val.map fun j => ((((G f).term j).val.map TermView.count).getD 0)).sum

/-- **lem:sweep**, and lem:cold-desk (a) for a low calculation.  eq:sweep: "`≲ ψ + (1 + t)(1 + V')`".  The exponent `a₀` of `read` does not depend on `a`. -/
def LowKit.Ok (A : LowKit) : Prop := ∀ b, ∃ a₀, ∀ a, ∃ a', a₀ ≤ a' ∧ ∃ Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → A.St → Prop,
  (∀ C W u G T s, Inv C W u G T s → ReadsAt C W G u W.n (L W.n ^ a) → (∀ f j, 1 ≤ f → f ≤ C.t → ((G f).term j).val ≠ none → T f j) → (A.desk s G).Good C W u (L W.n ^ a') G) ∧
  (∀ C W u G G' T T' s, Inv C W u G T s → Follows C G G' T' → (∀ f j, T' f j → T f j) → Inv C W u G' T' s) ∧
  (∀ C W u G T s f j τ, Inv C W u G T s → W.Ok b → 2 ^ 64 ≤ W.n → ReadsAt C W G u W.n (L W.n ^ a) → C.t ≤ W.n → 1 ≤ f → f ≤ C.t → ((G f).term j).val = some τ → (∃ x, τ.body = .ord x) → Fresh W (C.slab C.I f) u τ →
    let r := A.cold W.n s C.toCalcData C.I f j τ
    Inv C W u G (fun f' j' => T f' j' ∨ f' = f ∧ j' = j) r.val ∧ (A.read r.val = A.read s ∧ A.rects r.val = A.rects s) ∧ r.cost ≤ L W.n ^ a' * (1 + τ.size + τ.points)) ∧
  ∀ (W : Truth) (I : Place) (Cd : CalcData) (μ : ℤ) (u V : ℕ) (dv : ℤ → Steps ℤ) (G : ℕ → GView), let C := lowCalc W I Cd μ
    W.Ok b → 2 ^ 64 ≤ W.n → C.t ≤ W.n → C.Ok W u → I.d < μ → μ ≤ I.e → Cd.AllFirst I.d μ → I.D₀ ≤ u → ReadsAt C W G u W.n (L W.n ^ a) → (∀ x, I.d ≤ x → x ≤ μ → (dv x).val = dividerAt W I μ u x ∧ (dv x).cost ≤ L W.n ^ a) → transAt W I u I.d I.e ≤ V →
    let S := full I.d (μ - 1) μ I.e
    let r := A.sweep W.n Cd I μ dv G
    Inv C W u G (fun f j => ((G f).term j).val ≠ none) r.val ∧
      (A.read r.val).Reads S (transAt W I u) (L W.n ^ a₀) ∧
      ((A.rects r.val).length ≤ 2 * V + 1 ∧ (∀ x ∈ A.rects r.val, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ ∀ x z, S.Feas x z → rectSum (A.rects r.val) x z = transAt W I u x z) ∧
      r.cost ≤ L W.n ^ a' * (viewSum C G + (1 + C.t) * (1 + V))

/-- **Program of lem:inputs**: from the helper of the divider profile (a matrix with the one row `0`, whose column `n - x` is the start `x`). -/
def inputScreen (n : ℕ) (d e μ : ℤ) (Q : Screen) (k : ℕ) : Steps Screen := inputScreenT n d e μ Q k

/-- **lem:inputs**: "the change of the inputs `ω_i` since the save has a helper with `≲ k` flags and the price `≲ P`" — with the time `≲ κ (1 + k + φ) + ρ` for the preparation, once for each list that is asked, and the price `≲ k` after it. -/
theorem lem_inputs (b : ℕ) : ∃ a', ∀ (W : Truth) (I : Place) (μ : ℤ) (u D κ φ ρ : ℕ) (Q : Screen), W.Ok b → I.Ok W → I.d < μ → μ ≤ I.e → I.D₀ ≤ u → u ≤ D → D ≤ W.es.length →
    let k := (I.own W u D).length
    1 ≤ k → 1 ≤ κ → Q.Good (full 0 0 (W.n - μ) (W.n - I.d)) (fun _ z => dividerAt W I μ D (W.n - z) - dividerAt W I μ u (W.n - z)) κ φ ρ →
      let r := inputScreen W.n I.d I.e μ Q k
      r.cost ≤ L W.n ^ a' * (κ * (1 + k + φ) + ρ) ∧
        r.val.Good (full I.d μ I.d I.e) (fun i x => inputAt W I μ D i x - inputAt W I μ u i x) (L W.n ^ a') (L W.n ^ a' * k) (L W.n ^ a' * k) := inputs_ok b

end RangeLIS.Short
