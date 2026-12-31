import RangeLIS.Curve.CLoops

/-!
# The composition: the state of a group consists of lives (statement)

**Paper:** `thm:levels`.

`Lived W r`: after `k` commands, at the present date `D`, every generation `g` so far has in the state exactly the lives of its cells, each alone (`GenAt`).  `LivesPart` (proved in `CInv*.lean`) says this for every right life.  The parts of the step about terms follow from it and from the contracts:

* `SmallPart` from `LivesPart` and `SmallOk`,
* `HighPart` from `LivesPart` and `HighOk`,
* `LowPart` from `LivesPart` and `LowOk`.

For these, `GenAt` is all that is needed about the state.  The claims of a contract for the kit with one cell go over to the kit of the group, since both have the same programs for this cell.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker}

/-- The region `P` of a generation, born at `u`, as a plot. -/
def plotOf (fx : Fix) (P : Plan) (u : ℕ) : Plot := ⟨fx, P.dom, P.p, u, P.pts⟩

/-- **The generation `g` after `k` commands, at the present date `D`**: its region `P`, born at the date `u`; its last date `v`; `shut`: it has closed at `v`, that is `g ∉ V (loc D)` (`Living.shut`). -/
structure GenAt (W : Truth) (r : Script (composeMake T B N A A')) (k D : ℕ) (g : Gen) (P : Plan) (u v : ℕ) (shut : Bool) : Prop where
  fx : (r.play W.seed k).fx = ⟨N, W.seed, bits W.n, r.I⟩ ∧ (final W r).fx = ⟨N, W.seed, bits W.n, r.I⟩
  /-- its region, as the state has kept it: this is what the bill reads -/
  born : Comp.born (final W r) g = some (P, u) ∧ Comp.born (r.play W.seed k) g = some (P, u)
  dom : g.dom = P.dom
  living : Living W r.I N (meaning W r) g (plotOf ⟨N, W.seed, bits W.n, r.I⟩ P u) D v shut
  /-- a small triangle: its terms are those of `build`, and their cells are in the state of its life -/
  small : P.dom.Small → let q := plotOf ⟨N, W.seed, bits W.n, r.I⟩ P u
    P.dom = tri P.dom.r₁ P.dom.c₂ ∧ g.terms.map Term.dom = (T.small.build q).val.2.map Prod.fst ∧
    ∀ (i : ℕ) (C : Term), g.terms[i]? = some C → ∃ c, (T.small.at W r.I q v shut).val.2[i]? = some c ∧ (r.play W.seed k).cells[C.name]? = some (smallCell c)
  /-- a large crossing: its terms are those of `cut`, and each cell is in the state of its own life -/
  large : ¬ P.dom.Small → let L := plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u
    g.terms.map Term.dom = L.map (fun c => c.2.dom) ∧
    ∀ (i : ℕ) (C : Term), g.terms[i]? = some C → ∃ c, L[i]? = some c ∧ C.dom = c.2.dom ∧ CellFacts W r.I N c.2.dom P.p u c.1 ∧ Living W r.I N (meaning W r) g c.2 D v shut ∧
      (r.play W.seed k).cells[C.name]? = some (if c.1 then .inl (.inr ((T.high A).at W r.I c.2 v shut).val) else .inr (.inr ((T.low A').at W r.I c.2 v shut).val))

/-- **Every generation so far has its lives in the state**, and its terms are its own. -/
structure Lived (W : Truth) (r : Script (composeMake T B N A A')) : Prop where
  at_ : ∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, ∃ P u v shut, GenAt W r k D g P u v shut
  own : ∀ s, ∀ g ∈ (meaning W r).G.V s, ∀ C ∈ g.terms, genOf (meaning W r).G C = g

/-- **The invariant**, for every right life; the children are any programs. -/
def LivesPart (B : ℕ) (T : Tools) : Prop := FromFacts B (compose T B) (sense T B) (fun _ _ _ _ _ _ _ _ => True) fun _ _ _ _ _ _ W r => Lived W r

/-- The three parts about terms. -/
def SmallFrom (B : ℕ) (T : Tools) : Prop := LivesPart B T → SmallOk B T.small → SmallPart B (compose T B) (sense T B)
def HighFrom (B : ℕ) (T : Tools) : Prop := LivesPart B T → HighOk B T.high → HighPart B (compose T B) (sense T B)
def LowFrom (B : ℕ) (T : Tools) : Prop := LivesPart B T → LowOk B T.low → LowPart B (compose T B) (sense T B)

end RangeLIS.Curve.Ind.Comp
