import RangeLIS.Curve.DoorSizeRoot
import RangeLIS.Curve.DoorSizeVers

/-!
# The size of the stored numbers, part 20: the groups inside of the groups (statements)

**Paper:** `sec:formal`, "The size of the numbers".

A large cell holds whole groups. So a predicate on a cell has a parameter `Q` for the states of the groups in it.

* `InnerIn`: **the predicates for what `GroupIn` leaves out**, defined in the `KSize*` files and put together in `DoorSizeIP.lean`: `high`, `low` (large cells, with `Q`), `opens` (the contents of an opening), `find` (the searches of one generation). The number is the bound.
* `GroupAll`: all numbers of the state of a group: `GroupIn`, `SmallVersIn` (the versions of the small cells), and the four predicates at the places that `GroupIn` leaves out.
* `TowerIn`: the same for all groups inside, by recursion as in `tower`.
* `HighSized`, `LowSized`, `OpenSized`, `FindSized`: **the statements about the parts**, proved in `KSizeHighMain`, `KSizeLowAll`, `KSizeLowShot`, `DoorSizeFind`.

`Kids` as in the induction (`IStep.lean`); the hypotheses of `HighSized` and `LowSized` are those of the contract `CellOk` (`CContracts.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep)

/-- **The predicates of the parts.** `M`: every number that is covered is at most `M`. -/
structure InnerIn where
  /-- a large high cell; `Q`: what holds for the state of every group in it -/
  high : ∀ {A : Maker}, (A.State → Prop) → ℤ → Tall.Cell A → Prop
  /-- a large low crossing; `Q` as for `high` -/
  low : ∀ {A : Maker}, (A.State → Prop) → ℤ → Low.Cross A → Prop
  /-- what an opening keeps; its date is in `GroupIn` -/
  opens : ℤ → Took × Low.Versions Low.Ver → Prop
  /-- the searches of one generation -/
  find : ℤ → Quest.St → Prop
  /-- the versions that a low crossing gives to a group with `open_` -/
  vers : ℤ → Low.Versions Low.Ver → Prop
  /-- the direct data of a group, as the block that its low crossing uses -/
  block : ℤ → Low.Block Low.Ver → Prop

/-- **The numbers of a group with those of its large cells, openings and searches.** Every bound is a number of its own below `M`, so no part has to show that its predicate grows with `M`. -/
def GroupAll {b : ℕ} {A A' : Maker} (P : InnerIn) (QA : A.State → Prop) (QA' : A'.State → Prop) (M : ℤ) (s : Comp.GroupSt (theTools b) A A') : Prop :=
  (∃ m ≤ M, ∃ now : ℕ, (now : ℤ) ≤ M ∧ GroupIn (T₀ := theTools b) (Kt := PaperText.Below.innerT) m now s) ∧
  (∃ m ≤ M, SmallVersIn (T₀ := theTools b) m s) ∧
  (∀ c ∈ s.cells.toList, ∀ x : Tall.Cell A, c = .inl (.inr x) → ∃ m ≤ M, P.high QA m x) ∧
  (∀ c ∈ s.cells.toList, ∀ x : Low.Cross A', c = .inr (.inr x) → ∃ m ≤ M, P.low QA' m x) ∧
  (∀ o ∈ s.opens.toList, ∃ m ≤ M, P.opens m o.2) ∧
  ∀ g ∈ s.gens.toList, ∀ n : Quest.St, g.names = some n → ∃ m ≤ M, P.find m n

/-- **A group and all groups inside of it**, for the programs of the induction; `Qo` is for the program at the bottom, which never runs. -/
def TowerIn {b : ℕ} {p : Par} {o : Maker} (P : InnerIn) (Qo : o.State → Prop) (M : ℤ) : ∀ h i, (tower (theStep b) p o h i).State → Prop
  | 0, _ => GroupAll (b := b) (A := o) (A' := o) P Qo Qo M
  | h + 1, i => GroupAll (b := b) (A := tower (theStep b) p o h (i + 1)) (A' := tower (theStep b) p o h i) P (TowerIn P Qo M h (i + 1)) (TowerIn P Qo M h i) M

/-- `X` is above `(n+2)^9` and all dates until `now`, and above the numbers `fx` of the group. -/
structure Wide (W : Truth) (fx : Fix) (now : ℕ) (X : ℤ) : Prop where
  size : ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X
  dates : (12 * W.n : ℤ) + now + 2 ≤ X
  fix : Sized X (fixN fx)

/-- An entry `(name, from, to, weight)` of an exposed list. -/
def shiftN : RangeLIS.Curve.Shift → List ℤ
  | (i, s, t, w) => [i, s, t, w]

/-- **What the parent tells a group has small numbers.** `Script.Right` does not say it: `opened` and `exposed` fix only what the versions and the list READ, and large tags that cancel read right. -/
def SaidIn {A : Maker} (P : InnerIn) (M : ℤ) (r : Script A) : Prop :=
  ∀ c ∈ r.cs, (∀ C V, c.2 = .open_ C V → ∃ m ≤ M, P.vers m V) ∧ ∀ L : List RangeLIS.Curve.Shift, c.2 = .expose L → ∀ x ∈ L, Sized M (shiftN x)

/-- **The names of the family and the units of every exposed list are small**; `Script.Right` bounds only the number of the names, and `SaidIn` each entry of a list but not how many there are. -/
def ToldIn {A : Maker} (M : ℤ) (r : Script A) : Prop :=
  (|r.φ.n₀| ≤ M ∧ |r.φ.n₁| ≤ M) ∧ ∀ c ∈ r.cs, ∀ L : List RangeLIS.Curve.Shift, c.2 = .expose L → (unitsOf L : ℤ) ≤ M

/-- **`Q` holds for every group that the parent uses rightly and tells only numbers up to `M`**, at the end of its script (which is the present date `r.now ≤ D`). -/
def Inside {A : Maker} (P : InnerIn) (M : ℤ) (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ D : ℕ) (Q : A.State → Prop) : Prop :=
  ∀ r : Script A, r.Right Z W p.S κ₀ → r.I.Rank W p k r.now → r.now ≤ D → SaidIn P M r → ToldIn M r → Q (r.play W.seed r.cs.length)

/-- **The direct data of a group is small**, at every date of its life; whatever it was told. -/
def Blocks {A : Maker} (P : InnerIn) (M : ℤ) (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ D : ℕ) : Prop :=
  ∀ r : Script A, r.Right Z W p.S κ₀ → r.I.Rank W p k r.now → r.now ≤ D → ∀ t, r.I.D₀ ≤ t → t ≤ r.now → ∃ m ≤ M, P.block m (A.block (A.capture (r.play W.seed r.cs.length) t).val)

/-- **Large cells of one kind**, with the hypotheses of `CellOk`: the cell `at_ …` is in, with the bound `X^b`. -/
def CellSized (B : ℕ) (P : InnerIn) (high : Bool) (mine : Stage → Option (ℕ × ℕ)) (goal : {A : Maker} → (A.State → Prop) → ℤ → Truth → Ind.Place → Plot → ℕ → Bool → Prop) : Prop :=
  ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Ind.Place) (M : Meaning) (g : Gen) (q : Plot) (D v : ℕ) (shut : Bool) (Q : A.State → Prop) (X : ℤ),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → (∀ k, mine st = some k → Ind.Holds B p (p.num k.2) k κ₀ K A Z ∧ Inside P (X ^ b) Z W p k κ₀ D Q ∧ Blocks P X Z W p k κ₀ D) → W.Ok B → W.n = p.n → I.Rank W p st.top D →
    Comp.Living W I st.N M g q D v shut → ¬ g.dom.Small → Comp.CellFacts W I st.N q.dom q.p q.D high → Wide W q.fx D X → goal Q (X ^ b) W I q v shut

/-- **Part 1: high cells.** -/
def HighSized (B : ℕ) (P : InnerIn) : Prop := CellSized B P true Stage.high fun {A} Q M W I q v shut => P.high Q M ((Tall.highTool A).at W I q v shut).val

/-- **Part 2: low crossings.** -/
def LowSized (B : ℕ) (P : InnerIn) : Prop := CellSized B P false Stage.low fun {A} Q M W I q v shut => P.low Q M ((Low.lowTool A).at W I q v shut).val

/-- **A fact about the state of a group**, in every legal life in which it was told only numbers up to `X`, after `k` commands at the date `D`, with the bound `X^b`. -/
def StateSized (B : ℕ) (P : InnerIn) (goal : {A A' : Maker} → ℤ → Comp.GroupSt (theTools B) A A' → Prop) : Prop :=
  ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (k D : ℕ) (X : ℤ),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((Comp.sense (theTools B) B).of st.N Z Z') W r → r.Upto k D → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X → SaidIn P X r → ToldIn X r → goal (X ^ b) (r.play W.seed k)

/-- **Part 2: openings.** -/
def OpenSized (B : ℕ) (P : InnerIn) : Prop := StateSized B P fun M s => ∀ o ∈ s.opens.toList, P.opens M o.2

/-- **Part 3: searches.** -/
def FindSized (B : ℕ) (P : InnerIn) : Prop := StateSized B P fun M s => ∀ g ∈ s.gens.toList, ∀ n : Quest.St, g.names = some n → P.find M n

/-- **Part 2: the direct data of a group** (without `SaidIn`: `Blocks` must hold for all legal lives). -/
def CaptureSized (B : ℕ) (P : InnerIn) : Prop :=
  ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (t : ℕ) (X : ℤ),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((Comp.sense (theTools B) B).of st.N Z Z') W r → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X → r.I.D₀ ≤ t → t ≤ r.now →
      P.block (X ^ b) ((composeMake (theTools B) B st.N A A').block ((composeMake (theTools B) B st.N A A').capture (r.play W.seed r.cs.length) t).val)

end RangeLIS.Curve.Size
