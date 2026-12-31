import RangeLIS.Curve.USStory
import RangeLIS.Curve.USGen
import RangeLIS.Curve.UFCalls

/-!
# The invariant of the searches: statement

**Paper:** `lem:joint`, `lem:layer-solvers`.

`labOf`: the tale of a generation `g`, read off the state after `k` commands, at the present date `D` (a late state).  `Searched`: after `k' ≤ k` commands, at the present date `D'`, every generation that has searches has right ones, on all keys from its birth to now, or to its last date in use.  `Calls`: what one command does to the searches of one generation (a fact about the text of `eventT`, `exposeT`, `openT`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning GroupSt)
open DynLIS.CubeOuter (Price)

/-- The period at the key `κ`, for the changes of the family at the dates `L`. -/
def perOf (L : List ℕ) (κ : ℕ) : ℕ := ((L.filter fun π => decide (2 * π + 1 ≤ κ)).getLast?).getD 0

/-- The last date until `D` at which `g` is in use. -/
noncomputable def useOf (W : Ind.Truth) (I : Ind.Place) (G : History) (g : Gen) (D : ℕ) : ℕ := by
  classical exact if g ∈ G.V (I.loc W D) then D else I.until_ W G g D - 1

section
variable {Φ : Step} (Ψ : Sense Φ) {N : Ind.Num} {A A' : Maker} (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (Φ.make N A A')) (B κ₀ K : ℕ) (P : Price) (k D : ℕ) (g : Gen)

/-- **The tale of the generation `g`.**  `B`: the exponent of `W.Ok`; `P`: the price of a read through the restricted oracles. -/
noncomputable def labOf : Lab where
  φ := r.φ
  W := W
  I := r.I
  S := N.S
  κ₀ := κ₀
  K := K
  κ := K + 4 * κ₀
  κ' := K + 4 * κ₀ + P.unit W.n (K + 4 * κ₀)
  N := 2 * W.n ^ B + 2
  H := W.es.length
  Λ := 8 * W.n + 8
  ext := 4 * W.n + 4
  u := r.I.date W g.birth
  L := useOf W r.I (Ψ.m N Z Z' W r).G g D
  E := r.I.until_ W (Ψ.m N Z Z' W r).G g D
  hi := (r.kit W k).high
  tale := taleOf W r.I (r.kit W k) (Ψ.depth N Z Z' W r k) (r.I.date W g.birth)
  flat := flatOf W r.I (r.kit W k) (r.I.date W g.birth)
  ev C := r.I.seen W C.dom
  A C := K * ((Ψ.m N Z Z' W r).PC C + 1)
  per := perOf (r.starts k)

end

/-- The key of the present date `D` after `k` commands: `2 D + 1` if the family of this date is there. -/
def keyAt {A : Maker} (r : Script A) (k D : ℕ) : ℕ := 2 * D + if (r.starts k).getLast? = some D then 1 else 0

/-- The first key of a generation: under real names the first family comes at the birth of the group, before the searches. -/
noncomputable def keyBorn {A : Maker} (r : Script A) (W : Ind.Truth) (g : Gen) : ℕ := 2 * r.I.date W g.birth + if r.φ.real = true ∧ r.I.date W g.birth = r.I.D₀ then 1 else 0

/-- `g` has searches after `k` commands: under real names since the first family; under artificial names if it is born after an opening. -/
def Has {A : Maker} (r : Script A) (W : Ind.Truth) (k : ℕ) (g : Gen) : Prop := if r.φ.real then r.starts k ≠ [] else ∃ π ∈ r.starts k, π < r.I.date W g.birth

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker}

/-- The tools with these searches. -/
abbrev withNames (T₀ : Tools) (B : ℕ) : Tools := { T₀ with name := names B }

/-- **THE INVARIANT of the searches**, after `k'` commands at the present date `D'`, told by the state after `k` commands at the date `D`.  `n.π`: a family of the reference construction with the present weights. -/
def Searched (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K : ℕ) (P : Price) (k D k' D' : ℕ) : Prop :=
  ∀ s ≤ r.I.loc W D', ∀ g ∈ (meaning W r).G.V s, Has r W k' g → ∃ n : St, (r.play W.seed k').searches g.name = some n ∧
    let L := labOf (Φ := compose (withNames T₀ B) B) (sense (withNames T₀ B) B) Z Z' W r B κ₀ K P k D g
    L.StIs g r.φ.real (keyBorn r W g) (min (keyAt r k' D') (2 * L.L + 1)) n ∧ if r.φ.real then n.π ∈ r.starts k' else n.π = L.per (keyBorn r W g)

/-- **What one command does to the searches of one generation**; every call sees the state after the whole command (`deskAt`). -/
structure Calls {T : Tools} (W : Ind.Truth) (r : Script (composeMake T B N A A')) : Prop where
  fx : ∀ k, (r.play W.seed k).fx = ⟨N, W.seed, bits W.n, r.I⟩
  /-- a birth at an event, if there is a family -/
  born : ∀ m D v, r.cs[m]? = some (D, .event v) → ∀ π, (r.starts m).getLast? = some π → ∀ g ∈ (meaning W r).G.V (r.I.loc W D), r.I.date W g.birth = D →
    (r.play W.seed (m + 1)).searches g.name = some (T.name.start (deskAt W r m) r.φ.real π g D).val
  /-- an event, for an older generation: `move` if it sees the event and stays -/
  moved : ∀ m D v, r.cs[m]? = some (D, .event v) → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, r.I.date W g.birth < D →
    (g.dom.Sees v.c.2 → g ∈ (meaning W r).G.V (r.I.loc W D) → (r.play W.seed (m + 1)).searches g.name = ((r.play W.seed m).searches g.name).map fun n => (T.name.move (deskAt W r m) g D v n).val) ∧
    (¬ (g.dom.Sees v.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W D)) → (r.play W.seed (m + 1)).searches g.name = (r.play W.seed m).searches g.name)
  /-- the first real family -/
  first : ∀ m D L, r.cs[m]? = some (D, .expose L) → r.starts m = [] → ∀ g ∈ (meaning W r).G.V (r.I.loc W D), (r.play W.seed (m + 1)).searches g.name = some (T.name.start (deskAt W r m) true D g D).val
  /-- the next one: `set` only for a generation in use that a change cuts -/
  next : ∀ m D L, r.cs[m]? = some (D, .expose L) → r.starts m ≠ [] → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s,
    (g ∈ (meaning W r).G.V (r.I.loc W D) → Comp.cutting L g ≠ [] → (r.play W.seed (m + 1)).searches g.name = ((r.play W.seed m).searches g.name).map fun n => (T.name.set (deskAt W r m) g D (Comp.cutting L g) n).val) ∧
    (¬ (g ∈ (meaning W r).G.V (r.I.loc W D) ∧ Comp.cutting L g ≠ []) → (r.play W.seed (m + 1)).searches g.name = (r.play W.seed m).searches g.name)
  opened : ∀ m D C V, r.cs[m]? = some (D, .open_ C V) → ∀ i, (r.play W.seed (m + 1)).searches i = (r.play W.seed m).searches i
  /-- the loans: `opened π` finds the opening of the period `π`, for artificial names -/
  loan : ∀ k D, r.Upto k D → ∀ π ∈ r.starts k, if r.φ.real then ((r.play W.seed k).opened π).val = none ∧ ((r.play W.seed k).opened π).cost ≤ 1 else
    ∃ m < k, ∃ C V, r.cs[m]? = some (π, .open_ C V) ∧ ((r.play W.seed k).opened π).val = some (C, V) ∧ ((r.play W.seed k).opened π).cost ≤ 2 * Nat.log 2 (k + 1) + 3

end RangeLIS.Curve.Quest
