import RangeLIS.Curve.PCellDefs
import RangeLIS.Curve.QNest

/-!
# The invariant of one leg of one layer of a high cell

**Paper:** `lem:row-screen`, `cor:row-long`.

`Flank.Good`: what is true of a `Flank` (`PCellDefs.lean`) at the date `D` until which it has been kept.  Its birth, an event and an adoption keep it; from it and the induction hypothesis for the groups of its roles follow the hypotheses of P5 and P6 (`QHServed.lean`), and so the screens and the entries of the leg.

* `tms 0 = J.D₀ < tms 1 < …` are the dates of the adoptions, common to both legs of a layer; those until `D` have come.
* "**The frozen profiles**" at an adoption date `π` are the scores from the vertex of a name in the file at the date `π` (`Flank.kept`).
* **A role is a group** on the slots `(x, y]` with all labels of `J`, born with the cell; its family has the names of the role.  All that is said of its state is that it is the state of a script that is right (`Kid.Is`): the services come from `Holds`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (bits evsAt)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)

variable {A : Maker}

namespace Flank

variable (F : Flank A) (W : Truth)

/-- The scores from the vertices to the slot `c` at the date `t`. -/
def kept (t : ℕ) (c : ℤ) : BelowHalf.Meet.Mat := scores (F.J.file W t) F.at_ c

/-- **The field of P5** for the period from `π`, at the date `t`: the whole file, and all events since `π`. -/
def field (π t : ℕ) : Pass.Field := ⟨F.J.d, F.J.e, F.at_, F.J.file W π, evsAt W.X W.n W.es F.J.g π t⟩

/-- The place of the group in the role `r`. -/
def spot (r : Role) : Place := ⟨F.J.g, r.x, r.y, F.J.d, F.J.e, F.J.D₀⟩

/-- Its family: the names of the role with their scores at its entrance. -/
def fam (r : Role) : Fam := ⟨true, r.p, r.q, fun i => (F.at_ i).2, fun t => F.kept W t r.x⟩

end Flank

/-- **The group in the role `r` at the date `D`**: it has the state of the right script `s`, whose periods start at the adoptions.  `k`: the large steps that remain, and the level. -/
structure Kid.Is (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (F : Flank A) (tms : ℕ → ℕ) (D : ℕ) (r : Role) (K : Kid A) (s : Script A) : Prop where
  role : K.role = r
  place : s.I = F.spot r ∧ s.φ = F.fam W r
  now : s.now = D
  right : s.Right Z W p.S κ₀
  state : K.st = s.play W.seed s.cs.length
  starts : s.starts s.cs.length = (List.range (F.log.size + 1)).map tms
  /-- the last command has used the present readers: only an adoption changes them, and it sends a command to every group -/
  lent : s.Q s.cs.length = F.lend r
  rank : s.I.Rank W p k D

/-- **One leg of one layer at the date `D`.**  `fan`: the arity of the starting trees, `B + 1` the most levels (`Big.deep`); `κ₀`: the price of one read of a profile. -/
structure Flank.Good (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B fan : ℕ) (F : Flank A) (tms : ℕ → ℕ) (D : ℕ) : Prop where
  place : F.J.Ok W ∧ F.J.D₀ ≤ D ∧ D ≤ W.es.length
  /-- "ordered by increasing height and decreasing slot"; the vertices are in the slab and on the labels -/
  names : F.n₀ ≤ F.n₁ ∧ F.n₁ - F.n₀ ≤ W.n
  order : ∀ i i', F.n₀ ≤ i → i < i' → i' ≤ F.n₁ → (F.at_ i).2 ≤ (F.at_ i').2 ∧ (F.at_ i').1 < (F.at_ i).1
  labels : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → (F.J.a ≤ (F.at_ i).1 ∧ (F.at_ i).1 ≤ F.J.b) ∧ F.J.d ≤ (F.at_ i).2 ∧ (F.at_ i).2 ≤ F.J.e
  /-- P5: the layer of the ranges of D3 with its starting trees -/
  tree : F.net.Ok (F.field W F.J.D₀ F.J.D₀) F.J.a F.J.b F.n₀ F.n₁
  below : F.net.Below fan ∧ (F.net.roles.map Role.id).Nodup
  sizes : (1 ≤ F.m ∧ F.m ≤ B + 1) ∧ F.net.width ≤ 8 * W.n
  /-- the adoptions until `D` -/
  log : ∃ ver, F.log.Is W.n tms ver
  dates : tms 0 = F.J.D₀ ∧ ∀ i, tms i ≤ D ↔ i ≤ F.log.size
  /-- "event logs": number `j` has the date and the slot of the event `j` of the span -/
  evs : ∃ day slot, F.evs.Is W.n day slot ∧ day 0 = F.J.D₀ ∧ (List.range' 1 F.evs.size).map (fun j => (day j, slot j)) = (F.J.dated W F.J.D₀ D).map fun v => (v.1, v.2.c.1)
  /-- **the profiles at an adoption**, at every cut of the way of a name -/
  score : ∀ m ≤ F.log.size, ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∀ c ∈ (F.at_ i).1 :: (F.net.route i).map Role.y, ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e →
    (F.scoreT (tms m) c i x).val = F.kept W (tms m) c i x ∧ (F.scoreT (tms m) c i x).cost ≤ κ₀
  /-- the groups, by the names of their roles; **a role without a name has no group** (`Fam.Ok` wants a name): the first cuts of D3 may lie before all sources -/
  kids : ∃ G, F.kids.hi - F.kids.lo ≤ 16 * W.n ∧ Table.Is F.kids.lo F.kids.hi F.kids G ∧ ∀ r ∈ F.net.roles, (F.kids.lo ≤ r.id ∧ (r.id : ℤ) ≤ F.kids.hi) ∧
    (r.q < r.p → G r.id = none) ∧ (r.p ≤ r.q → ∃ K s, G r.id = some K ∧ K.Is Z W p k κ₀ F tms D r s)

end RangeLIS.Curve.Ind.Tall
